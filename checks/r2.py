"""Exact window kernels versus real three-phase sampled waveforms and FFT bins."""
import json
import platform
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[1]
SEED = 221928
rng = np.random.default_rng(SEED)
F0, FS = 50., 12800.
errors = {}


def check(label, residual, tol=8e-13):
    err = float(np.max(np.abs(residual)))
    assert np.isfinite(err) and err <= tol, (label, err, tol)
    errors[label] = max(errors.get(label, 0),err)


def dirichlet(x, m):
    # Center around the continuous limits at integer multiples of m.
    x = np.asarray(x)
    v = x - m*np.rint(x/m)
    return np.exp(1j*np.pi*v*(m-1)/m)*np.sinc(v)/np.sinc(v/m)


def kernel(x, m, window):
    if window == "rect":
        return dirichlet(x,m)
    d = m if window == "periodic" else m-1
    shift = m/d
    return (m/d)*(dirichlet(x,m)-.5*dirichlet(x+shift,m)-.5*dirichlet(x-shift,m))


def compact_hann(x,m,d):
    t, b = np.pi*x/m, np.pi/d
    return abs(np.sin(d*t)*np.cos(t)*np.sin(b)**2/(d*np.sin(t)*np.sin(t+b)*np.sin(t-b)))


def coefficients(df,n,m,window):
    x = n*df/F0
    return kernel(x,m,window), kernel(-2*n-x,m,window)


def samples(df,n,m,window,p,q,h=0j):
    # No analytic Fourier kernels. Generate each real phase and take its FFT.
    t = np.arange(m)/(m*F0/n)
    theta = 2*np.pi*(F0+df)*t
    offsets = 2*np.pi*np.arange(3)/3
    z = p*np.exp(-1j*offsets) + q*np.exp(1j*offsets)
    hph = h*np.exp(1j*offsets)
    waves = (z[:,None]*np.exp(1j*theta)+hph[:,None]*np.exp(5j*theta)).real
    if window == "rect":
        w = np.ones(m)
    elif window == "periodic":
        w = np.hanning(m+1)[:-1]
    else:
        w = np.hanning(m)
    phase_bins = 2*np.fft.rfft(waves*w,axis=1)[:,n]/w.sum()
    # The spatial FFT of phase bins labels indices 2,1 as positive,negative.
    seq = np.fft.fft(phase_bins)/3
    return seq[2], seq[1]


def rect_r(df,f0,fs):
    return abs(np.sin(np.pi*df/fs)/np.sin(np.pi*(2*f0+df)/fs))


def interval(u,r):
    return abs(u-r)/(1-u*r), (u+r)/(1+u*r)


def harmonic_bound(u,r,ep,em):
    return max(0,abs(u-r)-em)/(1+u*r+ep),(u+r+em)/(1-u*r-ep)


def symbolic():
    u,r,c,z,k = sp.symbols("u r c z k", real=True)
    expr = (u*u+r*r+2*u*r*c)/(1+u*u*r*r+2*u*r*c)
    identities = {
        'phase derivative': sp.diff(expr,c)-2*u*r*(1-u*u)*(1-r*r)/(1+u*u*r*r+2*u*r*c)**2,
        'opposed endpoint': expr.subs(c,-1)-(u-r)**2/(1-u*r)**2,
        'aligned endpoint': expr.subs(c,1)-(u+r)**2/(1+u*r)**2,
        'Hann rational numerator': (1-2*k*z+z*z)-(1-z)*(1-k*z)-(1-k)*z*(1+z),
    }
    for name, test in identities.items():
        assert sp.factor(test)==0,name
    return list(identities)


def main():
    ids = symbolic()
    windows = ("rect","symmetric","periodic")
    grid_count = 0
    for n,m in [(1,41),(3,187),(10,2560),(12,3072)]:
        fs = m*F0/n
        dfs = np.linspace(-.5,.5,201)
        phases = np.linspace(-np.pi,np.pi,181)
        for win in windows:
            for df in dfs:
                a,b = coefficients(df,n,m,win)
                r = abs(b/a)
                if win == "rect":
                    check("rect exact cancellation",r-rect_r(df,F0,fs))
                else:
                    d = m if win == "periodic" else m-1
                    check("compact Hann image",abs(b)-compact_hann(-2*n-n*df/F0,m,d))
                # Compute both real-linear basis responses through independent waveform FFTs.
                pp,mp = samples(df,n,m,win,1,0)
                pq,mq = samples(df,n,m,win,0,1)
                pi,mi = samples(df,n,m,win,0,1j)
                check("balanced spurious ratio",abs(mp/pp)-r)
                for u in (.01,.05,.91):
                    phase = phases+np.angle(b/a)
                    re,im = u*np.cos(phase),u*np.sin(phase)
                    measured = abs((mp+re*mq+im*mi)/(pp+re*pq+im*pi))
                    predicted = abs((a*(re+1j*im)+b)/(a+b*(re-1j*im)))
                    check("dense FFT phase sweep",measured-predicted)
                    lo,hi = interval(u,r)
                    check("sharp lower and upper endpoints",[measured.min()-lo,measured.max()-hi])
                    check("absolute error certificate",np.maximum(0,abs(measured-u)-r))
                    grid_count += len(phase)
    for _ in range(1200):
        n = int(rng.integers(1,16))
        m = int(rng.integers(20*n,85*n))
        df = rng.uniform(-1.15,1.15)
        win = rng.choice(windows)
        a,b = coefficients(df,n,m,win)
        u = rng.uniform(0,.999)
        p = np.exp(1j*rng.uniform(-np.pi,np.pi))
        q = u*np.exp(1j*rng.uniform(-np.pi,np.pi))
        h = rng.uniform(0,.15)*np.exp(1j*rng.uniform(-np.pi,np.pi))
        for harmonic in [0j,h]:
            meas_p,meas_m = samples(df,n,m,win,p,q,harmonic)
            ch = kernel((4+5*df/F0)*n,m,win)
            bh = kernel(-(6+5*df/F0)*n,m,win)
            check("complex channels incl fifth",[meas_p-(a*p+b*q.conjugate()+bh*harmonic.conjugate()),
                                                meas_m-(a*q+b*p.conjugate()+ch*harmonic)])
            low,high = harmonic_bound(u,abs(b/a),abs(bh*harmonic/a),abs(ch*harmonic/a))
            ratio = abs(meas_m/meas_p)
            check("fifth harmonic error interval",max(0,low-ratio,ratio-high))
        gamma = np.angle(b/a)
        if abs(b/a) > 1e-12:
            for sign,endpoint in zip([-1,1],interval(u,abs(b/a))):
                q = sign*u*np.exp(1j*(gamma-np.angle(p)))
                cp,cm = samples(df,n,m,win,p,q)
                check("phase-sum endpoint witnesses",abs(cm/cp)-endpoint)
    # Both bins vanish at the first detuning null of a 10-cycle rectangle.
    vals = samples(5.,10,2560,'rect',1,0)
    check("null channels (ratio undefined)",np.abs(vals))
    # General channel degeneracies checked with actual sampled inputs.
    # At f=9*f0, M=10*N, the positive-frequency term vanishes while
    # the negative image aliases exactly onto the nominal analysis bin.
    for q in [0j,.2j]:
        cp,cm = samples(8*F0,3,30,'rect',1,q)
        check("sampled image alias",[cp-q.conjugate(),cm-1])
    # A fifth at fs-f0 aliases into the other sequence of a coherent
    # rectangular record, while a fifth identical to f0 modulo fs lands
    # directly in the negative channel.
    for m,expected in [(60,(1,0)),(40,(0,1))]:
        cp,cm = samples(0.,10,m,'rect',0j,0j,1.)
        check("coherent fifth aliases", [cp-expected[0],cm-expected[1]])
    for df in [-.5,-.1,.2,.5]:
        T=.2
        def integral(freq):
            return quad(lambda t:np.cos(2*np.pi*freq*t),0,T,epsabs=1e-14)[0]+1j*quad(
                lambda t:np.sin(2*np.pi*freq*t),0,T,epsabs=1e-14)[0]
        observed=abs(integral(-2*F0-df)/integral(df))
        check("continuous rectangular ratio",observed-abs(df/(2*F0+df)))
    slope=np.pi/(FS*np.sin(2*np.pi*F0/FS))
    ratios=[]
    for df in [-.0001,.0001]:
        pp,mm=samples(df,10,2560,'rect',1,0)
        ratios.append(abs(mm/pp/df))
    check("sampled small-detuning slope",np.mean(ratios)-slope,1e-11)
    # Exercise all finite-r algebraic cases of the general mixing formula.
    for r in [1.,1.2,2.]:
        for u in [.05,.6,.9]:
            phases = np.linspace(0,np.pi,401)
            v = abs((u*np.exp(1j*phases)+r)/(1+r*u*np.exp(-1j*phases)))
            e = sorted([abs(u-r)/abs(1-u*r),(u+r)/(1+u*r)])
            check("general finite-r endpoint order",[v.min()-e[0],v.max()-e[1]])
    eps = .0015
    sync = FS/np.pi*np.arctan(eps*np.sin(2*np.pi*F0/FS)/(1+eps*np.cos(2*np.pi*F0/FS)))
    numeric = brentq(lambda d: abs(samples(-d,10,2560,'rect',1,0)[1]/samples(-d,10,2560,'rect',1,0)[0])-eps,.01,.3)
    check("independent synchronization threshold Hz",sync-numeric,1e-10)
    check("two-sided sync bound",np.maximum(0,rect_r(np.linspace(-sync,sync,1001),F0,FS)-eps))
    table=[]
    for df in [-.5,-.2,0,.05,.2,.5]:
        row=dict(df_hz=df)
        for win in windows:
            a,b=coefficients(df,10,2560,win)
            r=abs(b/a)
            ch=abs(kernel(10*(4+5*df/F0),2560,win)/a)
            bh=abs(kernel(-10*(6+5*df/F0),2560,win)/a)
            row[win]=dict(r=r,measured_at_u_001=interval(.01,r), fifth_to_neg_per_unit=ch, fifth_to_pos_per_unit=bh)
        table.append(row)
    certs = {}
    for win,d in [('periodic',2560),('symmetric',2559)]:
        m,n=2560,10
        t0 = np.pi*(2*n-.1)/m
        b = np.pi/d
        cert = np.sin(b)**2/(d*np.sin(t0)*np.sin(t0-b)*np.sin(t0+b)*np.cos(np.pi*.1))
        dfs=np.linspace(-.5,.5,20001)
        a,bb=coefficients(dfs,n,m,win)
        check("uniform Hann bound on frequency grid",np.maximum(0,abs(bb/a)-cert))
        certs[win]=dict(analytic_upper=cert,grid_max=float(np.max(abs(bb/a))))
    data = dict(seed=SEED,python=platform.python_version(),numpy=np.__version__,sympy=sp.__version__,
                grid_cases=grid_count,random_cases=1200,max_abs_errors=errors,symbolic_zero_residuals=ids,
                symmetric_rect_sync_hz=sync,rect_max_r_through_half_hz=rect_r(-.5,F0,FS),
                hann_certificates_half_hz=certs, examples=table)
    (ROOT/'results/r2.json').write_text(json.dumps(data,indent=2)+'\n')
    print('R2 passed',grid_count,sync,certs)


if __name__ == "__main__":
    main()
