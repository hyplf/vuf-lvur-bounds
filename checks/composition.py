"""Verify the joint LVUR-to-true-VUF certificate through the real-waveform FFT."""
import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

import r1
import r2

SEED = 78161
rng = np.random.default_rng(SEED)
residual = {}


def check(name, value, tol=1e-12):
    err = float(np.max(np.abs(value)))
    assert np.isfinite(err) and err < tol,(name,err)
    residual[name] = max(residual.get(name,0),err)


def bounds(l,r):
    a,b = r1.inverse(l)
    near = np.clip(r,a,b)
    return abs(near-r)/(1-near*r),(b+r)/(1+b*r)


def main():
    for _ in range(750):
        u = rng.uniform(0,.999)
        n,m = 10,2560
        df = rng.uniform(-.5,.5)
        win = rng.choice(['rect','symmetric','periodic'])
        p = np.exp(1j*rng.uniform(-np.pi,np.pi))
        q = u*np.exp(1j*rng.uniform(-np.pi,np.pi))
        pp,qq = r2.samples(df,n,m,win,p,q)
        v = np.abs(pp*r1.pos+qq*r1.neg)
        l = max(abs(v/v.mean()-1))
        a,b = r2.coefficients(df,n,m,win)
        lo,hi = bounds(l,abs(b/a))
        check('joint FFT containment',max(0,lo-u,u-hi))
    # Build measured triangles, invert the complex channel map, synthesize and
    # remeasure time series. Include a boundary where the true VUF can be zero.
    for df in [-.5,-.2,.2,.5]:
        a,b = r2.coefficients(df,10,2560,'rect')
        r = abs(b/a)
        # A balanced measured triangle has true u=r under the inverse.
        det = abs(a)**2-abs(b)**2
        p,q = a.conjugate()/det,-b/det
        pp,qq = r2.samples(df,10,2560,'rect',p,q)
        check('balanced measured triangle inverse',[pp-1,qq,abs(q/p)-r])
        check('balanced scalar reading endpoints',np.array(bounds(0,r))-r)
        for l in [.0007,float((r1.lower(r)+r1.upper(r))/2),.02,.05,.42,.499,.5,.51,.85]:
            low,high = bounds(l,r)
            left,right = r1.inverse(l)
            for toward_high in (False,True):
                target = right if toward_high else np.clip(r,left,right)
                open_end = target == 1.
                if open_end:
                    target = .99999
                def v_at(w):
                    # Compute the triangle area from its side lengths.
                    sides = np.array([1-l,1+l/2+w/2,1+l/2-w/2])
                    h = np.sqrt(max(0.,np.prod(3-2*sides)))/(np.dot(sides,sides)/3)
                    return np.sqrt(max(0.,(1-h)/(1+h)))
                w_limit = min(l,1-l)
                if abs(target-left) < 2e-14:
                    w = 0.
                elif abs(target-right) < 2e-14:
                    w = w_limit
                else:
                    w = brentq(lambda w:v_at(w)-target,0,w_limit,xtol=1e-16)
                x,y,z = 1-l,1+l/2+w/2,1+l/2-w/2
                c = np.clip((z*z-x*x-y*y)/(2*x*y),-1,1)
                side = y*(c+1j*np.sqrt(1-c*c))
                triple = np.array([x,side,-x-side])
                P,Q = triple @ r1.neg /3,triple @ r1.pos /3
                if abs(Q)>abs(P):
                    P,Q=Q,P
                gamma=np.angle(-b/a.conjugate()) + (0 if toward_high else np.pi)
                rot=np.exp(.5j*(gamma-np.angle(P)-np.angle(Q)))
                P,Q=P*rot,Q*rot
                det=abs(a)**2-abs(b)**2
                p=(a.conjugate()*P-b*Q.conjugate())/det
                q=(a.conjugate()*Q-b*P.conjugate())/det
                pp,qq = r2.samples(df,10,2560,'rect',p,q)
                check('joint recovered FFT phasors',[pp-P,qq-Q])
                m=abs(pp*r1.pos+qq*r1.neg)
                check('joint L witness',max(abs(m/m.mean()-1))-l)
                if open_end:
                    check('open upper limit approached',1-abs(q/p),1.1e-5)
                else:
                    check('joint endpoint attained',abs(q/p)-(high if toward_high else low),4e-11)
    u = np.linspace(.0001,.9999,10000)
    check('normalized lower envelope decreases',np.maximum(0,np.diff(r1.lower(u)/u)))
    check('upper envelope strictly increases',np.maximum(0,-np.diff(r1.upper(u))))
    check('lower envelope strictly increases',np.maximum(0,-np.diff(r1.lower(u))))
    a,b = r2.coefficients(.2,10,2560,'rect')
    data = dict(seed=SEED,random_fft_cases=750,max_abs_errors=residual,
                u_given_measured_L_002_at_plus_02Hz=bounds(.02,abs(b/a)))
    (Path(__file__).resolve().parents[1]/'results/composition.json').write_text(json.dumps(data,indent=2)+'\n')
    print('Composition passed',data['u_given_measured_L_002_at_plus_02Hz'])


if __name__ == '__main__':
    main()
