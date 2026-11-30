"""Compare the analytic envelopes against phasors, triangle synthesis and scalar searches."""
import json
import platform
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy
from scipy.optimize import minimize_scalar
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
SEED = 493852
rng = np.random.default_rng(SEED)
rot = np.exp(2j * np.pi / 3)
pos = np.array([1, rot**2, rot])
neg = pos.conj()
errors = {}


def check(label, residual, tol=3e-12):
    err = float(np.max(np.abs(residual)))
    assert np.isfinite(err) and err <= tol, (label, err, tol)
    errors[label] = max(errors.get(label, 0), err)


def raw(u, phi):
    lines = pos + (np.asarray(u)*np.exp(1j*phi))[..., None]*neg
    m = abs(lines)
    return np.max(abs(m / m.mean(axis=-1, keepdims=True)-1), axis=-1), m


def upper(u):
    s, d = np.sqrt(1+u+u*u), 1-u
    return 6*u/((s+d)*(2*s+d))


def lower(u):
    h = (1-u*u)/(1+u*u)
    a, b, c = 4*h*h/9, 4+4*h*h/3, (2*u/(1+u*u))**2
    return np.sqrt(2*c/(b+np.sqrt(b*b+4*a*c)))


def angle(u):
    l = lower(u)
    return 2*np.pi/3-np.arccos(-(1+u*u)*l*l/(u*(3+2*l*l)))


def inverse(l):
    l = np.asarray(l)
    lo = l*(2-l/2)/(1+l*l/2+(1-l)*np.sqrt(1+2*l))
    hi = l*np.sqrt(16/3+4*l*l/9)/(1+2*l*l/3+np.sqrt(np.maximum(0, 1-4*l*l)))
    return lo, np.where(l < .5, hi, 1.0)


def symbolic():
    d, w, k, u, h, l, x, y, a = sp.symbols("d w k u h l x y a", real=True)
    sides = [1+d, 1-d/2+w/2, 1-d/2-w/2]
    quad = sum(t*t for t in sides)
    B = sp.prod(3-2*t for t in sides)
    Q = [a+x, a-x/2+y/2, a-x/2-y/2]
    two_u = (2*k-1)/(1-k*k)
    gk = 2*(1+k)**2*(1-k)/(2-k)**2
    ids = {
        "quadratic sum of normalized sides": quad-3*(1+d*d/2+w*w/6),
        "normalized Heron product": B-(1-2*d)*((1+d)**2-w*w),
        "Heron in squared sides": sum(Q)**2-2*sum(t*t for t in Q)-(3*a*a-3*x*x-y*y),
        "axis H versus VUF": 3*(1+u*u)**2-12*u*u-3*(1-u*u)**2,
        "sign of singleton comparison": (1+2*l)*(1-l)**2-(1-2*l)*(1+l)**2-4*l**3,
        "decreasing upper numerator": sp.diff((1+2*l)*(1-l)**2,l)+6*l*(1-l),
        "lower boundary equation": h*h*(1+2*l*l/3)**2-(1-4*l*l)-
            (4*h*h*l**4/9+(4+4*h*h/3)*l*l+h*h-1),
        "simple lower bound slack": 16*l*l/3*(1+2*l*l/3)**2-
            (16*l*l/3+4*l**4/9)-(20*l**4/3+64*l**6/27),
        "rational parameter": (1+k*two_u)**2-(1+two_u+two_u**2),
        "rational g": 2*(1+k)/(3+(2*k-1)*two_u)-gk,
        "sign of u parameter derivative": sp.diff(two_u,k)-2*(1+k*k-k)/(1-k*k)**2,
        "sign of g derivative": sp.diff(gk,k)-2*(1+k)*(k*k-7*k+4)/(2-k)**3,
        "inverse stable lower endpoint": (1+l*l/2)**2-(1+2*l)*(1-l)**2-l*l*(2-l/2)**2,
    }
    for name, expr in ids.items():
        assert sp.factor(expr) == 0, (name, sp.factor(expr))
    return list(ids)


def main():
    ids = symbolic()
    phi = np.linspace(0, 2*np.pi, 2161)
    us = np.unique(np.r_[np.linspace(.0001,.9999,700), np.geomspace(1e-8,.03,60)])
    for u in us:
        obs, m = raw(u, phi)
        lo, hi = lower(u), upper(u)
        check("dense forward containment", np.maximum.reduce([lo-obs, obs-hi, np.zeros_like(obs)]))
        check("grid maximum matches sharp maximum", obs.max()-hi)
        check("simple lower certificate", max(0., np.sqrt(3)*u/(2*(1+u*u))-lo))
        check("squared magnitude sum", (m*m).sum(axis=-1)-3*(1+u*u))
        check("dense inverse containment", np.maximum.reduce([inverse(obs)[0]-u, u-inverse(obs)[1], np.zeros_like(obs)]), 2e-10)
    u = rng.uniform(.000001,.999999,80000)
    phase = rng.uniform(-12*np.pi,12*np.pi,len(u))
    obs, m = raw(u,phase)
    check("random containment", np.maximum(0,np.maximum(obs-upper(u),lower(u)-obs)))
    ms = np.sort(m,axis=-1)
    mean = ms.mean(axis=-1)
    dev = ms/mean[:,None]-1
    d = np.where(dev[:,2] > -dev[:,0], dev[:,2],dev[:,0])
    w = np.where(d>0,dev[:,1]-dev[:,0],dev[:,2]-dev[:,1])
    h2 = ((1-u*u)/(1+u*u))**2
    check("Heron invariant", (1-2*d)*((1+d)**2-w*w)/(1+d*d/2+w*w/6)**2-h2)
    check("CIGRE beta invariant", 3-6*(m**4).sum(axis=-1)/(m*m).sum(axis=-1)**2-h2)
    check("sampled lower extremizers", raw(u,angle(u))[0]-lower(u))
    check("sampled upper extremizers", raw(u,np.pi/3)[0]-upper(u))
    opposite_endpoint, _ = raw(u,0)
    assert np.all(opposite_endpoint < upper(u)), "equal smaller sides also maximize"
    check("simple bound at random u", np.maximum(0.,np.sqrt(3)*u/(2*(1+u*u))-lower(u)))
    check("angle reflection and permutation", raw(u,2*np.pi/3-phase)[0]-obs)
    check("inverse lower endpoint", inverse(upper(u))[0]-u)
    check("inverse upper endpoint", inverse(lower(u))[1]-u, 2e-9)
    for u0 in np.linspace(.001,.999,121):
        opt = minimize_scalar(lambda t: raw(u0,t)[0],bounds=(0,np.pi/3),method="bounded",options={"xatol":1e-14})
        check("independent angular minimization", opt.fun-lower(u0), 2e-8)
        check("independent minimizing phase radians", opt.x-angle(u0), 2e-7)
    # Construct arbitrary interior inverse values by actually closing triangles
    # in the complex plane, then use Fortescue rather than the beta invariant.
    for l in np.r_[np.linspace(.001,.499,63),.5,np.linspace(.501,.998,63)]:
        w = np.linspace(0,min(l,1-l),41)
        if l >= .5:
            w[-1] *= 1-1e-8
        a = np.full_like(w,1-l)
        b, c = 1+l/2+w/2, 1+l/2-w/2
        cos_b = (c*c-a*a-b*b)/(2*a*b)
        z = b*(cos_b+1j*np.sqrt(np.maximum(0,1-cos_b**2)))
        tri = np.column_stack([a,z,-a-z])
        seq = np.sort(abs(tri @ np.column_stack([pos,neg])/3), axis=-1)
        ratios = seq[:,0]/seq[:,1]
        check("reconstructed triangle LVUR", np.max(abs(abs(tri)/abs(tri).mean(axis=1,keepdims=True)-1),axis=1)-l)
        check("inverse witness family", np.maximum(0,np.maximum(inverse(l)[0]-ratios,ratios-inverse(l)[1])), 2e-11)
        check("inverse family monotonicity", np.maximum(0,-np.diff(ratios)))
        check("inverse first witness", ratios[0]-inverse(l)[0], 2e-11)
        if l < .5:
            check("inverse last witness", ratios[-1]-inverse(l)[1], 2e-11)
    k = (7-np.sqrt(33))/2
    star = (2*k-1)/(1-k*k)
    opt = minimize_scalar(lambda v: -raw(v,np.pi/3)[0]/v,bounds=(.01,.99),method="bounded",options={"xatol":1e-14})
    check("independent global optimum u", opt.x-star, 2e-7)
    check("global maximum value", -opt.fun-upper(star)/star)
    check("global bound on u grid", np.maximum(0,upper(us)/us-upper(star)/star))
    # Endpoint limits and small-u differences without float64 cancellation.
    mp.mp.dps = 80
    for u0 in [mp.mpf('1e-24'),1-mp.mpf('1e-20')]:
        hh = (1-u0**2)/(1+u0**2)
        aa,bb,cc = 4*hh**2/9,4+4*hh**2/3,(2*u0/(1+u0**2))**2
        ll = mp.sqrt(2*cc/(bb+mp.sqrt(bb**2+4*aa*cc)))
        ph = 2*mp.pi/3-mp.acos(-(1+u0**2)*ll**2/(u0*(3+2*ll**2)))
        mags = [abs(1+u0*mp.exp(1j*(ph+2*mp.pi*i/3))) for i in range(3)]
        check("high precision lower witnesses", float(max(abs(m/(sum(mags)/3)-1) for m in mags)-ll),1e-60)
        if u0 < .5:
            check("small-u lower slope",float(ll/u0-mp.sqrt(3)/2),1e-44)
    table = []
    for v in [.01,.02,.05,.5,.9]:
        table.append(dict(u=v, min_L=float(lower(v)), max_L=float(upper(v)), phi_min_deg=float(np.degrees(angle(v))),
                          u_given_L_equal_to_input=[float(t) for t in inverse(v)]))
    data = dict(python=platform.python_version(), numpy=np.__version__,scipy=scipy.__version__, sympy=sp.__version__, mpmath=mp.__version__,
                seed=SEED,grid=[len(us),len(phi)],random_cases=len(u),symbolic_zero_residuals=ids,
                max_abs_errors=errors, u_star=star,g_star=upper(star)/star,examples=table)
    (ROOT/'results/r1.json').write_text(json.dumps(data,indent=2)+'\n')
    print('R1 passed',data['grid'],len(u),star,upper(star)/star)


if __name__ == "__main__":
    main()
