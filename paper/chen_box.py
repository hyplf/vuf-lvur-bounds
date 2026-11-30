"""Extremes of VUF at fixed LVUR under Chen et al. (2013) search box: phase magnitudes 1+-15%, phase-angle displacements +-15 deg, zero-sequence zero.
Numerical multistart optimisation (not a certificate) to explain the gap between Chen's GA range and the exact unconstrained interval."""
import json, numpy as np
from scipy.optimize import minimize
a=np.exp(2j*np.pi/3); rng=np.random.default_rng(7)
def phases(x):
    m=x[:3]; d=np.radians(x[3:]); base=np.array([0,-2*np.pi/3,2*np.pi/3])
    return m*np.exp(1j*(base+d))
def line(x): V=phases(x); return np.array([V[0]-V[1],V[1]-V[2],V[2]-V[0]])
def lvur(x): m=abs(line(x)); return np.max(abs(m-m.mean()))/m.mean()
def vuf(x):
    L=line(x); p=(L[0]+a*L[1]+a*a*L[2])/3; n=(L[0]+a*a*L[1]+a*L[2])/3; return abs(n)/abs(p)
def zero_seq(x): V=phases(x); s=V.sum()/3; return [s.real,s.imag]
bounds=[(0.85,1.15)]*3+[(-15,15)]*3
def extreme(L,sign):
    best=None
    for _ in range(400):
        x0=np.r_[rng.uniform(.85,1.15,3),rng.uniform(-15,15,3)]
        cons=[{'type':'eq','fun':lambda x:lvur(x)-L},{'type':'eq','fun':zero_seq}]
        r=minimize(lambda x:sign*vuf(x),x0,bounds=bounds,constraints=cons,method='SLSQP',options={'maxiter':500,'ftol':1e-12})
        if r.success and abs(lvur(r.x)-L)<1e-8 and max(map(abs,zero_seq(r.x)))<1e-8:
            v=vuf(r.x)
            if best is None or sign*v<sign*best: best=v
    return best
out={}
for L in [.05,.10,.20]:
    lo,hi=extreme(L,1),extreme(L,-1); out[f"{L:.2f}"]=dict(min=lo,max=hi)
    print(f"LVUR={L*100:.0f}%: box-constrained VUF in [{lo*100:.3f}, {hi*100:.3f}]%")
json.dump(out,open(__file__.replace('.py','.json'),'w'),indent=1)
