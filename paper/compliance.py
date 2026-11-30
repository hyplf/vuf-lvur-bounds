"""Compliance thresholds from Corollary 1: certify VUF<=V from an LVUR reading, or certify VUF>V."""
import json, numpy as np
def U(u):  # max LVUR for given VUF (eq. 7)
    s=np.sqrt(1+u+u*u); return 2*(s-1+u)/(2*s+1-u)
def D(u):  # min LVUR for given VUF (eq. 8)
    h=(1-u*u)/(1+u*u); b=4+4*h*h/3; c=1-h*h; a0=4*h*h/9
    return np.sqrt(2*c/(b+np.sqrt(b*b+4*a0*c)))
def u_minus(L): return L*(2-L/2)/(1+L*L/2+(1-L)*np.sqrt(1+2*L))
def u_plus(L):  return L*np.sqrt(16/3+4*L*L/9)/(1+2*L*L/3+np.sqrt(1-4*L*L))
def down_percent(x):
    return np.floor(x * 1e6) / 1e4


def up_percent(x):
    return np.ceil(x * 1e6) / 1e4


def main():
    limits={'IEC 60034-1 motor, long-term':0.01,'GB/T 15543 per-user':0.013,'IEC 60034-1 motor, short-term':0.015,
            'GB/T 15543 normal':0.02,'GB/T 15543 per-user short-term':0.026,'Illustrative VUF limit':0.03,'GB/T 15543 short-term':0.04}
    rows=[]
    for name,V in limits.items():
        rows.append(dict(limit=name,VUF_limit=V,LVUR_certify_compliant_max=float(D(V)),LVUR_certify_violation_min=float(U(V))))
        print(f"{name:32s} VUF<={V*100:.1f}%:  LVUR<= {down_percent(D(V)):.4f}% certifies compliance; LVUR> {up_percent(U(V)):.4f}% certifies violation")
    # self-consistency: u_plus(D(V))==V and u_minus(U(V))==V
    for V in limits.values(): assert abs(u_plus(D(V))-V)<1e-12 and abs(u_minus(U(V))-V)<1e-12
    json.dump(rows,open(__file__.replace('compliance.py','compliance.json'),'w'),indent=1)

if __name__=='__main__':
    main()
