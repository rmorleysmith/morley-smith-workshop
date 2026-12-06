# Calibration for F2: truncated dyadic model a_j' = lam^{j-1} a_{j-1}^2 - lam^j a_j a_{j+1}.
# Linear moment H = sum q^j a_j, bound T* = 1/((q-1)(1-q/lam) H(0)). Floats not asserted.
import numpy as np
from scipy.integrate import solve_ivp
lam, q = 2.0, 2.0**0.25
for N in (20, 30, 40):
    j = np.arange(N + 1)
    def f(t, a):
        inflow = np.zeros_like(a); inflow[1:] = lam ** j[:-1] * a[:-1] ** 2
        out = np.zeros_like(a); out[:-1] = lam ** j[:-1] * a[:-1] * a[1:]
        return inflow - out
    a0 = np.zeros(N + 1); a0[0] = 1.0
    H0 = (q ** j * a0).sum()
    Tstar = 1 / ((q - 1) * (1 - q / lam) * H0)
    ts = np.linspace(0, Tstar, 400)
    sol = solve_ivp(f, (0, Tstar), a0, t_eval=ts, rtol=1e-9, atol=1e-12, method='LSODA')
    E = (sol.y ** 2).sum(0)
    top = sol.y[-3:] ** 2
    arrive = ts[np.argmax(top.sum(0) > 1e-3 * E[0])] if (top.sum(0) > 1e-3 * E[0]).any() else None
    H = (q ** j[:, None] * sol.y).sum(0)
    print(f"N={N} T*={Tstar:.3f} energy drift={abs(E[-1]-E[0]):.2e} "
          f"energy reaches top 3 shells at t~{arrive} H(T*)={H[-1]:.3g}")
