# Brandt traces and Ramanujan's τ (STRUCTURES 1.308)

`brandt_trace_check.py` checks, in exact arithmetic, that the trace of the weight-`k` Brandt matrix at a prime `p`
is computed equally by three routes:

1. from the lattice vectors of the maximal orders built by `../bocherer389/qalg.py`;
2. from class numbers, `Σ_t P_k(t, m)·H_p(4m − t²)`;
3. from Hecke traces on `S_k(Γ₀(p))`.

It also checks that `τ(m)` fills the old part of `S₁₂(Γ₀(p))`, and the level-one formulas of Kronecker–Hurwitz and
Eichler–Selberg for `Δ`.

```bash
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python -I brandt_trace_check.py 100
```

The argument is the largest `m` (default 100). The run takes about 65 s and prints `ALL BRANDT TRACE CHECKS PASSED`.
Levels: 11, 17, 19, 37, 43, 53, 61, 67, 73, 89, 109, 113, 389 (`qalg.maximal_order` covers every prime `p ≥ 5`; `p ≡ 1 (mod 8)` uses Pizer's auxiliary prime).
Weights: 2, 4, 6, 8, 12.
