"""Project the whole ring class orbit, with a single origin, to its unique C3 quotient."""

import json

import cm_points as cm
import gross_data
import numpy as np
import quat

P = gross_data.pari
P("""project3(g,h,U,D)={
  my(t=qfbpow(g,0),start=t,s=[0,0,0],vals=List(),seen=List(),J,a,b,k);
  for(i=0,h-1,
    listput(seen,t); a=component(t,1); b=component(t,2);
    J=mathnfmodid(U-((b+1)/2)*matid(4),a);
    if(abs(matdet(J))!=a^2,error("ideal norm"));
    k=rk_ident(rk_gram(D[1],D[2],D[3],J,a),D[4],D[5]);
    listput(vals,D[6][k]); s[1+i%3]+=D[6][k]; t=qfbred(qfbcomp(t,g)));
  if(t!=start||#Set(Vec(seen))!=h,error("generator"));
  [s,Vec(vals)]}""")


def projection(O, l):
    L = O.L
    R = O.points[0]["order"]
    Z = cm.OrderZ(L.A, R)
    rng = np.random.default_rng(l)
    while True:
        u = [int(t) for t in rng.integers(0, l, 4)]
        if any(u) and Z.nrd(u) % l == 0:
            break
    z = tuple(sum(k * r[i] for k, r in zip(u, R)) for i in range(4))
    J = quat.span([L.A.mul(r, z) for r in R] + [tuple(l * t for t in r) for r in R])
    assert quat.nrd_ideal(L.A, R, J) == l
    T = cm.OrderZ(L.A, quat.right_order(L.A, R, J))
    # The intersection with K contains O_l but misses omega, so is exactly O_l.
    x = tuple(l * t - ((l - 1) // 2 if i == 0 else 0) for i, t in enumerate(O.x))
    v = T.coords(x)
    one = T.coords((1, 0, 0, 0))
    assert any((a + (l - 1) // 2 * b) % l for a, b in zip(v, one))
    disc = -167 * l * l
    cu = P.quadclassunit(disc)
    assert list(cu[1]) == [11 * (l + 1)]
    sign = -1 if 3 in L.F else 1
    D = [
        [cm._pmat(T.C[i].T) for i in range(4)],
        cm._pmat(T.conjM),
        cm._pmat(T.G),
        [list(iv) for iv in L.book.inv],
        L.book.reps,
        [sign * x for x in L.F],
    ]
    s, v = P("project3")(cu[2][0], int(cu[0]), cm._pmat(T.right_mult_matrix(v)), D)
    s = sorted(map(int, s))
    assert len(set(s)) <= 2
    assert sum(s) == L.a(l) * sum(O.F) * sign
    # The order-11 quotient of the cyclic orbit is the base class group.
    base = [sum(map(int, list(v)[i::11])) for i in range(11)]
    assert sorted(base) == sorted(sign * L.a(l) * t for t in O.F)
    return {
        "l": l,
        "ap": L.a(l),
        "sums": s,
        "equal": s[0] == s[2],
        "congruent": len({a % 3 for a in s}) == 1,
    }


if __name__ == "__main__":
    O = cm.CMOrbit(gross_data.Level(17), -167)
    rows = []
    for l in map(int, P.primes([2, 499])):
        if l != 17 and (l + 1) % 3 == 0 and P.kronecker(-167, l) == -1:
            rows.append(projection(O, l))
            print(json.dumps(rows[-1]), flush=True)
    assert len(rows) == 20 and all(r["congruent"] for r in rows)
    assert [(r["l"], r["sums"]) for r in rows if r["equal"]] == [
        (59, [-12] * 3),
        (149, [-10] * 3),
    ]
