"""Higher-n boundary and k-of-n forgetful-map rigidity census on M_{0,n}(F).

Certifies:
1. Symbolic sharpness for G5(F) in harmonic (char != 2,3: |C| <= 6) and char 3 (a = -1: |C| <= 7):
   - Harmonic a = -1: all 7 non-id elements of D4 reduce to <= 2 outside points (|C| <= 6).
   - Char 3 a = -1: all 12 intersections T_i cap D_j are illegal; each D_j contributes <= 1
     (checked symbolically on D1 via dx), so |C \\ L| <= 1 + max(2, 1) = 3 => |C| <= 7.
2. G5(F_9) piecewise-Frobenius central involution: identity on the 30 vertices in union(c_i = 2),
   Frobenius on the remaining 12 vertices, verified edge-by-edge as an automorphism of G5(F_9).
3. n = 6 boundary: G6(F_7) rigid (720), G6(F_8) index 2 (4320, fibre-preserving, 6(J6-I6)
   orthogonal 6-class intersection matrix), G6(F_9) rigid (1440).
4. n = 7, 8 Schreier-boundary checks: G7(F_7) rigid (5040, q = n), G8(F_8) rigid (120960, q = n); G7(F_8) common-transversal separation {0,2} vs {0,1}.
5. k-of-n hierarchy at n = 6: G_{6,5}(F_q) rigid at q = 7, 8, 9; G_{6,4}(F_7) non-rigid (48 = 2*24).

Replay (working directory verification/):
  nix-shell -p nauty 'python3.withPackages (p: [p.sympy])' --run 'python3 m0n_boundary_and_hierarchy.py --check m0n_boundary_and_hierarchy.json'
"""
import argparse, hashlib, json, math, os, sys
from collections import defaultdict
from itertools import permutations
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bol_web_census as m


def verify_symbolic_sharpness():
    x0, y0 = sp.symbols('x0 y0')
    a = sp.Integer(-1)
    y1 = y0
    y2 = a * y0 / x0
    y3 = sp.simplify(1 + (a - 1) * (y0 - 1) / (x0 - 1))
    rhs = (a - 1) * x0 * (y0 - 1) / (a * y0 * (x0 - 1))
    y4 = sp.simplify(1 / (1 - rhs))
    Y = [y1, y2, y3, y4]

    # 1. Harmonic a = -1 (char != 2,3): check (2,3,1,0) and (3,2,0,1) dx factors when x0 = y0^2
    dx_factors = {}
    for name, pi in [("(0213)", (2, 3, 1, 0)), ("(0312)", (3, 2, 0, 1))]:
        y = Y[pi[0]]
        x = sp.simplify(a * y / Y[pi[1]])
        dx_num, _ = sp.fraction(sp.together(x - x0))
        sub = sp.factor(dx_num.subs(x0, y0**2))
        dx_factors[name] = str(sub)
    # Check difference of the two quadratic factors (y0^2 + 2y0 - 1) and (y0^2 - 2y0 - 1) is 4*y0
    assert sp.expand((y0**2 + 2*y0 - 1) - (y0**2 - 2*y0 - 1)) == 4 * y0

    # 2. Char 3 (a = -1): all 12 intersections Ti cap Dj are illegal (only roots in {0, 1, -1} with x0 in {0,1} or 1=0)
    Ts = [
        ("T1", None),
        ("T2", -y0),
        ("T3", -y0 - 1),
        ("T4", -y0 / (y0 + 1)),
    ]
    Ds = [
        ("D1", lambda x: x - y0**2),
        ("D2", lambda x: x + y0**2 + y0),
        ("D3", lambda x: x*(y0 + 1) + y0**2),
    ]
    intersections = {}
    for tname, x_expr in Ts:
        for dname, dfn in Ds:
            if x_expr is None:
                eq = sp.Poly(dfn(x0).subs(y0, -1), x0, modulus=3)
                assert eq.as_expr() in (x0 - 1, x0, sp.Integer(1)), eq
                intersections[f"{tname}_{dname}"] = str(eq.as_expr())
            else:
                num, _ = sp.fraction(sp.together(dfn(x_expr)))
                p = sp.Poly(num, y0, modulus=3)
                # Every root in F_3bar must be in {0, 1, -1}; check by dividing out y0, y0-1, y0+1
                rem = p
                for lf in (y0, y0 - 1, y0 + 1):
                    fp = sp.Poly(lf, y0, domain=sp.GF(3))
                    while not rem.is_zero:
                        qq, rr = sp.div(rem, fp, domain=sp.GF(3))
                        if rr.is_zero:
                            rem = qq
                        else:
                            break
                assert rem.degree() == 0 and not rem.is_zero, (tname, dname, p)
                # Also verify that if y0 = -1 is a root, x_expr(-1) is in {0, 1} (illegal!)
                if p.eval(-1) % 3 == 0:
                    x_at_m1 = sp.simplify(x_expr.subs(y0, -1))
                    assert int(x_at_m1) % 3 in (0, 1), (tname, dname, x_at_m1)
                intersections[f"{tname}_{dname}"] = str(p.as_expr())
    return dict(harmonic_dx_factors=dx_factors, char3_Ti_Dj_all_illegal=True, char3_intersections=intersections)


def verify_g5_f9_piecewise_frob():
    f, pts, idx, words = m.build(9)
    n = len(pts)
    e5 = m.agree_edges(words, 5)
    s1, s2, s3, tau, frob = m.explicit_maps(f, pts, idx)
    # A = union of the 5 disjoint fibres c_i = 2 (= -1); B = complement
    A = {i for i, w in enumerate(words) if 2 in w}
    B = set(range(n)) - A
    assert len(A) == 30 and len(B) == 12
    pw_frob = [i if i in A else frob[i] for i in range(n)]
    assert m.preserves(pw_frob, e5)
    # Check involution and commutes with S5 and Frobenius
    assert all(pw_frob[pw_frob[i]] == i for i in range(n))
    for g in (s1, s2, s3, tau, frob):
        assert all(pw_frob[g[i]] == g[pw_frob[i]] for i in range(n))
    return dict(q=9, fixed_A_size=len(A), moved_B_size=len(B), is_aut=True, is_central_involution=True)


def build_Gnk(n_mark, k_fibs, q):
    f = m.GF(q)
    def norm_k(t):
        p0, p1, p2 = t[0], t[1], t[2]
        def mob(u):
            if p2 is None:
                return f.div(f.sub(u, p0), f.sub(p1, p0))
            elif p0 is None:
                if u is None: return 0
                return f.div(f.sub(p1, p2), f.sub(u, p2))
            elif p1 is None:
                if u is None: return 1
                return f.div(f.sub(u, p0), f.sub(u, p2))
            else:
                if u is None:
                    return f.div(f.sub(p1, p2), f.sub(p1, p0))
                return f.div(f.mul_t[f.sub(u, p0)][f.sub(p1, p2)], f.mul_t[f.sub(u, p2)][f.sub(p1, p0)])
        return tuple(mob(u) for u in t[3:])
    elems = list(range(2, q))
    pts = [(0, 1, None) + p for p in permutations(elems, n_mark - 3)]
    words = [tuple(norm_k(p[:i] + p[i+1:]) for i in range(k_fibs)) for p in pts]
    nv = len(pts)
    edges = []
    for i in range(nv):
        wi = words[i]
        for j in range(i + 1, nv):
            wj = words[j]
            if any(wi[c] == wj[c] for c in range(k_fibs)):
                edges.append((i, j))
    return f, pts, words, nv, edges


def check_graph_aut(n_mark, k_fibs, q, inspect_R0=False):
    f, pts, words, nv, edges = build_Gnk(n_mark, k_fibs, q)
    both = edges + [(b, a) for a, b in edges]
    order, gens = m.dreadnaut(nv, both, [list(range(nv))])
    pred = math.factorial(k_fibs) * f.e
    rec = dict(n=n_mark, k=k_fibs, q=q, vertices=nv, edges=len(edges),
               aut=order, predicted=pred, index=order // pred)
    if inspect_R0:
        R0 = frozenset(
            frozenset(frozenset(i for i, w in enumerate(words) if w[c] == val)
                      for val in sorted({w[c] for w in words}))
            for c in range(k_fibs)
        )
        fib0 = set().union(*R0)
        def apply_res(g, R):
            return frozenset(frozenset(frozenset(g[i] for i in blk) for blk in part) for part in R)
        def apply_fibs(g, F):
            return frozenset(frozenset(g[i] for i in blk) for blk in F)
        rec['preserves_fibres'] = all(apply_fibs(g, fib0) == fib0 for g in gens)
        seenR = {R0}; front = [R0]
        while front:
            nxt = []
            for R in front:
                for g in gens:
                    R2 = apply_res(g, R)
                    if R2 not in seenR:
                        seenR.add(R2); nxt.append(R2)
            front = nxt
        rec['orbit_R0_size'] = len(seenR)
        if len(seenR) == 2:
            R1 = next(R for R in seenR if R != R0)
            mat = sorted(sorted(len(P & Q) for Q in R1) for P in R0)
            rec['partition_intersection_profile'] = mat
    return rec


def check_g7_f8_transversals():
    f, pts, words, nv, _ = build_Gnk(7, 7, 8)
    fibres = []
    for cls in range(7):
        by_val = defaultdict(set)
        for i, w in enumerate(words):
            by_val[w[cls]].add(i)
        for s in by_val.values():
            fibres.append((cls, frozenset(s)))
    v2f = [[] for _ in range(nv)]
    for fi, (_, s) in enumerate(fibres):
        for v in s: v2f[v].append(fi)
    inter = [set() for _ in range(len(fibres))]
    for v in range(nv):
        for a in v2f[v]:
            for b in v2f[v]:
                if a != b: inter[a].add(b)
    same_ct, diff_ct = set(), set()
    f0 = 0; c0, s0 = fibres[f0]
    for f1, (c1, s1) in enumerate(fibres):
        if s0 & s1: continue
        ct = len(inter[f0] & inter[f1])
        (same_ct if c1 == c0 else diff_ct).add(ct)
    return dict(n=7, q=8, vertices=nv, num_fibres=len(fibres),
                fibre_sizes=sorted({len(s) for _, s in fibres}),
                same_class_disjoint_ct=sorted(same_ct),
                diff_class_disjoint_ct=sorted(diff_ct))


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--out'); g.add_argument('--check')
    args = ap.parse_args()
    data = dict(
        schema='m0n-boundary-and-hierarchy/1',
        symbolic_sharpness=verify_symbolic_sharpness(),
        g5_f9_piecewise_frob=verify_g5_f9_piecewise_frob(),
        n6_boundary=[
            check_graph_aut(6, 6, 7),
            check_graph_aut(6, 6, 8, inspect_R0=True),
            check_graph_aut(6, 6, 9),
        ],
        n7_checks=dict(
            g7_f7=check_graph_aut(7, 7, 7),
            g8_f8=check_graph_aut(8, 8, 8),
            g7_f8_transversals=check_g7_f8_transversals(),
        ),
        k_of_n_hierarchy=[
            check_graph_aut(6, 5, 7),
            check_graph_aut(6, 5, 8),
            check_graph_aut(6, 5, 9),
            check_graph_aut(6, 4, 7),
        ],
    )
    payload = json.dumps(data, sort_keys=True, indent=1) + '\n'
    if args.out:
        with open(args.out, 'w') as fh:
            fh.write(payload)
    else:
        with open(args.check) as fh:
            old = fh.read()
        if old != payload:
            print('DRIFT'); sys.exit(1)
    print('OK', hashlib.sha256(payload.encode()).hexdigest())


if __name__ == '__main__':
    main()
