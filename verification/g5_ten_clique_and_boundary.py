"""Symbolic 10-clique identities and G5 (Bol 5-web) boundary resolutions on M_{0,5}(F).

Certifies:
1. Symbolic identities for the field-general 10-clique bound:
   - Chasles identity: cross-ratio (y1, y2; y3, y4) = a identically.
   - V4-coset equations: (x-1)(y_{pi(2)}-1) - (a-1)(y-1) for the 3 double transpositions,
     and char-2 non-vanishing of x(Q_sigma) - x0 when x0 = y0^2.
   - Char-3 (a = -1) S4 classification: 6 transpositions impossible, 8 three-cycles in 4 pairs,
     each of which makes one projected point illegal, 9 derangements in 3 mutually incompatible
     triples, each with at most one vertex adjacent to P.
   - Explicit 10-clique over Q(omega) (omega^2 + omega + 1 = 0), valid in every char != 2,3.
2. Finite boundary resolutions and group structure at q = 5, 7, 8, 9 (using nauty dreadnaut):
   - q=5: |Aut(G5)| = 720 (S6 on K6), index 6.
   - q=7: |Aut(G5)| = 240 (S5 x C2), 2 resolutions sharing the 10 equianharmonic fibres (c_i in {3,5}).
   - q=8: |Aut(G5)| = 720 (S5 x S3), 2 disjoint resolutions, 3 S5-central involutions inverting Frobenius.
   - q=9: |Aut(G5)| = 480 (S5 x C2 x C2), 2 resolutions sharing the 5 disjoint fibres c_i = 2 (= -1),
     central involution fixing all 30 points of those 5 fibres and swapping the remaining 12 in 6 pairs.
3. The attained values of the four-point refinements at q = 8, 9, 11, 16, 17, 27: over every fibre
   x = a, the largest clique with four vertices on the fibre and at least one outside it has 5, 6, 6,
   7, 6, 6 vertices, with an explicit clique of that size. By the S5 symmetry these fibres stand for
   all. The value at a = -1 is recorded too, and is null in characteristic 2. Only vertices of G5 count: a projection to 0, 1, a or infinity is rejected. The largest
   non-fibre clique of the whole graph is recorded beside it.

Replay (working directory verification/):
  nix-shell -p nauty 'python3.withPackages (p: [p.sympy])' --run 'python3 g5_ten_clique_and_boundary.py --check g5_ten_clique_and_boundary.json'
"""
import argparse, hashlib, json, os, sys
from collections import Counter, defaultdict
from itertools import combinations, permutations
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bol_web_census as m


def without_factors(p, factors):
    """The polynomial p after every power of the given factors has been divided out."""
    for factor in factors:
        factor = sp.Poly(factor, *p.gens, domain=p.domain)
        if factor.is_ground:
            continue
        while not p.is_zero:
            quotient, remainder = sp.div(p, factor)
            if not remainder.is_zero:
                break
            p = quotient
    return p


def verify_symbolic():
    a, x0, y0 = sp.symbols('a x0 y0')
    y1 = y0
    y2 = a * y0 / x0
    y3 = sp.simplify(1 + (a - 1) * (y0 - 1) / (x0 - 1))
    rhs = (a - 1) * x0 * (y0 - 1) / (a * y0 * (x0 - 1))
    y4 = sp.simplify(1 / (1 - rhs))
    Y = [y1, y2, y3, y4]

    # 1. Chasles cross-ratio
    cr = sp.simplify((y1 - y3) * (y2 - y4) / ((y1 - y4) * (y2 - y3)))
    assert cr == a, cr

    # 2. V4-coset equations (cleared denominators)
    expected_v4 = {
        "(01)(23)": (x0 - y0**2, (1, 0, 3, 2)),
        "(02)(13)": (x0 + y0**2 - 2*y0, (2, 3, 0, 1)),
        "(03)(12)": (2*x0*y0 - x0 - y0**2, (3, 2, 1, 0)),
    }
    v4_factors = {}
    for name, (fac, pi) in expected_v4.items():
        y = Y[pi[0]]
        x = sp.simplify(a * y / Y[pi[1]])
        eq = sp.together((x - 1) * (Y[pi[2]] - 1) - (a - 1) * (y - 1))
        num, _ = sp.fraction(eq)
        # Verify fac divides num and quotient is a product of legality factors
        q_poly, r_poly = sp.div(sp.Poly(num, a, x0, y0), sp.Poly(fac, a, x0, y0))
        assert r_poly.is_zero, (name, r_poly)
        legal = [a, a - 1, x0, x0 - 1, x0 - a, y0, y0 - 1, x0 - y0] + [sp.fraction(sp.together(v))[1] for v in Y[1:]]
        unit = without_factors(q_poly, legal)
        assert unit.is_ground and unit.LC() in (1, -1), (name, unit)
        v4_factors[name] = str(sp.factor(fac))
        # Char-2 check: substitute x0 = y0^2 into numerator of (x - x0) mod 2
        dx_num, _ = sp.fraction(sp.together(x - x0))
        dx_sub = sp.Poly(sp.expand(dx_num.subs(x0, y0**2)), a, y0, modulus=2)
        # Must be a product of powers of (a + y0^2), y0, and (y0 + 1) (all nonzero by legality)
        q2_rem = dx_sub
        for lfac in (a + y0**2, y0, y0 + 1):
            fp = sp.Poly(lfac, a, y0, domain=sp.GF(2))
            while not q2_rem.is_zero:
                qq, rr = sp.div(q2_rem, fp, domain=sp.GF(2))
                if rr.is_zero:
                    q2_rem = qq
                else:
                    break
        assert q2_rem.is_one, (name, q2_rem)

    # 3. Char-3 (a = -1) S4 classification
    Y3 = [yi.subs(a, -1) for yi in Y]
    char3_classes = defaultdict(list)
    for pi in permutations(range(4)):
        if pi == (0, 1, 2, 3):
            continue
        y = Y3[pi[0]]
        x = sp.simplify((-1) * y / Y3[pi[1]])
        eq = sp.together((x - 1) * (Y3[pi[2]] - 1) - (-2) * (y - 1))
        num, _ = sp.fraction(eq)
        p3 = sp.Poly(num, x0, y0, modulus=3)
        for lfac in (x0 + 1, x0 - y0, y0 - 1, x0 - 1, x0, y0):
            fp = sp.Poly(lfac, x0, y0, domain=sp.GF(3))
            while not p3.is_zero:
                qq, rr = sp.div(p3, fp, domain=sp.GF(3))
                if rr.is_zero:
                    p3 = qq
                else:
                    break
        # Normalize leading coeff to 1 in GF(3), whose elements sympy writes as -1, 0, 1
        if not p3.is_zero and p3.LC() in (2, -1):
            p3 = sp.Poly(-p3.as_expr(), x0, y0, modulus=3)
        char3_classes[str(p3.as_expr())].append(list(pi))

    def mod3(expr, *gens):
        p = sp.Poly(sp.fraction(sp.together(expr))[0], *gens, modulus=3)
        return -p if p.LC() in (2, -1) else p

    # The four classes of 3-cycles: each equation is the one that makes a projected point illegal.
    y4_den = sp.fraction(sp.together(Y3[3]))[1]
    illegal = {'y1 = a': Y3[0] + 1, 'y2 = 1': Y3[1] - 1, 'y3 = 0': Y3[2], 'y4 = infinity': y4_den}
    illegal = {str(mod3(expr, x0, y0).as_expr()): what for what, expr in illegal.items()}
    three_cycles, derangements = {}, {}
    for poly, perms in char3_classes.items():
        fixed = {sum(pi[i] == i for i in range(4)) for pi in perms}
        if fixed == {1}:
            three_cycles[poly] = illegal[poly]
        elif fixed == {0}:
            derangements[poly] = perms
    assert len(three_cycles) == 4 and len(set(three_cycles.values())) == 4
    assert sorted(map(len, derangements.values())) == [3, 3, 3]

    # Two classes of derangements meet only where y0 is 0 or 1.
    meets = {}
    for p, r in combinations(sorted(derangements), 2):
        p, r = sp.sympify(p, {'x0': x0, 'y0': y0}), sp.sympify(r, {'x0': x0, 'y0': y0})
        common = sp.Poly(sp.resultant(p, r, x0), y0, modulus=3)
        assert not common.is_zero and without_factors(common, (y0, y0 - 1)).is_ground, (p, r, common)
        meets[f'{p} and {r}'] = str(common.as_expr())

    # A derangement needs x(Q) = x0 for adjacency. In each class at most one permutation allows it.
    for poly, perms in derangements.items():
        x_of = sp.solve(sp.sympify(poly, {'x0': x0, 'y0': y0}), x0)
        assert len(x_of) == 1
        at = {x0: x_of[0]}
        legal = [mod3(e.subs(at), y0).as_expr() for e in (x0, x0 - 1, x0 + 1, x0 - y0, y0, y0 - 1, y0 + 1)]
        conditions = []
        for pi in perms:
            dx = sp.together((-Y3[pi[0]] / Y3[pi[1]] - x0).subs(at))
            conditions.append(without_factors(mod3(dx, y0), legal))
        for p, r in combinations(conditions, 2):
            assert sp.gcd(p, r).is_ground, (poly, p, r)

    # 4. Explicit 10-clique over Q(w), w^2 + w + 1 = 0
    w = sp.Symbol('w')
    def red(expr):
        num, den = sp.fraction(sp.together(expr))
        _, r_den = sp.div(sp.Poly(den, w), sp.Poly(w**2 + w + 1, w))
        c1, c0 = r_den.coeff_monomial(w), r_den.coeff_monomial(1)
        conj = c0 + c1 * (-1 - w)
        norm = sp.expand(c0**2 - c0*c1 + c1**2)
        _, r_num = sp.div(sp.Poly(sp.expand(num * conj), w), sp.Poly(w**2 + w + 1, w))
        return sp.simplify(r_num.as_expr() / norm)

    def coords_w(x, y):
        c2 = red(x / y)
        c3 = red((x - 1) / (y - 1))
        return (red(x), red(y), c2, c3, red(c2 / c3))

    yL = [w + 1, -w - 1, (1 - w) / 3, 1 - w]
    a_val = -w
    pts10 = [(a_val, y) for y in yL]
    for pi in [(0,1,2,3), (1,0,3,2), (0,3,1,2), (2,1,3,0), (3,1,0,2), (0,2,3,1)]:
        y = yL[pi[0]]
        pts10.append((red(a_val * y / yL[pi[1]]), y))
    assert len(set(pts10)) == 10
    W10 = [coords_w(*pt) for pt in pts10]
    for i in range(10):
        for j in range(i + 1, 10):
            assert sum(W10[i][c] == W10[j][c] for c in range(5)) == 1

    return dict(
        chasles_cross_ratio=str(cr),
        v4_factors=v4_factors,
        char2_v4_excluded=True,
        char3_s4_classes={k: len(v) for k, v in sorted(char3_classes.items())},
        char3_three_cycles_force=three_cycles,
        char3_derangement_classes_meet=meets,
        char3_one_neighbour_per_derangement_class=True,
        explicit_10_clique_Q_omega=[[str(x), str(y)] for x, y in pts10],
    )


def analyze_boundary(q):
    f, pts, idx, words = m.build(q)
    n = len(pts)
    e5 = m.agree_edges(words, 5)
    both = e5 + [(b, a) for a, b in e5]
    order, gens = m.dreadnaut(n, both, [list(range(n))])
    R0 = frozenset(
        frozenset(frozenset(i for i, w in enumerate(words) if w[c] == val)
                  for val in sorted({w[c] for w in words}))
        for c in range(5)
    )
    def apply_res(g, R):
        return frozenset(frozenset(frozenset(g[i] for i in blk) for blk in part) for part in R)
    def comp(g, h):
        return tuple(g[h[i]] for i in range(n))
    def perm_order(p):
        ident = tuple(range(n))
        k = 1; cur = p
        while cur != ident:
            cur = comp(p, cur); k += 1
        return k

    ident = tuple(range(n))
    seen = {ident}
    front = [ident]
    while front:
        nxt = []
        for h in front:
            for g in gens:
                c = comp(g, h)
                if c not in seen:
                    seen.add(c); nxt.append(c)
        front = nxt
    assert len(seen) == order

    orbit_R0 = {apply_res(g, R0) for g in seen}
    s1, s2, s3, tau, frob = m.explicit_maps(f, pts, idx)
    s5_gens = [tuple(g) for g in (s1, s2, s3, tau)]
    amb_gens = s5_gens + [tuple(frob)]
    swappers = [g for g in seen if apply_res(g, R0) != R0]
    central_swappers = [g for g in swappers if all(comp(g, a) == comp(a, g) for a in amb_gens)]
    s5_central = [g for g in swappers if all(comp(g, a) == comp(a, g) for a in s5_gens)]

    rec = dict(
        q=q, vertices=n, aut_G5=order, ambient_S5=120 * f.e,
        index=order // (120 * f.e),
        orbit_R0_size=len(orbit_R0),
        num_central_swappers=len(central_swappers),
        num_s5_central_swappers=len(s5_central),
    )
    if central_swappers:
        g = central_swappers[0]
        rec['central_swapper_order'] = perm_order(g)
        rec['central_swapper_fixed_pts'] = sum(g[i] == i for i in range(n))
    elif s5_central:
        g = s5_central[0]
        rec['s5_central_swapper_order'] = perm_order(g)
        rec['s5_central_swapper_fixed_pts'] = sum(g[i] == i for i in range(n))

    if len(orbit_R0) == 2:
        R1 = next(R for R in orbit_R0 if R != R0)
        fib0 = set().union(*R0)
        fib1 = set().union(*R1)
        shared = fib0 & fib1
        shared_labels = []
        for b in shared:
            v0 = next(iter(b))
            for c in range(5):
                if all(words[i][c] == words[v0][c] for i in b):
                    shared_labels.append([c, words[v0][c]])
        rec['shared_fibres_count'] = len(shared)
        rec['shared_fibres'] = sorted(shared_labels)
    return rec


def vertices_on_fibre(idx, a, ys):
    """The vertices (a, y) for y in ys. Fails when one of them is not a vertex of G5(F_q)."""
    missing = [y for y in ys if (a, y) not in idx]
    if missing:
        raise ValueError(f'not vertices on x = {a}: y in {missing}')
    return [idx[(a, y)] for y in ys]


def check_witness(words, members):
    """members are distinct, pairwise adjacent, in no common fibre, with exactly four on some fibre."""
    assert len(set(members)) == len(members)
    assert all(any(s == t for s, t in zip(words[u], words[v])) for u, v in combinations(members, 2))
    sizes = [n for c in range(5) for n in Counter(words[i][c] for i in members).values()]
    assert max(sizes) == 4 < len(members)


def four_point_clique_maximum(q):
    """Largest cliques of G5(F_q) that contain four vertices of a fibre x = a but are not inside it.

    An outside vertex P joins four vertices of the fibre exactly when it agrees with one of them in
    each of c1, ..., c4. Vertices P for which one of those four does not exist are counted and left out."""
    f, pts, idx, words = m.build(q)
    edges = m.agree_edges(words, 5)
    adj = [0] * len(pts)
    for u, v in edges:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    minus_one = f.neg[1]
    best, inadmissible, witness = {}, 0, []
    for a in range(2, q):
        on_fibre = {(c, words[i][c]): i for i in range(len(pts)) if words[i][0] == a for c in range(1, 5)}
        buckets = defaultdict(int)
        for i, w in enumerate(words):
            if w[0] == a:
                continue
            four = [on_fibre.get((c, w[c])) for c in range(1, 5)]
            # The projections by their formulas; the denominator of the fourth can vanish.
            den = f.sub(1, f.div(f.mul_t[w[4]][f.sub(a, 1)], a))
            ys = [w[1], f.div(a, w[2]), f.add_t[1][f.div(f.sub(a, 1), w[3])], f.inv[den] if den else None]
            if None in four:
                inadmissible += 1
                try:
                    vertices_on_fibre(idx, a, ys)
                except ValueError:
                    continue
                raise AssertionError(('inadmissible projection accepted', q, a, pts[i]))
            assert vertices_on_fibre(idx, a, ys) == four and len(set(four)) == 4
            buckets[frozenset(four)] |= 1 << i
        best[a] = 0
        for four, outside in sorted(buckets.items(), key=lambda item: sorted(item[0])):
            size = m.max_clique_size(adj, outside)
            best[a] = max(best[a], size)
            if 4 + size > len(witness):
                members = [i for i in range(len(pts)) if outside >> i & 1]
                chosen = next(c for c in combinations(members, size)
                              if all(adj[u] >> v & 1 for u, v in combinations(c, 2)))
                witness = sorted(four) + list(chosen)
    check_witness(words, witness)
    assert len(witness) == 4 + max(best.values())
    return dict(q=q, vertices=len(pts), modulus=f.mod, inadmissible_projections=inadmissible,
                max_outside_a_minus_one=best.get(minus_one), max_outside=max(best.values()),
                max_clique_with_four_on_fibre=len(witness),
                max_nonfibre_clique=m.max_nonfibre_clique(words, 5, edges, len(pts)),
                witness=[list(pts[i]) for i in witness])


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--out'); g.add_argument('--check')
    args = ap.parse_args()
    data = dict(
        schema='g5-ten-clique-and-boundary/2',
        symbolic=verify_symbolic(),
        boundary=[analyze_boundary(q) for q in (5, 7, 8, 9)],
        four_point_cliques=[four_point_clique_maximum(q) for q in (8, 9, 11, 16, 17, 27)],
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
