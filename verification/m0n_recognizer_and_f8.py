"""Deterministic O(|V| + |E|*n^2) adjacency-list recognizer for G_n(F_q) (n >= 6)
and certification of the F_8 S_n x S_3 group-theoretic tower.

Algorithm (recognize_Gn):
  Input: adjacency lists `adj` of an unlabelled graph G and target (n, q) with
         (n >= 7 and q >= n + 1) or (n == 6 and q >= 10).
  1. Check |V| = (q-2)(q-3)...(q-n+2) and regularity d = n*(q-n+1).
  2. Extract fibres via L = {u, v} U (N(u) cap N(v)) for each uncovered edge uv
     (valid because G_n(F_q) has zero non-fibre triangles for all n >= 6).
  3. Group fibres into n fibration classes via connected components of
     "disjoint and > tau common transversals" (tau = 1 for n >= 7, 4 for n = 6).
  4. Recursively quotient along the last class down to n = 5 (each quotient is
     G_{m-1}(F_q) with its m-1 classes already known).
  5. At n = 5, solve the (x, y) coordinates from the first 4 classes via
     propagation on the division/shifted-division tables.
  6. Lift back up m = 6..n: for each vertex v, x_{m-3}(v) is the unique missing
     x_{m-4}-value among the P_{m-1}-fibres meeting L_{m-2}(v).
  7. Independently verify the output coordinate map phi: V -> M_{0,n}(F_q) is a
     bijection preserving every edge of G (both directions).

Also certifies the F_8 S_n x S_3 tower via explicit normalizer quotients:
  - n = 5: H = V_4 <= S_5,        |N_{S_5}(H)/H| = 6  (S_3, 2x Frobenius)
  - n = 6: H = S_3^reg <= S_6,    |N_{S_6}(H)/H| = 6  (S_3, 2x Frobenius)
  - n = 7: H = D_7 <= S_7,        |N_{S_7}(H)/H| = 3  (C_3, Frobenius only)

Replay (working directory verification/):
  nix shell nixpkgs#python3 --command python3 m0n_recognizer_and_f8.py --check m0n_recognizer_and_f8.json
"""
import argparse, hashlib, json, os, random, sys, time
from collections import defaultdict, deque
from itertools import permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bol_web_census as m


def build_Gn_adj(n_mark, q):
    """Build standard G_n(F_q) adjacency lists and vertex tuples (0,1,inf,x1,...,x_{n-3})."""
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
                return f.div(f.mul_t[f.sub(u, p0)][f.sub(p1, p2)],
                             f.mul_t[f.sub(u, p2)][f.sub(p1, p0)])
        return tuple(mob(u) for u in t[3:])

    elems = list(range(2, q))
    pts = [p for p in permutations(elems, n_mark - 3)]
    nv = len(pts)
    adj = [set() for _ in range(nv)]
    for c in range(n_mark):
        buckets = defaultdict(list)
        for i, p in enumerate(pts):
            full = (0, 1, None) + p
            key = norm_k(full[:c] + full[c + 1:])
            buckets[key].append(i)
        for grp in buckets.values():
            for a in grp:
                adj[a].update(grp)
    for i in range(nv):
        adj[i].discard(i)
    return f, pts, adj


def scramble_graph(adj, seed):
    rng = random.Random(seed)
    nv = len(adj)
    perm = list(range(nv))
    rng.shuffle(perm)
    new_adj = [set() for _ in range(nv)]
    for u in range(nv):
        pu = perm[u]
        new_adj[pu] = {perm[v] for v in adj[u]}
    return new_adj, perm


def solve_n5_from_classes(f, nv, classes):
    """Given M_{0,5}(F_q) vertex set 0..nv-1 and its 5 fibration classes (each a list of
    frozenset fibres of size q-3), recover coordinates (x, y) in (F_q \\ {0,1})^2, x != y."""
    q = f.q
    if len(classes) != 5:
        return None
    P0, P1, P2, P3, P4 = classes[4], classes[3], classes[1], classes[0], classes[2]
    if any(len(P) != q - 2 for P in (P0, P1, P2, P3)):
        return None
    v2p = [[0] * nv for _ in range(4)]
    for c, P in enumerate((P0, P1, P2, P3)):
        for fi, blk in enumerate(P):
            for v in blk:
                v2p[c][v] = fi
    p0_to_p1 = {}
    p1_to_p0 = {}
    for i, b0 in enumerate(P0):
        disj = [j for j, b1 in enumerate(P1) if b0.isdisjoint(b1)]
        if len(disj) != 1:
            return None
        p0_to_p1[i] = disj[0]
        p1_to_p0[disj[0]] = i
    if len(p1_to_p0) != q - 2:
        return None

    pair_to_v = {}
    for v in range(nv):
        i0 = v2p[0][v]
        i1 = p1_to_p0[v2p[1][v]]
        if i0 == i1:
            return None
        pair_to_v[(i0, i1)] = v
    if len(pair_to_v) != nv:
        return None

    for cand0 in range(2, q):
        for cand1 in range(2, q):
            if cand1 == cand0:
                continue
            lbl = [None] * (q - 2)
            c2_val = [None] * (q - 2)
            c3_val = [None] * (q - 2)
            lbl[0] = cand0
            lbl[1] = cand1
            used = {cand0, cand1}
            ok = True
            changed = True
            while changed and ok:
                changed = False
                for i in range(q - 2):
                    if lbl[i] is None:
                        continue
                    for j in range(q - 2):
                        if i == j or lbl[j] is None:
                            continue
                        v = pair_to_v[(i, j)]
                        k2, k3 = v2p[2][v], v2p[3][v]
                        v2 = f.div(lbl[i], lbl[j])
                        v3 = f.div(f.sub(lbl[i], 1), f.sub(lbl[j], 1))
                        if c2_val[k2] is None:
                            c2_val[k2] = v2; changed = True
                        elif c2_val[k2] != v2:
                            ok = False; break
                        if c3_val[k3] is None:
                            c3_val[k3] = v3; changed = True
                        elif c3_val[k3] != v3:
                            ok = False; break
                    if not ok:
                        break
                if not ok:
                    break
                for i in range(q - 2):
                    for j in range(q - 2):
                        if i == j:
                            continue
                        if (lbl[i] is None) == (lbl[j] is None):
                            continue
                        v = pair_to_v[(i, j)]
                        k2, k3 = v2p[2][v], v2p[3][v]
                        if lbl[i] is not None and lbl[j] is None:
                            val = None
                            if c2_val[k2] is not None:
                                val = f.div(lbl[i], c2_val[k2])
                            elif c3_val[k3] is not None:
                                val = f.add_t[1][f.div(f.sub(lbl[i], 1), c3_val[k3])]
                            if val is not None:
                                if val in (0, 1) or val in used:
                                    ok = False; break
                                lbl[j] = val; used.add(val); changed = True
                        elif lbl[j] is not None and lbl[i] is None:
                            val = None
                            if c2_val[k2] is not None:
                                val = f.mul_t[c2_val[k2]][lbl[j]]
                            elif c3_val[k3] is not None:
                                val = f.add_t[1][f.mul_t[c3_val[k3]][f.sub(lbl[j], 1)]]
                            if val is not None:
                                if val in (0, 1) or val in used:
                                    ok = False; break
                                lbl[i] = val; used.add(val); changed = True
                    if not ok:
                        break
            if ok and all(x is not None for x in lbl):
                coords = [(lbl[v2p[0][v]], lbl[p1_to_p0[v2p[1][v]]]) for v in range(nv)]
                p4_ok = True
                for blk in P4:
                    vals = set()
                    for v in blk:
                        x, y = coords[v]
                        c2 = f.div(x, y)
                        c3 = f.div(f.sub(x, 1), f.sub(y, 1))
                        vals.add(f.div(c2, c3))
                    if len(vals) != 1:
                        p4_ok = False; break
                if p4_ok:
                    return coords
    return None


def solve_recursive(f, nv, classes, m_mark):
    """Recursively recover coordinates (x_1, ..., x_{m-3}) from m fibration classes."""
    if m_mark == 5:
        return solve_n5_from_classes(f, nv, classes)
    q = f.q
    P_last = classes[-1]
    P_prev = classes[-2]
    N_quot = len(P_last)
    v2last = [0] * nv
    for qi, blk in enumerate(P_last):
        for v in blk:
            v2last[v] = qi
    quot_classes = []
    for c in range(m_mark - 1):
        parent = list(range(N_quot))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for blk in classes[c]:
            it = iter(blk)
            r0 = find(v2last[next(it)])
            for v in it:
                r1 = find(v2last[v])
                if r0 != r1:
                    parent[r1] = r0
        comps = defaultdict(list)
        for qi in range(N_quot):
            comps[find(qi)].append(qi)
        qcls = [frozenset(vs) for vs in comps.values()]
        expected_fsize = q - (m_mark - 1) + 2
        if any(len(b) != expected_fsize for b in qcls):
            return None
        quot_classes.append(qcls)

    quot_coords = solve_recursive(f, N_quot, quot_classes, m_mark - 1)
    if quot_coords is None:
        return None

    prefix_to_xlast = defaultdict(set)
    for qi, tup in enumerate(quot_coords):
        prefix_to_xlast[tup[:-1]].add(tup[-1])

    v_xnew = [None] * nv
    for blk in P_prev:
        hit_qis = [v2last[v] for v in blk]
        prefs = {quot_coords[qi][:-1] for qi in hit_qis}
        if len(prefs) != 1:
            return None
        pref = next(iter(prefs))
        seen_x = {quot_coords[qi][-1] for qi in hit_qis}
        missing = prefix_to_xlast[pref] - seen_x
        if len(missing) != 1:
            return None
        x_new = next(iter(missing))
        for v in blk:
            v_xnew[v] = x_new

    return [quot_coords[v2last[v]] + (v_xnew[v],) for v in range(nv)]


def verify_certificate(f, adj, coords, n_mark):
    """Independent O(|E|*n) checker: verify coords is a bijection to M_{0,n}(F_q)
    and preserves edges in both directions."""
    q = f.q
    nv = len(adj)
    if coords is None or len(coords) != nv or len(set(coords)) != nv:
        return False
    for p in coords:
        if len(p) != n_mark - 3 or len(set(p)) != n_mark - 3:
            return False
        if any(x < 2 or x >= q for x in p):
            return False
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
                return f.div(f.mul_t[f.sub(u, p0)][f.sub(p1, p2)],
                             f.mul_t[f.sub(u, p2)][f.sub(p1, p0)])
        return tuple(mob(u) for u in t[3:])
    std_adj = [set() for _ in range(nv)]
    for c in range(n_mark):
        buckets = defaultdict(list)
        for i, p in enumerate(coords):
            full = (0, 1, None) + p
            buckets[norm_k(full[:c] + full[c + 1:])].append(i)
        for grp in buckets.values():
            for a in grp:
                std_adj[a].update(grp)
    for i in range(nv):
        std_adj[i].discard(i)
        if std_adj[i] != adj[i]:
            return False
    return True


def recognize_Gn(adj, n_mark, q):
    """Recognize G_n(F_q) from unlabelled adjacency lists; return (ok, reason, coords)."""
    assert (n_mark >= 7 and q >= n_mark + 1) or (n_mark == 6 and q >= 10) or (n_mark == 6 and q == 8)
    f = m.GF(q)
    nv = len(adj)
    exp_nv = 1
    for i in range(2, n_mark - 1):
        exp_nv *= (q - i)
    if nv != exp_nv:
        return False, "vertex_count_mismatch", None
    fsize = q - n_mark + 2
    deg = n_mark * (fsize - 1)
    if any(len(adj[u]) != deg for u in range(nv)):
        return False, "degree_mismatch", None

    # Step 1: Extract fibres via L = {u, v} U (N(u) cap N(v)) for uncovered edges
    fibres = []
    v2f = [[] for _ in range(nv)]
    covered = [set() for _ in range(nv)]
    for u in range(nv):
        for v in adj[u]:
            if v <= u or v in covered[u]:
                continue
            L = (adj[u] & adj[v]) | {u, v}
            if len(L) != fsize:
                return False, "fibre_size_mismatch", None
            L_list = list(L)
            for idx_a, a in enumerate(L_list):
                for b in L_list[idx_a + 1:]:
                    if b not in adj[a]:
                        return False, "fibre_not_clique", None
                    covered[a].add(b); covered[b].add(a)
            fi = len(fibres)
            fibres.append(frozenset(L))
            for a in L_list:
                v2f[a].append(fi)
    if any(len(v2f[u]) != n_mark for u in range(nv)):
        return False, "vertex_fibre_count_mismatch", None

    # Step 2: Common-transversal axis grouping
    nf = len(fibres)
    tau = 1 if n_mark >= 7 else 4
    ct_adj = [[] for _ in range(nf)]
    for fi, L in enumerate(fibres):
        counts = defaultdict(int)
        meeting = set()
        for v in L:
            for mfi in v2f[v]:
                meeting.add(mfi)
        for v in L:
            for mfi in v2f[v]:
                if mfi == fi:
                    continue
                for w in fibres[mfi]:
                    if w == v:
                        continue
                    for fj in v2f[w]:
                        if fj not in meeting:
                            counts[fj] += 1
        for fj, cnt in counts.items():
            if cnt > tau:
                ct_adj[fi].append(fj)

    comp_id = [-1] * nf
    classes = []
    for fi in range(nf):
        if comp_id[fi] != -1:
            continue
        cid = len(classes)
        q_bfs = deque([fi])
        comp_id[fi] = cid
        cls = []
        while q_bfs:
            x = q_bfs.popleft()
            cls.append(fibres[x])
            for y in ct_adj[x]:
                if comp_id[y] == -1:
                    comp_id[y] = cid
                    q_bfs.append(y)
        classes.append(cls)
    if len(classes) != n_mark:
        return False, f"axis_count_{len(classes)}_expected_{n_mark}", None
    exp_per_class = nv // fsize
    if any(len(cls) != exp_per_class for cls in classes):
        return False, "axis_size_mismatch", None

    # Step 3: Recursive coordinate reconstruction + independent verification
    coords = solve_recursive(f, nv, classes, n_mark)
    if not verify_certificate(f, adj, coords, n_mark):
        return False, "certificate_verification_failed", None
    return True, "ok", coords


def verify_f8_tower_normalizers():
    """Certify the exact normalizer quotients N_{S_n}(H)/H for the F_8 tower n=5,6,7."""
    f = m.GF(8)
    pts_p1 = list(range(8)) + [None]
    def apply_mob(a, b, c, d, u):
        if u is None:
            return None if c == 0 else f.div(a, c)
        num = f.add_t[f.mul_t[a][u]][b]
        den = f.add_t[f.mul_t[c][u]][d]
        return None if den == 0 else f.div(num, den)

    pgl = set()
    for a in range(8):
        for b in range(8):
            for c in range(8):
                for d in range(8):
                    if f.sub(f.mul_t[a][d], f.mul_t[b][c]) == 0:
                        continue
                    pgl.add(tuple(apply_mob(a, b, c, d, u) for u in pts_p1))
    assert len(pgl) == 9 * 8 * 7  # 504

    results = []
    configs = [
        (5, [0, 1, None, 2, 3]),
        (6, [2, 3, 4, 5, 6, 7]),
        (7, [1, 2, 3, 4, 5, 6, 7]),
    ]
    for n_mark, subset in configs:
        sub_idx = {u: i for i, u in enumerate(subset)}
        H = set()
        for g in pgl:
            imgs = [g[pts_p1.index(u)] for u in subset]
            if all(im in sub_idx for im in imgs):
                H.add(tuple(sub_idx[im] for im in imgs))
        def comp(p, q): return tuple(p[q[i]] for i in range(n_mark))
        def inv(p):
            r = [0] * n_mark
            for i, x in enumerate(p): r[x] = i
            return tuple(r)
        norm_size = 0
        for g in permutations(range(n_mark)):
            gi = inv(g)
            if all(comp(g, comp(h, gi)) in H for h in H):
                norm_size += 1
        results.append(dict(
            n=n_mark, H_order=len(H), N_Sn_H_order=norm_size,
            quotient_order=norm_size // len(H),
            ratio_over_frob=(norm_size // len(H)) // 3,
        ))
    return results


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--out'); g.add_argument('--check')
    args = ap.parse_args()

    pos_cases = [(6, 11), (7, 8), (7, 9), (7, 11), (8, 9)]
    pos_results = []
    for n_mark, q in pos_cases:
        _, _, adj = build_Gn_adj(n_mark, q)
        s_adj, _ = scramble_graph(adj, seed=1000 * n_mark + q)
        t0 = time.perf_counter()
        ok, reason, coords = recognize_Gn(s_adj, n_mark, q)
        dt = time.perf_counter() - t0
        assert ok, (n_mark, q, reason)
        rec = dict(n=n_mark, q=q, vertices=len(adj), edges=sum(len(s) for s in adj) // 2,
                   recognized=ok, reason=reason)
        pos_results.append((rec, dt))

    # Negative controls:
    # 1. Rewire 2 edges of G_7(F_8) preserving degree sequence
    _, _, adj78 = build_Gn_adj(7, 8)
    rewired = [set(s) for s in adj78]
    found = False
    for a in range(len(rewired)):
        for b in list(rewired[a]):
            if b <= a:
                continue
            for c in range(a + 1, len(rewired)):
                if c in (a, b) or c in rewired[a]:
                    continue
                for d in list(rewired[c]):
                    if d in (a, b, c) or d in rewired[b]:
                        continue
                    rewired[a].remove(b); rewired[b].remove(a)
                    rewired[c].remove(d); rewired[d].remove(c)
                    rewired[a].add(c); rewired[c].add(a)
                    rewired[b].add(d); rewired[d].add(b)
                    found = True; break
                if found:
                    break
            if found:
                break
        if found:
            break
    ok_rew, reason_rew, _ = recognize_Gn(rewired, 7, 8)
    assert not ok_rew

    # 2. Ambiguous case G_6(F_8): common-transversal threshold tau=4 cleanly rejects
    _, _, adj68 = build_Gn_adj(6, 8)
    ok_68, reason_68, _ = recognize_Gn(adj68, 6, 8)
    assert not ok_68

    f8_tower = verify_f8_tower_normalizers()

    data = dict(
        schema='m0n-recognizer-and-f8/1',
        positive_cases=[r for r, _ in pos_results],
        negative_controls=[
            dict(case='G_7(F_8)_rewired_2edges', recognized=ok_rew, reason=reason_rew),
            dict(case='G_6(F_8)_ambiguous_boundary', recognized=ok_68, reason=reason_68),
        ],
        f8_tower_normalizers=f8_tower,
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
    for r, dt in pos_results:
        print(f"  G_{r['n']}(F_{r['q']}): |V|={r['vertices']}, |E|={r['edges']}, ok={r['recognized']}, time={dt:.3f}s")
    print("  F_8 tower normalizers:", f8_tower)


if __name__ == '__main__':
    main()
