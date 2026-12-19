"""Benchmark / reproduction tables for schur-lab (15 tables).

Run: PYTHONPATH=. python3 benchmarks/bench_schur.py
Exact enumeration is the expensive part (k = 7); total runtime ~1-2 min.
"""

import random
import time
from collections import Counter, deque
from itertools import islice, product

from schur_lab.core import (
    B, G, R, appendix_coloring, class_mask, count_colorings,
    count_type4_by_subsets, count_with_symmetry, enumerate_green_solutions,
    enumerate_type4, enumerate_type5, extension_sums, extremal_count,
    extremal_family, extremal_length, free_positions_ordinary,
    green_solution_stats, has_few_singleton_green_solution, is_admissible,
    is_sum_free_mask, is_valid, lemma71_coloring, mask_values,
    mod11_coloring, mod5_coloring, mod5_conditions, optimal_triple,
    ordinary_coloring, partitions_at_most, passes_test, reflection_count,
    restricted_partitions, support_clause_counts, threshold, type4_conditions,
    type4_domains, type_counts,
)


def timed(fn):
    t0 = time.time()
    out = fn()
    return out, time.time() - t0


def table(title):
    print(f"\n== {title} ==")


def main():
    rng = random.Random(20261220)

    table("1. Threshold and extremal count formulas (Theorems 1.1-1.2)")
    print(" k    S   N_k        E(k)   ordinary     type5     type4  refl")
    for k in list(range(2, 13)) + [16, 21, 26]:
        tc = type_counts(k)
        print(f"{k:2d} {threshold(k):4d} {extremal_length(k):4d} "
              f"{extremal_count(k):12d} {tc['ordinary']:9d} "
              f"{tc['type5']:9d} {tc['type4']:9d} {reflection_count(k):5d}")
    print("known S(3;2,2,k) k=3..6: 23 32 41 49; k=11 gives 94, not 95")

    # ---- exact enumeration, computed once, reused by tables 2, 3, 12-15
    enum = {}
    for k in range(2, 8):
        for mode in ("full", "restricted"):
            (cnt, nodes), dt = timed(
                lambda k=k, mode=mode: count_with_symmetry(
                    k, extremal_length(k), mode))
            enum[(k, mode)] = (cnt, nodes, dt)
    at_s = {}
    for k in range(2, 7):
        for mode in ("full", "restricted"):
            (cnt, nodes), dt = timed(
                lambda k=k, mode=mode: count_with_symmetry(
                    k, threshold(k), mode))
            at_s[(k, mode)] = (cnt, nodes, dt)
    below = {}
    for k in range(2, 8):
        (cnt, nodes), dt = timed(
            lambda k=k: count_with_symmetry(k, threshold(k) - 2, "full"))
        below[k] = (cnt, nodes, dt)
    single = {}
    for k in range(3, 8):
        lam = tuple(sorted((k - 2, 1, 1), reverse=True))
        (cnt, nodes), dt = timed(
            lambda k=k, lam=lam: count_with_symmetry(
                k, extremal_length(k), (lam,)))
        single[k] = (cnt, nodes, dt)

    table("2. Exact enumeration at N = S-1, full green equation")
    print(" k   N  count   E(k)  match   nodes   sec")
    for k in range(2, 8):
        cnt, nodes, dt = enum[(k, "full")]
        print(f"{k:2d} {extremal_length(k):3d} {cnt:6d} "
              f"{extremal_count(k):6d}  {cnt == extremal_count(k)} "
              f"{nodes:7d} {dt:5.2f}")

    table("3. Restricted tests j in {1,3} (Theorem 1.3) and N = S")
    print(" k  restr@S-1   E(k)  match   full@S restr@S")
    for k in range(2, 8):
        cnt = enum[(k, "restricted")][0]
        fs = at_s[(k, "full")][0] if k <= 6 else "-"
        rs = at_s[(k, "restricted")][0] if k <= 6 else "-"
        print(f"{k:2d} {cnt:10d} {extremal_count(k):6d}  "
              f"{cnt == extremal_count(k)}  {fs:>6} {rs:>7}")

    table("4. Modulo-5 construction: grid optimum and iff conditions")
    for k in range(3, 13):
        best = None
        argbest = []
        for alpha in range(1, 5 * k):
            if alpha % 5 == 0:
                continue
            for beta in range(alpha + 1, 5 * k):
                if beta % 5 != (3 * alpha) % 5:
                    continue
                for gamma in range(beta + 1, 5 * k):
                    if gamma % 5 != (4 * alpha) % 5:
                        continue
                    if all(mod5_conditions(k, alpha, beta, gamma).values()):
                        if best is None or gamma > best:
                            best, argbest = gamma, [(alpha, beta, gamma)]
                        elif gamma == best:
                            argbest.append((alpha, beta, gamma))
        print(f"k={k:2d} max gamma={best} optimal triples={argbest} "
              f"formula={optimal_triple(k)} length={5 * k + best - 1} "
              f"N_k={extremal_length(k)}")
    checked = agree = 0
    for k in range(3, 10):
        for _ in range(300):
            alpha = rng.choice([a for a in range(1, 5 * k - 3) if a % 5])
            beta = rng.randrange(alpha + 1, 5 * k - 1)
            gamma = rng.randrange(beta + 1, 5 * k)
            if beta % 5 != (3 * alpha) % 5 or gamma % 5 != (4 * alpha) % 5:
                continue
            checked += 1
            agree += is_valid(mod5_coloring(k, alpha, beta, gamma), k) == \
                all(mod5_conditions(k, alpha, beta, gamma).values())
    print(f"Proposition 2.1 iff on random triples: {agree}/{checked} agree")

    table("5. Ordinary family rigidity: single-position flips")
    for k in (5, 7, 8):
        base = ordinary_coloring(k)
        free = set(free_positions_ordinary(k))
        free_ok = free_tot = rigid_ok = rigid_tot = 0
        for pos in range(1, len(base) + 1):
            for c in (R, B, G):
                if c == base[pos - 1]:
                    continue
                flipped = base[:pos - 1] + (c,) + base[pos:]
                if pos in free:
                    free_tot += 1
                    free_ok += is_valid(flipped, k)
                else:
                    rigid_tot += 1
                    rigid_ok += not is_valid(flipped, k)
        print(f"k={k} free flips staying valid {free_ok}/{free_tot}, "
              f"non-free flips breaking validity {rigid_ok}/{rigid_tot}, "
              f"|F|={len(free)}")
    for k in (8, 9, 10):
        fam = list(extremal_family(k)) if k == 8 else None
        if fam is not None:
            print(f"k=8 family generated {len(fam)} colourings, "
                  f"all valid: {all(is_valid(c, k) for c in fam)}")

    table("6. Exceptional families: type 5 domains, type 4 conditions")
    domains = type4_domains(6)
    multi = [v for v in sorted(domains) if len(domains[v]) > 1]
    base = {v: domains[v][0] for v in domains}
    checked = agree = valid = 0
    for choice in product(*(domains[v] for v in multi)):
        col = dict(base)
        col.update(zip(multi, choice))
        col = tuple(col[v] for v in sorted(col))
        cond = all(type4_conditions(6, col).values())
        checked += 1
        agree += is_valid(col, 6) == cond
        valid += cond
    print(f"k=6 type-4 domain colourings {checked}, valid {valid} "
          f"(per orientation), conditions (7)(8)(9) iff valid: "
          f"{agree}/{checked}")
    for k in (6, 16):
        print(f"k={k} type-4 subset count/orientation "
              f"{count_type4_by_subsets(k)} formula "
              f"{type_counts(k)['type4'] // 2}")
    sample5 = list(islice(enumerate_type5(11), 2000))
    sample4 = list(islice(enumerate_type4(16), 2000))
    print(f"k=11 type-5 sample valid {sum(is_valid(c, 11) for c in sample5)}"
          f"/{len(sample5)}; k=16 type-4 sample valid "
          f"{sum(is_valid(c, 16) for c in sample4)}/{len(sample4)}")

    table("7. Extension to N_k+1: Table 13 sums and brute force")
    for k, family in ((7, "ordinary"), (6, "type5"), (6, "type4"),
                      (11, "type5")):
        want_green = 4 if family == "type4" else 5
        base = next(c for c in extremal_family(k)
                    if min(v for v in range(1, len(c) + 1)
                           if c[v - 1] == G) == want_green)
        desc = []
        for colour, summands in sorted(extension_sums(k, family).items()):
            ok = sum(summands) == extremal_length(k) + 1 and all(
                base[s - 1] == colour for s in summands)
            desc.append(f"{'RBG'[colour]}:{'+'.join(map(str, summands))}"
                        f"={'ok' if ok else 'FAIL'}")
        print(f"k={k} {family}: " + "  ".join(desc))
    for k in range(2, 8):
        fam = list(extremal_family(k))
        extends = sum(is_valid(c + (x,), k) for c in fam for x in (R, B, G))
        print(f"k={k}: {len(fam)} extremals x 3 colours at N+1, "
              f"valid extensions {extends}")

    table("8. Reflection-invariant extremals and least green element")
    for k in range(2, 8):
        fam = list(extremal_family(k))
        n = extremal_length(k)
        refl = sum(all(c[i] == c[n - 1 - i] for i in range(n)) for c in fam)
        least = Counter(min(v for v in range(1, n + 1) if c[v - 1] == G)
                        for c in fam)
        sizes = Counter(tuple(sorted(Counter(c).values())) for c in fam)
        print(f"k={k} reflection-invariant {refl} formula "
              f"{reflection_count(k)}; least green {dict(sorted(least.items()))}"
              f"; class-size multisets {len(sizes)} kinds, "
              f"commonest {sizes.most_common(1)[0]}")

    table("9. Hamming graph of extremals, k=6 (Corollary 6.2)")
    fam = list(extremal_family(6))
    index = {c: i for i, c in enumerate(fam)}
    parent = list(range(len(fam)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    edges = 0
    for i, c in enumerate(fam):
        for pos in range(len(c)):
            for x in (R, B, G):
                if x == c[pos]:
                    continue
                j = index.get(c[:pos] + (x,) + c[pos + 1:])
                if j is not None and j > i:
                    edges += 1
                    parent[find(i)] = find(j)
    comps = Counter(find(i) for i in range(len(fam)))
    print(f"vertices {len(fam)} edges {edges} component sizes "
          f"{sorted(comps.values(), reverse=True)}")
    # BFS distances vs Hamming distance inside components (sampled pairs)
    adj = [[] for _ in fam]
    for i, c in enumerate(fam):
        for pos in range(len(c)):
            for x in (R, B, G):
                if x != c[pos]:
                    j = index.get(c[:pos] + (x,) + c[pos + 1:])
                    if j is not None:
                        adj[i].append(j)
    checked = agree = 0
    for _ in range(60):
        src = rng.randrange(len(fam))
        dist = {src: 0}
        queue = deque([src])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        for dst, d in dist.items():
            ham = sum(a != b for a, b in zip(fam[src], fam[dst]))
            checked += 1
            agree += d == ham
    print(f"BFS distance = Hamming distance on {agree}/{checked} pairs")
    degrees = Counter(len(a) for a in adj)
    print(f"degree distribution {dict(sorted(degrees.items()))}")

    table("10. Lemma 7.1 witnesses (Tables 16-17) and Appendix A")
    print(" k   S  green sols  least  exceptions  R/B sum-free")
    for k in range(2, 10):
        w = lemma71_coloring(k)
        stats = green_solution_stats(w, k)
        print(f"{k:2d} {threshold(k):3d} {stats['count']:10d} "
              f"{stats['least_total']:6d} {stats['exceptions']:11d}  "
              f"{is_sum_free_mask(class_mask(w, R)) and is_sum_free_mask(class_mask(w, B))}")
    ok = all(
        is_sum_free_mask(class_mask(lemma71_coloring(k), R)) and
        is_sum_free_mask(class_mask(lemma71_coloring(k), B)) and
        not has_few_singleton_green_solution(lemma71_coloring(k), k)
        for k in range(10, 41))
    print(f"Table 14 construction k=10..40: R/B sum-free and every green "
          f"solution has 2 singleton values: {ok}")
    for k in (10, 20, 40):
        ell = (k - 1) // 3
        w = appendix_coloring(k)
        print(f"appendix k={k}: length {len(w)} = 28*{ell}-5, "
              f"S={threshold(k)}, ratio {len(w) / threshold(k):.3f}, "
              f"few-singleton solution: "
              f"{has_few_singleton_green_solution(w, k)}")

    table("11. Lemma 7.2 modulo-11 witness: one test is not enough")
    for k in (6, 7, 8, 9, 17, 18, 19, 20, 28, 29, 30, 31):
        w = mod11_coloring(threshold(k))
        lam = tuple(sorted((k - 2, 1, 1), reverse=True))
        long_w = mod11_coloring(11 * k - 15)
        print(f"k={k:2d} (mod11={k % 11}) R/B sum-free "
              f"{is_sum_free_mask(class_mask(w, R)) and is_sum_free_mask(class_mask(w, B))}, "
              f"passes (k-2,1,1) {passes_test(w, lam)}, "
              f"full green solution in [S-1] "
              f"{bool(enumerate_green_solutions(w[:extremal_length(k)], k))}, "
              f"still passes at length 11k-15={11 * k - 15}: "
              f"{passes_test(long_w, lam)}")

    table("12. Partitions into <=3 parts: which single tests preserve?")
    for k in range(3, 10):
        w = lemma71_coloring(k)[:extremal_length(k)]
        parts = partitions_at_most(k, 3)
        no_two_ones = [p for p in parts if sum(x == 1 for x in p) < 2]
        witness_kills = all(passes_test(w, p) for p in no_two_ones)
        print(f"k={k} partitions<=3 parts {len(parts)}, without two 1s "
              f"{len(no_two_ones)} all passed by Lemma 7.1 witness "
              f"(which has a green solution): {witness_kills}")
    print("single test (k-2,1,1) passing count at S-1 vs E(k):")
    for k in range(3, 8):
        cnt, nodes, dt = single[k]
        print(f" k={k} passing {cnt} E(k) {extremal_count(k)} "
              f"ratio {cnt / extremal_count(k):.3f} nodes {nodes} {dt:.2f}s")
    print("pair of restricted tests passing = E(k) for k<=7 (table 3)")

    table("13. One below extremal: valid colourings of [S-2]")
    for k in range(2, 8):
        cnt, nodes, dt = below[k]
        fam = list(extremal_family(k))
        restrictions = {c[:-1] for c in fam}
        print(f"k={k} valid@[S-2] {cnt} E(k) {extremal_count(k)} "
              f"ratio {cnt / extremal_count(k):.3f}; distinct restrictions "
              f"of extremals {len(restrictions)} "
              f"({len(restrictions) / cnt:.1%} of valid@[S-2] extend)")

    table("14. Clause counts of the admissible encoding (Table 4)")
    paper = {2: (646, 287), 3: (1677, 414), 4: (2543, 450),
             6: (6143, 676), 7: (9297, 665), 8: (11438, 802),
             9: (13903, 798)}
    print(" u   N  Schur supports  green supports  initial  paper  derived(paper)")
    for u, (initial, derived) in paper.items():
        k = u + 1
        counts = support_clause_counts(k, extremal_length(k))
        print(f"{u:2d} {extremal_length(k):3d} {counts['schur']:14d} "
              f"{counts['green']:15d} {counts['initial']:8d} {initial:6d} "
              f"{derived:8d}")

    table("15. Solver scaling: MRV+propagation vs sequential DFS")
    print(" k  full nodes  restr nodes  full sec  restr sec  fix1=G nodes")
    for k in range(2, 8):
        _, nodes_g = count_colorings(k, extremal_length(k), "full",
                                     fix_first=G) if k >= 3 else (0, 0)
        print(f"{k:2d} {enum[(k, 'full')][1]:11d} "
              f"{enum[(k, 'restricted')][1]:12d} "
              f"{enum[(k, 'full')][2]:9.2f} {enum[(k, 'restricted')][2]:10.2f} "
              f"{nodes_g:12d}")
    # sequential DFS (assign 1..N in order, no propagation) for contrast
    def sequential(k, n):
        nodes = leaves = 0
        full_mask = (1 << (n + 1)) - 1

        def dfs(pos, rmask, bmask, dp):
            nonlocal nodes, leaves
            nodes += 1
            if pos > n:
                leaves += 1
                return
            for mask, colour in ((rmask, R), (bmask, B)):
                bad = any((mask >> x) & 1 and (mask >> (pos - x)) & 1
                          for x in range(1, pos))
                if not bad:
                    if colour == R:
                        dfs(pos + 1, rmask | (1 << pos), bmask, dp)
                    else:
                        dfs(pos + 1, rmask, bmask | (1 << pos), dp)
            if not (dp[k] >> pos) & 1:
                ndp = dp[:]
                for cc in range(1, k + 1):
                    ndp[cc] = (dp[cc] | (ndp[cc - 1] << pos)) & full_mask
                dfs(pos + 1, rmask, bmask, ndp)

        dp0 = [0] * (k + 1)
        dp0[0] = 1
        dfs(1, 0, 0, dp0)
        return leaves, nodes

    for k in range(2, 6):
        (leaves, nodes), dt = timed(
            lambda k=k: sequential(k, extremal_length(k)))
        print(f"sequential k={k}: leaves {leaves} nodes {nodes} {dt:.2f}s "
              f"vs MRV nodes {enum[(k, 'full')][1]}")
    print("admissible check on extremal families k<=7:",
          all(is_admissible(c, k) for k in range(2, 8)
              for c in extremal_family(k)))


if __name__ == "__main__":
    main()
