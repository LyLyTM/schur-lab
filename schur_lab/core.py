"""Exact toy simulation of the three-colour off-diagonal Schur numbers
S(3; 2, 2, k) of Ahmed, Boza & Revuelta (arXiv:2612.27463).

A colouring of [N] = {1, ..., N} with colours R, B, G is *valid* when R and
B are sum-free (no x + y = z inside the class, repetitions allowed) and G
is k-sum-free (no x_1 + ... + x_k = t inside G, repetitions allowed).
S(3; 2, 2, k) is the least N forcing a monochromatic solution; colourings
of [S - 1] that are valid are *extremal*.

Everything here is exact integer / bit-mask arithmetic, standard library
only.  Colourings are tuples of ints (0=R, 1=B, 2=G), index 0 = integer 1.
Masks use bit n for the integer n.
"""

from itertools import combinations_with_replacement, permutations, product

R, B, G = 0, 1, 2
NAMES = "RBG"


# ---------------------------------------------------------------- formulas

def threshold(k):
    """S(3; 2, 2, k) for k >= 2 (Theorem 1.1)."""
    if k < 2:
        raise ValueError("k >= 2")
    return 9 * k - 5 if k % 5 == 1 else 9 * k - 4


def extremal_length(k):
    """N_k = S(3; 2, 2, k) - 1, the length of extremal colourings."""
    return threshold(k) - 1


def extremal_count(k):
    """E(k), the number of labelled extremal colourings (Theorem 1.2)."""
    if k < 2:
        raise ValueError("k >= 2")
    if k == 2:
        return 18
    u = k - 1
    if u % 5:
        return 2 * 3 ** u
    d = (u + 3) // 8
    total = 8 * 3 ** (u - 1)
    if u % 10 == 5:  # k = 5m + 1 with m odd: the modulo-4 family
        total += (u + 3 - 2 * d) * 2 ** u + 2 ** d * (2 ** (d + 1) - 1)
    return total


def type_counts(k):
    """Labelled extremal counts by family: ordinary / type 5 / type 4."""
    if k == 2:
        return {"ordinary": 18, "type5": 0, "type4": 0}
    u = k - 1
    if u % 5:
        return {"ordinary": 2 * 3 ** u, "type5": 0, "type4": 0}
    d = (u + 3) // 8
    t4 = 0
    if u % 10 == 5:
        t4 = (u + 3 - 2 * d) * 2 ** u + 2 ** d * (2 ** (d + 1) - 1)
    return {"ordinary": 0, "type5": 8 * 3 ** (u - 1), "type4": t4}


def reflection_count(k):
    """Extremal colourings invariant under n -> N_k + 1 - n.

    Exceptional case is Corollary 6.1; ordinary case follows from the
    free progression F being reversed by the reflection.
    """
    if k == 2:
        return 18
    u = k - 1
    if u % 5:
        return 2 * 3 ** ((u + 1) // 2)
    total = 2 * 3 ** ((u) // 2)  # ceil((u-1)/2) = u//2 for u multiple of 5
    if u % 10 == 5:
        total += 2 ** ((u + 1) // 2)
    return total


# ---------------------------------------------------------------- basics

def parse_word(word):
    return tuple(NAMES.index(ch) for ch in word.strip())


def word_of(col):
    return "".join(NAMES[c] for c in col)


def class_mask(col, colour):
    mask = 0
    for i, c in enumerate(col):
        if c == colour:
            mask |= 1 << (i + 1)
    return mask


def mask_values(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def swap_rb(col):
    return tuple(1 - c if c in (R, B) else c for c in col)


def is_sum_free_mask(mask):
    """No x + y = z with x, y, z in the mask (repetitions allowed)."""
    for x in mask_values(mask):
        if (mask << x) & mask:
            return False
    return True


def schur_triples(mask):
    """All (x, y, z), x <= y, x + y = z, inside the mask."""
    vals = mask_values(mask)
    valset = set(vals)
    return [(x, y, x + y) for i, x in enumerate(vals) for y in vals[i:]
            if x + y in valset]


def green_dp(gmask, k, n):
    """dp[c] = bitmask of sums <= n of c green elements, repetitions
    allowed (each green element may be reused any number of times)."""
    full = (1 << (n + 1)) - 1
    dp = [0] * (k + 1)
    dp[0] = 1
    for v in mask_values(gmask):
        for c in range(1, k + 1):  # ascending: v may be reused
            dp[c] = (dp[c] | (dp[c - 1] << v)) & full
    return dp


def is_valid(col, k):
    n = len(col)
    if not is_sum_free_mask(class_mask(col, R)):
        return False
    if not is_sum_free_mask(class_mask(col, B)):
        return False
    gmask = class_mask(col, G)
    return not (green_dp(gmask, k, n)[k] & gmask)


def violations(col, k):
    """Explicit monochromatic solutions, for diagnostics."""
    n = len(col)
    gmask = class_mask(col, G)
    return {
        "red": schur_triples(class_mask(col, R)),
        "blue": schur_triples(class_mask(col, B)),
        "green_targets": mask_values(green_dp(gmask, k, n)[k] & gmask),
    }


def enumerate_green_solutions(col, k):
    """All sorted k-tuples of green summands whose total is green.

    Returns a list of (summands_tuple, total).  Pruned recursion: entries
    non-decreasing, partial sum plus the cheapest completion <= N.
    """
    n = len(col)
    greens = mask_values(class_mask(col, G))
    gset = set(greens)
    out = []

    def rec(start, left, s, acc):
        if left == 0:
            if s in gset:
                out.append((tuple(acc), s))
            return
        for i in range(start, len(greens)):
            v = greens[i]
            if s + left * v > n:
                break
            acc.append(v)
            rec(i, left - 1, s + v, acc)
            acc.pop()

    rec(0, k, 0, [])
    return out


def singleton_values(summands):
    """Distinct values occurring exactly once in the multiset."""
    return sorted({v for v in summands if summands.count(v) == 1})


def green_solution_stats(col, k):
    sols = enumerate_green_solutions(col, k)
    return {
        "count": len(sols),
        "least_total": min((t for _, t in sols), default=None),
        "exceptions": sum(1 for s, _ in sols if len(singleton_values(s)) < 2),
    }


def has_few_singleton_green_solution(col, k):
    """True iff some green solution has < 2 distinct singleton values.

    Pair/triple grouping DP of Lemma 7.1: F[h] = sums of h green terms
    grouped entirely into equal pairs and triples.  A multiset has at
    most one singleton value iff it is such a grouping plus at most one
    leftover term.
    """
    n = len(col)
    gmask = class_mask(col, G)
    greens = mask_values(gmask)
    full = (1 << (n + 1)) - 1
    F = [0] * (k + 1)
    F[0] = 1
    for h in range(1, k + 1):
        acc = 0
        if h >= 2:
            for v in greens:
                acc |= F[h - 2] << (2 * v)
        if h >= 3:
            for v in greens:
                acc |= F[h - 3] << (3 * v)
        F[h] = acc & full
    cand = F[k]
    for v in greens:
        cand |= F[k - 1] << v
    return bool(cand & gmask)


# ---------------------------------------------------------------- tests
# A partition lambda of k specifies the green test
# lambda_1 x_1 + ... + lambda_s x_s = t (variables need not be distinct).

def partitions_at_most(k, max_parts=3):
    """Partitions of k into at most max_parts parts, descending tuples."""
    out = []

    def rec(rem, cap, parts):
        if rem == 0:
            if parts:
                out.append(tuple(parts))
            return
        if len(parts) == max_parts:
            return
        for p in range(min(cap, rem), 0, -1):
            parts.append(p)
            rec(rem - p, p, parts)
            parts.pop()

    rec(k, k, [])
    return out


def restricted_partitions(k):
    """The two tests of Theorem 1.3: x + jy + (k-1-j)z = t, j in {1, 3}."""
    parts = []
    for j in (1, 3):
        if j <= k - 1:
            lam = tuple(sorted((1, j, k - 1 - j), reverse=True))
            lam = tuple(p for p in lam if p > 0)
            if lam not in parts:
                parts.append(lam)
    return parts


def _sumset_mask(masks, n):
    """Bitmask of sums picking one value from each mask, capped at n."""
    full = (1 << (n + 1)) - 1
    acc = 1
    for mask in masks:
        nxt = 0
        for v in mask_values(mask):
            nxt |= acc << v
        acc = nxt & full
        if not acc:
            break
    return acc


def _scaled_mask(gmask, coeff):
    out = 0
    for v in mask_values(gmask):
        out |= 1 << (coeff * v)
    return out


def test_target_mask(gmask, lam, n):
    """All totals lambda_1 x_1 + ... with x_i green, capped at n."""
    return _sumset_mask([_scaled_mask(gmask, p) for p in lam], n)


def passes_test(col, lam):
    gmask = class_mask(col, G)
    return not (test_target_mask(gmask, lam, len(col)) & gmask)


def test_solutions(col, lam):
    """All (values_tuple, total) realising the test inside green."""
    greens = mask_values(class_mask(col, G))
    gset = set(greens)
    out = []
    for vals in product(greens, repeat=len(lam)):
        t = sum(p * v for p, v in zip(lam, vals))
        if t in gset:
            out.append((vals, t))
    return out


def is_admissible(col, k):
    """R, B sum-free and both restricted green tests (1) pass."""
    if not is_sum_free_mask(class_mask(col, R)):
        return False
    if not is_sum_free_mask(class_mask(col, B)):
        return False
    return all(passes_test(col, lam) for lam in restricted_partitions(k))


# ---------------------------------------------------------------- solver
# Exact backtracking with unit propagation.  For every unassigned
# position we compute which colours are still possible given the assigned
# ones (as target and as summand, all multiplicities for the full green
# equation; single-variable roles for partition tests, which only ever
# over-approximates the allowed set -- leaves are validated exactly, and
# forcing a colour whose allowed superset is a singleton is sound).
# Branch on the position with fewest allowed colours (MRV).

def _forbidden_sum_free(mask, n, full):
    sums = diffs = half = 0
    for x in mask_values(mask):
        sums |= mask << x
        diffs |= mask >> x
        if x % 2 == 0:
            half |= 1 << (x // 2)
    return (sums | diffs | half) & full


def _forbidden_green_full(gmask, dp, k, n, full):
    forb = dp[k]
    for r in range(1, k + 1):
        diffs = 0
        for s in mask_values(dp[k - r]):
            diffs |= gmask >> s
        for v in mask_values(diffs):
            if v and v % r == 0 and v // r <= n:
                forb |= 1 << (v // r)
    return forb & full


def _forbidden_green_tests(gmask, lams, n, full):
    forb = 0
    for lam in lams:
        scaled = [_scaled_mask(gmask, p) for p in lam]
        forb |= _sumset_mask(scaled, n)
        seen_roles = set()
        for i, p in enumerate(lam):
            rest = tuple(sorted(lam[:i] + lam[i + 1:]))
            if (p, rest) in seen_roles:
                continue
            seen_roles.add((p, rest))
            rest_sum = _sumset_mask(
                [scaled[j] for j in range(len(lam)) if j != i], n)
            diffs = 0
            for s in mask_values(rest_sum):
                diffs |= gmask >> s
            for v in mask_values(diffs):
                if v and v % p == 0 and v // p <= n:
                    forb |= 1 << (v // p)
    return forb & full


def count_colorings(k, n, mode="full", fix_first=None, collect=False):
    """Count colourings of [n] with R, B sum-free and green condition
    given by mode: "full" (k-sum-free), "restricted" (tests (1)), or a
    tuple of partitions (those tests only).

    fix_first pins the colour of 1 (used for the R/B symmetry split).
    Returns (count, nodes), or (list_of_colourings, nodes) if collect.
    """
    if mode == "full":
        lams = None
    elif mode == "restricted":
        lams = restricted_partitions(k)
    else:
        lams = [tuple(lam) for lam in mode]
    full = (1 << (n + 1)) - 2
    cap = (1 << (n + 1)) - 1
    nodes = 0
    leaves = []

    def assign(state, m, c):
        rmask, bmask, gmask, dp = state
        if c == R:
            rmask |= 1 << m
        elif c == B:
            bmask |= 1 << m
        else:
            gmask |= 1 << m
            ndp = dp[:]
            for cc in range(1, k + 1):
                ndp[cc] = (dp[cc] | (ndp[cc - 1] << m)) & cap
            dp = ndp
        return (rmask, bmask, gmask, dp)

    def leaf_ok(rmask, bmask, gmask, dp):
        if not (is_sum_free_mask(rmask) and is_sum_free_mask(bmask)):
            return False
        if lams is None:
            return not (dp[k] & gmask)
        return all(not (test_target_mask(gmask, lam, n) & gmask)
                   for lam in lams)

    def dfs(state):
        nonlocal nodes
        nodes += 1
        while True:
            rmask, bmask, gmask, dp = state
            assigned = rmask | bmask | gmask
            if assigned == full:
                if leaf_ok(rmask, bmask, gmask, dp):
                    col = tuple(
                        R if (rmask >> m) & 1 else B if (bmask >> m) & 1
                        else G for m in range(1, n + 1))
                    leaves.append(col)
                return
            forb = (_forbidden_sum_free(rmask, n, full),
                    _forbidden_sum_free(bmask, n, full),
                    _forbidden_green_full(gmask, dp, k, n, full)
                    if lams is None else
                    _forbidden_green_tests(gmask, lams, n, full))
            forced = None
            branch = None
            best = 9
            for m in mask_values(full & ~assigned):
                allowed = [c for c in (R, B, G) if not (forb[c] >> m) & 1]
                if not allowed:
                    return
                if len(allowed) == 1:
                    forced = (m, allowed[0])
                    break
                if len(allowed) < best:
                    best = len(allowed)
                    branch = (m, allowed)
            if forced is not None:
                state = assign(state, *forced)
                continue
            m, allowed = branch
            for c in allowed:
                dfs(assign(state, m, c))
            return

    dp0 = [0] * (k + 1)
    dp0[0] = 1
    state = (0, 0, 0, dp0)
    if fix_first is not None:
        state = assign(state, 1, fix_first)
    dfs(state)
    return (leaves if collect else len(leaves)), nodes


def count_with_symmetry(k, n, mode="full"):
    """Total count using the R/B symmetry: colour of 1 is R, B or G, and
    the R and B cases are mirror images (k >= 3; direct count for k=2
    where all three colours are symmetric in a different way)."""
    if k == 2:
        return count_colorings(k, n, mode)
    cnt_r, nodes_r = count_colorings(k, n, mode, fix_first=R)
    cnt_g, nodes_g = count_colorings(k, n, mode, fix_first=G)
    return 2 * cnt_r + cnt_g, nodes_r + nodes_g


# ---------------------------------------------------------------- mod 5
# Section 2 construction: rows I_j = {n : n = j*alpha (mod 5)}.

def mod5_conditions(k, alpha, beta, gamma):
    """Inequalities (2) and (3) of Proposition 2.1, as a dict."""
    H = 5 * k - 5
    cond = {
        "alpha+gamma<=H": alpha + gamma <= H,
        "2gamma-beta<=H": 2 * gamma - beta <= H,
        "2beta-alpha<=H": 2 * beta - alpha <= H,
        "gamma<=alpha+beta": gamma <= alpha + beta,
    }
    if k >= 3:
        cond["beta<=3alpha"] = beta <= 3 * alpha
    return cond


def mod5_coloring(k, alpha, beta, gamma):
    """Table 1 colouring of [5k + gamma - 1]."""
    K = 5 * k
    n = K + gamma - 1
    inv = pow(alpha % 5, -1, 5)
    col = []
    for v in range(1, n + 1):
        j = (v * inv) % 5
        if j == 0:
            c = B if v >= K else G
        elif j == 1:
            c = B if v <= alpha else G if v < K + alpha else R
        elif j == 2:
            c = R
        elif j == 3:
            c = R if v <= beta else G if v < K + beta else B
        else:
            c = B if v <= gamma else G
        col.append(c)
    return tuple(col)


def optimal_triple(k):
    """Maximising (alpha, beta, gamma) of Proposition 2.2."""
    eps = 1 if (k - 1) % 5 == 0 else 0
    return (k - 1 + eps, 3 * k - 3 - 2 * eps, 4 * k - 4 - eps)


# ---------------------------------------------------------------- families

def _row_colour(v, u, mod, table):
    """table[j] = (cutoffs, colours); cutoff belongs to the left block."""
    j = (v * pow(u % mod, -1, mod)) % mod
    cutoffs, colours = table[j]
    for cut, c in zip(cutoffs, colours):
        if v <= cut:
            return c
    return colours[-1]


def free_positions_ordinary(k):
    u = k - 1
    return [2 * u + 5 * i for i in range(1, u + 1)]


def ordinary_coloring(k, choices=(), swap=False):
    """Theorem 4.1 pattern (5 not dividing u); choices colours the free
    progression F = {2u+5i} in order (default all red)."""
    u = k - 1
    n = extremal_length(k)
    table = {
        0: ([5 * u], [G, B]),
        1: ([u, 6 * u], [B, G, R]),
        2: ([2 * u, 7 * u], [R, None, R]),
        3: ([3 * u, 8 * u], [R, G, B]),
        4: ([4 * u], [B, G]),
    }
    free = {pos: (choices[i] if i < len(choices) else R)
            for i, pos in enumerate(free_positions_ordinary(k))}
    col = []
    for v in range(1, n + 1):
        c = free[v] if v in free else _row_colour(v, u, 5, table)
        col.append(c)
    col = tuple(col)
    return swap_rb(col) if swap else col


def type5_domains(k):
    """Table 7: allowed colours per position (orientation colour(1)=B)."""
    u = k - 1
    n = extremal_length(k)
    table = {
        0: ([5 * u], [(G,), (B,)]),
        1: ([u + 1, 6 * u, 6 * u + 1], [(B,), (G,), (R, G), (R,)]),
        2: ([2 * u + 2, 7 * u + 1, 7 * u + 2],
            [(R,), (R, B, G), (R, G), (R,)]),
        3: ([3 * u - 2, 8 * u + 2], [(R,), (G,), (B,)]),
        4: ([4 * u - 1], [(B,), (G,)]),
    }
    return {v: _row_colour(v, 1, 5, table) for v in range(1, n + 1)}


def type4_domains(k):
    """Table 8: allowed colours per position (u odd multiple of 5)."""
    u = k - 1
    n = extremal_length(k)
    table = {
        0: ([4 * u, 8 * u + 4], [(G,), (R, B), (B,)]),
        1: ([u, 5 * u], [(B,), (R, B), (G,)]),
        2: ([2 * u, 6 * u], [(R,), (G,), (B,)]),
        3: ([3 * u, 7 * u - 1, 7 * u], [(B,), (G,), (R, G), (R,)]),
    }
    return {v: _row_colour(v, u, 4, table) for v in range(1, n + 1)}


def _enumerate_domains(domains, swap=False):
    multi = [v for v in sorted(domains) if len(domains[v]) > 1]
    base = {v: domains[v][0] for v in domains}
    for choice in product(*(domains[v] for v in multi)):
        col = dict(base)
        col.update(zip(multi, choice))
        out = tuple(col[v] for v in sorted(col))
        yield swap_rb(out) if swap else out


def enumerate_type5(k, swap=False):
    return _enumerate_domains(type5_domains(k), swap)


def type4_sets(k, col):
    """The index sets I, J of Proposition 5.3 (orientation colour(1)=B)."""
    u = k - 1
    I = {i for i in range(u + 1) if col[u + 4 * i - 1] == B}
    J = {j for j in range(1, u + 2) if col[4 * u + 4 * j - 1] == B}
    return I, J


def type4_conditions(k, col):
    """Conditions (7), (8), (9) of Proposition 5.3 as a dict of bools."""
    u = k - 1
    d = (u + 3) // 8
    H = (7 * u + 3) // 4
    I, J = type4_sets(k, col)
    M = max(I) if I else -1
    return {
        "7": all(not (u + 1 <= i1 + i2 <= H) for i1 in I for i2 in I),
        "8": all(j > max(d, M) for j in J),
        "9": col[7 * u - 1] != R or (M == u and u + 1 in J),
    }


def enumerate_type4(k, swap=False):
    """All type-4 extremal colourings via Proposition 5.3 (k = 6 scale:
    subsets I of [0..u], J forced above max(d, M), colour at 7u)."""
    u = k - 1
    if u % 10 != 5:
        return
    d = (u + 3) // 8
    H = (7 * u + 3) // 4
    domains = type4_domains(k)
    base = {v: domains[v][0] for v in domains}
    for bits in range(1 << u):  # I always contains 0
        I = {0} | {i + 1 for i in range(u) if (bits >> i) & 1}
        if any(u + 1 <= i1 + i2 <= H for i1 in I for i2 in I):
            continue
        M = max(I)
        allowed_j = [j for j in range(1, u + 2) if j > max(d, M)]
        for jbits in range(1 << len(allowed_j)):
            J = {allowed_j[i] for i in range(len(allowed_j))
                 if (jbits >> i) & 1}
            for e in (G, R):
                if e == R and not (M == u and u + 1 in J):
                    continue
                col = dict(base)
                for i in range(u + 1):
                    col[u + 4 * i] = B if i in I else R
                for j in range(1, u + 2):
                    col[4 * u + 4 * j] = B if j in J else R
                col[7 * u] = e
                out = tuple(col[v] for v in sorted(col))
                yield swap_rb(out) if swap else out


def count_type4_by_subsets(k):
    """Per-orientation type-4 count by summing over subsets I (valid for
    u up to ~20), to check the closed form of Theorem 5.1."""
    u = k - 1
    if u % 10 != 5:
        return 0
    d = (u + 3) // 8
    H = (7 * u + 3) // 4
    total = 0
    for bits in range(1 << u):
        I = {0} | {i + 1 for i in range(u) if (bits >> i) & 1}
        if any(u + 1 <= i1 + i2 <= H for i1 in I for i2 in I):
            continue
        M = max(I)
        total += 2 ** (u + 1 - max(d, M))       # colour at 7u green
        if M == u:
            total += 2 ** (u - max(d, M))       # red, u+1 in J forced
    return total


def extremal_family(k):
    """All labelled extremal colourings from the classification."""
    if k == 2:
        base = parse_word("RBBRGG")
        tail = parse_word("GGRBBR")
        seen = set()
        for perm in permutations((R, B, G)):
            for c in (R, B, G):
                col = tuple(perm[x] for x in base) + (c,) + \
                    tuple(perm[x] for x in tail)
                if col not in seen:
                    seen.add(col)
                    yield col
        return
    u = k - 1
    if u % 5:
        for swap in (False, True):
            for choices in product((R, B, G), repeat=u):
                yield ordinary_coloring(k, choices, swap)
    else:
        for swap in (False, True):
            yield from enumerate_type5(k, swap)
            yield from enumerate_type4(k, swap)


def extension_sums(k, family):
    """Table 13: monochromatic sums equal to N_k + 1 excluding each
    colour at the next position, in the fixed orientation.
    Returns {colour: summands_tuple}."""
    u = k - 1
    if family == "ordinary":
        return {R: (2 * u, 7 * u + 5), B: (4 * u, 5 * u + 5),
                G: (u + 5, 3 * u + 5) + (5,) * (u - 1)}
    if family == "type5":
        return {R: (2 * u - 3, 7 * u + 7), B: (4 * u - 1, 5 * u + 5),
                G: (u + 6, 3 * u + 3) + (5,) * (u - 1)}
    if family == "type4":
        return {R: (2 * u, 7 * u + 4), B: (3 * u, 6 * u + 4),
                G: (5 * u + 4, 4) + (4,) * (u - 1)}
    raise ValueError(family)


# ---------------------------------------------------------------- witnesses

WITNESS_WORDS = {  # Table 16, length S(3; 2, 2, k)
    2: "RGRBRBRGRGRGRB",
    3: "RBBRGGRGBBGRGGRBBRGRBBR",
    4: "RGRBBBBRGRGGGGRGRBBBBRGRGRGRBBBB",
    5: "RBRGRGRGRGBGGGBGGGBBGRBRGRGRBRGRBRGRBRGRB",
    6: "RBRGBBRGBGRGBGRBGGRBGGBRGGBRGBGRGBGRBBGRBRGRBRGBB",
    7: "RBRGRBRGRGRGRGRGBGGGBGGGBGGBBGGRBRGRGRGRGRBRGRBRGRBRGRBRGRB",
    8: "RBRGRBRGBBRGBBRGBGRGBGGGBGGRBGGBBGGBRGGBGGGBGRGBGRBBGRBBGRBRGRBRGRBR",
    9: "RBRGRBRGRBRGRGRGRGRGRGBGGGBGGGBGGGBBGGBBGGBRGRGRGRGRGRGRBRGRBRGRBRGRBRGRBRGRB",
}


def lemma71_coloring(k):
    """Lemma 7.1 witness on [S(3; 2, 2, k)]: R, B sum-free, every green
    solution has two distinct singleton values, some green total <= S-1.
    Table 16 words for k <= 9, Table 14 blocks for k >= 10 (length 9k-4).
    """
    if k <= 9:
        return parse_word(WITNESS_WORDS[k])
    q = -(-k // 4)
    c = -(-k // 2)
    a = k - 1 - 2 * q
    b = k - 1 - q
    starts = {  # residue mod 4 -> [(first position of block, colour)]
        0: [(4, G), (4 * k, B), (4 * (k + c), R)],
        1: [(1, R), (4 * c + 1, B), (4 * (k + q) + 1, G)],
        2: [(2, B), (4 * a + 2, G), (4 * (k + a) - 2, R)],
        3: [(3, R), (4 * b + 3, G), (4 * (k + b) - 1, B)],
    }
    col = []
    for v in range(1, 9 * k - 3):
        colour = starts[v % 4][0][1]
        for start, cc in starts[v % 4]:
            if v >= start:
                colour = cc
        col.append(colour)
    return tuple(col)


def mod11_coloring(length):
    """Lemma 7.2 residue colouring modulo 11."""
    col = []
    for v in range(1, length + 1):
        r = v % 11
        if r in (1, 3, 8, 10):
            col.append(R)
        elif r in (2, 5, 6, 9):
            col.append(B)
        else:
            col.append(G)
    return tuple(col)


def appendix_coloring(k):
    """Lemma A.1 obstruction colouring of [28l - 5], l = floor((k-1)/3)."""
    ell = (k - 1) // 3
    n = 28 * ell - 5
    table = {
        0: ([12 * ell, 15 * ell], [G, B, R]),
        1: ([5 * ell, 16 * ell], [R, B, G]),
        2: ([4 * ell, 16 * ell], [B, G, R]),
        3: ([8 * ell, 20 * ell], [R, G, B]),
    }
    return tuple(_row_colour(v, 1, 4, table) for v in range(1, n + 1))


# ---------------------------------------------------------------- clauses

def support_clause_counts(k, n):
    """Distinct forbidden supports on [n] for the admissible problem
    (Section 3): Schur triples for red/blue, restricted green supports
    {p, r, d, p + j r + (k-1-j) d}, j in {1, 3}.  Also returns the total
    initial clause count of the classification encoding: at-least-one
    per vertex + pairwise exclusions + support clauses (red and blue
    share the Schur supports) + 2 pattern clauses."""
    schur = set()
    for x in range(1, n + 1):
        for y in range(1, n + 1 - x):
            schur.add(tuple(sorted({x, y, x + y})))
    green = set()
    for j in (1, 3):
        if j > k - 1:
            continue
        c = k - 1 - j
        for p in range(1, n + 1):
            for r in range(1, n + 1):
                base = p + j * r
                if base + c > n:
                    break
                for d in range(1, n + 1):
                    t = base + c * d
                    if t > n:
                        break
                    support = {p, r, t}
                    if c:
                        support.add(d)
                    green.add(tuple(sorted(support)))
    total = n + 3 * n + 2 * len(schur) + len(green) + 2
    return {"schur": len(schur), "green": len(green), "initial": total}
