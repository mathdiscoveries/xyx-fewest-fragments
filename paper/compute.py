"""Hermetic exact replay of the finite computations listed below for the xyx-fewest-fragments manuscript.

Zero external dependencies (Python standard library + `ouropen_emit`). Not replayed here, and
quoted in the paper from external runs: the full tree searches for M2..M5 (tested and avoiding
counts and the upper bounds on their longest avoiding words) and the sizes of the external
descent runs. Replays:
  1. Complete S_4 orbit census of all 2^12 = 4,096 loopless digraphs on 4 vertices
     (218 total classes, 217 non-empty), exact Lean 12-bit masks for the 7 minimal
     and 5 boundary classes (max5), antichain/disjointness checks, exact 12 / 205
     dichotomy, 197 <= 8-arc classes covered by M1..M5, and exact arc-count table.
  2. Worked 14-letter occurrence of F_G5 in alpha(nar)[:14] = 01101001101101 with
     A = 1, B = 0, C = 10, D = 01, shortest prefix 13,
     contrast against F_S1 (0 occurrences in all 14 letters), warm-up one-arrow
     ABA tree (lengths 1..4, 26 words tested), and cube-freeness witness 000.
  3. Coding and iterate lengths of sigma (0 -> 001011, 1 -> 0011001) and companion
     Narayana morphisms alpha, gamma: bifix/prefix/suffix code checks, exact iterate
     lengths [1, 6, 39, 252, 1629, 10530] satisfying L_{k+2} = 6 L_{k+1} + 3 L_k,
     and exact 1,000-letter unbounded-block-length scans of w, alpha(nar), gamma(nar)
     against F_S1 (plus shortest occurrences of G2..G6 in w).
  4. Exact verification of all 5 boundary unavoidable longest-word witnesses M1..M5
     (each avoids M_j while both 1-bit extensions contain occurrences), plus full
     unpruned exhaustive binary tree replay for M1 (max length 81, 31,058 avoiding,
     62,118 tested, peak 752 at n = 41).
"""

from __future__ import annotations

# Standard Library
import itertools
from typing import Any

# First Party
from ouropen_emit import Emitter

LETTERS = "ABCD"
ARCS_12 = [(a, b) for a in range(4) for b in range(4) if a != b]
PERMS_24 = list(itertools.permutations(range(4)))

MINIMAL_SPECS = (
    ("S1", "01 02 03 10 12 13 20 21 23", 511),
    ("G2", "01 02 03 10 12 13 20 21 32", 2303),
    ("G3", "01 02 03 10 12 13 20 23 30", 895),
    ("G4", "01 02 03 10 12 20 21 31 32", 3295),
    ("G5", "01 02 03 10 12 20 23 30 31", 1887),
    ("G6", "01 02 03 12 13 21 23 31 32", 3511),
    ("S10", "01 02 03 10 12 13 20 23 31 32", 3455),
)

MAXIMAL_SPECS = (
    ("M1", "01 02 03 10 12 13 20 21 30 31", 1791,
     "001010010100100110100100110100101001001101001001101001010010011010010100100110101"),
    ("M2", "01 02 03 10 12 13 20 23 31", 1407,
     "0010110010110010100101100101100100101100101001011001011001001011001010010110010100101100"),
    ("M3", "01 02 03 10 12 13 20 23 32", 2431,
     "00101100101100101001100101001100101100101001100101001100101100101001100101100110010100110010100110011"),
    ("M4", "01 02 03 10 12 20 23 31 32", 3423,
     "00110010110110010110010110101100101101100101101011001011011001011001011010110010110110010110101100101101100101100101101011001011011001011001011010110010110101100101"),
    ("M5", "01 02 03 10 12 21 23 31 32", 3487,
     "0101100101001011001010010110010110010010110010100101100101100100101100101001011001001011001010010110010110010010110010100101100100101100101001011001011001001011001"),
)

SIGMA = ("001011", "0011001")
NARAYANA = ("01", "2", "0")
ALPHA = ("0", "11", "01")
GAMMA = ("001", "1001", "101")


def format_tex_int(n: int) -> str:
    sign = "-" if n < 0 else ""
    return sign + f"{abs(n):,}".replace(",", "{,}")


class GroupedEmitter(Emitter):
    def emit(self, key: str, value: Any, **kwargs: Any) -> Any:
        if (
            isinstance(value, int)
            and not isinstance(value, bool)
            and "tex" not in kwargs
            and "fmt" not in kwargs
        ):
            kwargs["tex"] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def parse_arcs(spec: str) -> frozenset[tuple[int, int]]:
    return frozenset((int(tok[0]), int(tok[1])) for tok in spec.split())


def arcs_to_mask(arcs: frozenset[tuple[int, int]]) -> int:
    m = 0
    for idx, arc in enumerate(ARCS_12):
        if arc in arcs:
            m |= 1 << idx
    return m


def mask_to_arcs(m: int) -> frozenset[tuple[int, int]]:
    return frozenset(arc for idx, arc in enumerate(ARCS_12) if (m >> idx) & 1)


def relabel(G: frozenset[tuple[int, int]], p: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    return frozenset((p[a], p[b]) for a, b in G)


def canon_mask(m: int) -> int:
    G = mask_to_arcs(m)
    return min(arcs_to_mask(relabel(G, p)) for p in PERMS_24)


def embeds(H: frozenset[tuple[int, int]], G: frozenset[tuple[int, int]]) -> bool:
    return any(relabel(H, p) <= G for p in PERMS_24)


def apply_morph(word: str, morph: tuple[str, ...]) -> str:
    return "".join(morph[int(ch)] for ch in word)


def fixed_point(morph: tuple[str, ...], length: int) -> str:
    w = "0"
    while len(w) < length:
        w = apply_morph(w, morph)
    return w[:length]


def xyx_pairs(w: str) -> tuple[dict[str, set[str]], dict[str, set[str]], int]:
    out: dict[str, set[str]] = {}
    inn: dict[str, set[str]] = {}
    n = len(w)
    count = 0
    for d in range(2, n):
        run = 0
        for p in range(n - d - 1, -1, -1):
            run = run + 1 if w[p] == w[p + d] else 0
            for i in range(1, min(run, d - 1) + 1):
                x, y = w[p : p + i], w[p + i : p + d]
                ys = out.setdefault(x, set())
                if y not in ys:
                    ys.add(y)
                    inn.setdefault(y, set()).add(x)
                    count += 1
    return out, inn, count


def _candidates(G, v, h, out, inn):
    sets = []
    for a, b in G:
        if a == v and b in h:
            sets.append(inn.get(h[b], ()))
        elif b == v and a in h:
            sets.append(out.get(h[a], ()))
    if not sets:
        has_out = any(a == v for a, _ in G)
        has_in = any(b == v for _, b in G)
        sets = ([out.keys()] if has_out else []) + ([inn.keys()] if has_in else [])
    sets.sort(key=len)
    first, rest = sets[0], sets[1:]
    return sorted((x for x in first if all(x in s for s in rest)), key=lambda s: (len(s), s))


def _extend(G, h, out, inn, order):
    free = [v for v in order if v not in h]
    if not free:
        return dict(h)
    v = free[0]
    for x in _candidates(G, v, h, out, inn):
        h[v] = x
        found = _extend(G, h, out, inn, order)
        del h[v]
        if found is not None:
            return found
    return None


def find_occurrence(G: frozenset[tuple[int, int]], w: str, table=None):
    out, inn = table if table is not None else xyx_pairs(w)[:2]
    verts = sorted({v for arc in G for v in arc})
    deg = {v: sum(v in arc for arc in G) for v in verts}
    order = sorted(verts, key=lambda v: (-deg[v], v))
    return _extend(G, {}, out, inn, order)


def shortest_occurrence_prefix(G: frozenset[tuple[int, int]], w: str, table=None):
    if find_occurrence(G, w, table=table) is None:
        return None, None
    lo, hi = 1, len(w)
    while lo < hi:
        mid = (lo + hi) // 2
        if find_occurrence(G, w[:mid]) is None:
            lo = mid + 1
        else:
            hi = mid
    return lo, find_occurrence(G, w[:lo])


def _candidates_pre(out_nb, in_nb, v, h, out, inn):
    sets = []
    for b in out_nb[v]:
        if b in h:
            s = inn.get(h[b])
            if not s:
                return ()
            sets.append(s)
    for a in in_nb[v]:
        if a in h:
            s = out.get(h[a])
            if not s:
                return ()
            sets.append(s)
    if not sets:
        if out_nb[v]:
            sets.append(out)
        if in_nb[v]:
            sets.append(inn)
    if len(sets) == 1:
        return sets[0]
    sets.sort(key=len)
    first, rest = sets[0], sets[1:]
    return [x for x in first if all(x in s for s in rest)]


def _extend_fast(out_nb, in_nb, order, idx, h, out, inn):
    n = len(order)
    while idx < n and order[idx] in h:
        idx += 1
    if idx == n:
        return True
    v = order[idx]
    for x in _candidates_pre(out_nb, in_nb, v, h, out, inn):
        h[v] = x
        if _extend_fast(out_nb, in_nb, order, idx + 1, h, out, inn):
            del h[v]
            return True
        del h[v]
    return False


class ExhaustiveTree:
    """Exact unpruned depth-first binary tree of words avoiding all formulas in `graphs`."""

    def __init__(self, graphs: list[frozenset[tuple[int, int]]]):
        self.gdata = []
        for G in graphs:
            verts = tuple(sorted({v for arc in G for v in arc}))
            deg = {v: sum(v in arc for arc in G) for v in verts}
            order = tuple(sorted(verts, key=lambda v: (-deg[v], v)))
            out_nb = {v: tuple(b for a, b in G if a == v) for v in verts}
            in_nb = {v: tuple(a for a, b in G if b == v) for v in verts}
            arcs = tuple((a, b, (b, a) in G) for a, b in sorted(G))
            self.gdata.append((arcs, out_nb, in_nb, order))
        self.out: dict[str, set[str]] = {}
        self.inn: dict[str, set[str]] = {}
        self.counts: dict[int, int] = {}
        self.tested = 0
        self.best = ""

    def _new_pairs(self, w: str) -> list[tuple[str, str]]:
        n = len(w)
        found = []
        out_get = self.out.get
        for i in range(1, (n - 1) // 2 + 1):
            x = w[n - i :]
            limit = n - 2 * i
            ys = out_get(x)
            pos = w.find(x, 0, limit + i - 1)
            while pos != -1 and pos < limit:
                y = w[pos + i : n - i]
                if ys is None or y not in ys:
                    found.append((x, y))
                pos = w.find(x, pos + 1, limit + i - 1)
        return found

    def _dead(self, added: list[tuple[str, str]]) -> bool:
        out = self.out
        inn = self.inn
        for arcs, out_nb, in_nb, order in self.gdata:
            for x, y in added:
                yx_ok = None
                for a, b, sym in arcs:
                    if sym:
                        if yx_ok is None:
                            ys = out.get(y)
                            yx_ok = (ys is not None and x in ys)
                        if not yx_ok:
                            continue
                    if _extend_fast(out_nb, in_nb, order, 0, {a: x, b: y}, out, inn):
                        return True
        return False

    def _grow(self, w: str = "") -> None:
        for ch in "01":
            v = w + ch
            self.tested += 1
            added = self._new_pairs(v)
            for x, y in added:
                self.out.setdefault(x, set()).add(y)
                self.inn.setdefault(y, set()).add(x)
            if not (added and self._dead(added)):
                lv = len(v)
                self.counts[lv] = self.counts.get(lv, 0) + 1
                if lv > len(self.best):
                    self.best = v
                self._grow(v)
            for x, y in added:
                self.out[x].discard(y)
                self.inn[y].discard(x)

    def run(self) -> "ExhaustiveTree":
        self._grow("")
        return self


def main() -> int:
    em = GroupedEmitter()

    # --- 1. Complete 4-variable census (4096 -> 217 classes) ---
    min_graphs = {name: parse_arcs(spec) for name, spec, _ in MINIMAL_SPECS}
    max_graphs = {name: parse_arcs(spec) for name, spec, *_ in MAXIMAL_SPECS}

    for name, spec, expected_mask in MINIMAL_SPECS:
        m = arcs_to_mask(parse_arcs(spec))
        em.check(f"mask_{name}", m == expected_mask, f"{m} == {expected_mask}")
    for name, spec, expected_mask, _ in MAXIMAL_SPECS:
        m = arcs_to_mask(parse_arcs(spec))
        em.check(f"mask_{name}", m == expected_mask, f"{m} == {expected_mask}")

    total_masks = 1 << len(ARCS_12)
    em.emit("total_masks", total_masks, note="2^12 loopless digraphs on 4 vertices")
    canon_set = {canon_mask(m) for m in range(total_masks)}
    nonempty = sorted(c for c in canon_set if c != 0)
    em.emit("classes_all", len(canon_set), note="All S_4 classes including empty")
    em.emit("classes_nonempty", len(nonempty), note="Non-empty S_4 classes")
    em.check("classes_count", len(canon_set) == 218 and len(nonempty) == 217)

    # Antichain and disjointness
    min_list = list(min_graphs.items())
    max_list = list(max_graphs.items())
    em.check(
        "min7_antichain",
        all(not embeds(g1, g2) for i, (_, g1) in enumerate(min_list) for j, (_, g2) in enumerate(min_list) if i != j),
    )
    em.check(
        "max5_antichain",
        all(not embeds(g1, g2) for i, (_, g1) in enumerate(max_list) for j, (_, g2) in enumerate(max_list) if i != j),
    )
    em.check(
        "disjoint_antichains",
        all(not embeds(g1, g2) for _, g1 in min_list for _, g2 in max_list),
    )

    by_arcs = {k: [0, 0] for k in range(1, 13)}
    for c in nonempty:
        G = mask_to_arcs(c)
        ab = any(embeds(H, G) for H in min_graphs.values())
        bl = any(embeds(G, H) for H in max_graphs.values())
        em.check(f"dichotomy_{c}", ab != bl)
        by_arcs[len(G)][1 if ab else 0] += 1

    avoid_count = sum(v[1] for v in by_arcs.values())
    unavoid_count = sum(v[0] for v in by_arcs.values())
    le8_unavoid = sum(by_arcs[k][0] for k in range(1, 9))
    le8_avoid = sum(by_arcs[k][1] for k in range(1, 9))
    em.emit("classes_avoid", avoid_count, note="Non-empty classes above min7 (computed by embedding)")
    em.emit("classes_unavoid", unavoid_count, note="Non-empty classes below M1..M5 (computed by embedding)")
    em.emit("classes_le8", le8_unavoid, note="Non-empty classes with <= 8 arcs")
    em.emit("classes_9_avoid", by_arcs[9][1], note="9-arc classes above min7 (computed by embedding)", auxiliary=True)
    em.emit("classes_9_unavoid", by_arcs[9][0], note="9-arc classes below M1..M5 (computed by embedding)", auxiliary=True)
    em.emit("classes_9_total", by_arcs[9][0] + by_arcs[9][1], note="9-arc total classes", auxiliary=True)
    em.check("census_totals", avoid_count == 12 and unavoid_count == 205 and le8_unavoid == 197 and le8_avoid == 0)

    census_rows = []
    for k in range(1, 9):
        u, a = by_arcs[k]
        census_rows.append(f"{k} & {u + a} & {u} & {a} \\\\")
    census_rows.append("\\midrule")
    census_rows.append(f"$\\le 8$ subtotal & {le8_unavoid} & {le8_unavoid} & {le8_avoid} \\\\")
    census_rows.append("\\midrule")
    for k in range(9, 13):
        u, a = by_arcs[k]
        census_rows.append(f"{k} & {u + a} & {u} & {a} \\\\")
    census_rows.append("\\midrule")
    census_rows.append(f"Total & {len(nonempty)} & {unavoid_count} & {avoid_count} \\\\")
    em.emit_table("census_rows", "\n".join(census_rows))

    # --- 2. Worked 14-letter occurrence & ABA warm-up ---
    # Box 1 verbatim snippet
    w = "01101001101101"  # alpha(nar)[:14]
    h = {"A": "1", "B": "0", "C": "10", "D": "01"}
    G5 = ["ABA","ACA","ADA","BAB","BCB","CAC","CDC","DAD","DBD"]
    S1 = ["ABA","BAB","ACA","CAC","BCB","CBC","ADA","BDB","CDC"]
    assert all(h[f[0]]+h[f[1]]+h[f[2]] in w for f in G5)
    assert [f for f in S1
            if h[f[0]]+h[f[1]]+h[f[2]] not in w] == ["CBC","BDB"]
    w14 = w
    nar13 = fixed_point(NARAYANA, 13)
    em.check("nar13_match", nar13 == "0120010120120" and apply_morph(nar13, ALPHA)[:14] == w14)
    g5_frags = G5
    em.check("g5_in_w14", all((h[f[0]] + h[f[1]] + h[f[2]]) in w14 for f in g5_frags))
    short_g5, _ = shortest_occurrence_prefix(min_graphs["G5"], w14)
    em.emit("g5_short_prefix", short_g5, note="Shortest prefix of w14 containing F_G5")
    em.check("s1_absent_w14", find_occurrence(min_graphs["S1"], w14) is None)
    s1_frags = ["ABA", "BAB", "ACA", "CAC", "BCB", "CBC", "ADA", "BDB", "CDC"]
    s1_missing = [f for f in s1_frags if (h[f[0]] + h[f[1]] + h[f[2]]) not in w14]
    em.check("s1_missing_under_h", s1_missing == ["CBC", "BDB"])

    t_aba = ExhaustiveTree([parse_arcs("01")]).run()
    em.emit("aba_max_len", max(t_aba.counts), note="Longest binary word avoiding ABA")
    em.emit("aba_tested", t_aba.tested, note="Words tested in one-arrow ABA tree")
    em.check("aba_counts", t_aba.counts == {1: 2, 2: 4, 3: 4, 4: 2} and t_aba.tested == 26)
    em.check("cube_witness", find_occurrence(min_graphs["S1"], "000") == {0: "0", 1: "0", 2: "0", 3: "0"})

    # --- 3. Sigma coding, iterate lengths, and 1,000-letter prefix scans ---
    def is_prefix_code(m: tuple[str, ...]) -> bool:
        return all(not m[j].startswith(m[i]) for i in range(len(m)) for j in range(len(m)) if i != j)

    def is_suffix_code(m: tuple[str, ...]) -> bool:
        return all(not m[j].endswith(m[i]) for i in range(len(m)) for j in range(len(m)) if i != j)

    em.check("sigma_bifix", is_prefix_code(SIGMA) and is_suffix_code(SIGMA))
    em.check("nar_codes", is_suffix_code(NARAYANA) and is_suffix_code(ALPHA) and is_prefix_code(GAMMA))

    rows = ["0"]
    for _ in range(5):
        rows.append(apply_morph(rows[-1], SIGMA))
    sigma_lens = [len(r) for r in rows]
    em.check("sigma_recurrence", all(sigma_lens[k] == 6 * sigma_lens[k - 1] + 3 * sigma_lens[k - 2] for k in range(2, 6)))
    em.emit("sigma_len2", sigma_lens[2], note="|sigma^2(0)|")
    em.emit("sigma_len3", sigma_lens[3], note="|sigma^3(0)|")
    em.emit("sigma_len4", sigma_lens[4], note="|sigma^4(0)|")
    em.emit("sigma_len5", sigma_lens[5], note="|sigma^5(0)|")

    scan_len = em.emit("scan_len", 1000, note="input_param: exact prefix scan length")
    w_pref = rows[4][:scan_len]
    out_w, inn_w, npairs_w = xyx_pairs(w_pref)
    em.emit("pairs_w_1000", npairs_w, note="Distinct xyx-pairs in w[:1000]")
    em.check("w_1000_avoids_S1_S10", find_occurrence(min_graphs["S1"], w_pref, (out_w, inn_w)) is None
             and find_occurrence(min_graphs["S10"], w_pref, (out_w, inn_w)) is None)
    w_occ = {}
    for name in ("G2", "G3", "G4", "G5", "G6"):
        slen, _ = shortest_occurrence_prefix(min_graphs[name], w_pref, (out_w, inn_w))
        w_occ[name] = slen
    em.emit("w_occ_g2_g5", w_occ["G2"], note="Shortest occurrence of G2..G5 in w")
    em.emit("w_occ_g6", w_occ["G6"], note="Shortest occurrence of G6 in w")
    em.check("w_occ_exact", w_occ == {"G2": 22, "G3": 22, "G4": 22, "G5": 22, "G6": 141})

    nar_src = fixed_point(NARAYANA, 900)
    a_pref = apply_morph(nar_src, ALPHA)[:scan_len]
    out_a, inn_a, npairs_a = xyx_pairs(a_pref)
    em.emit("pairs_alpha_1000", npairs_a, note="Distinct xyx-pairs in alpha(nar)[:1000]")
    em.check("alpha_1000_avoids_S1", find_occurrence(min_graphs["S1"], a_pref, (out_a, inn_a)) is None)

    g_pref = apply_morph(nar_src, GAMMA)[:scan_len]
    out_g, inn_g, npairs_g = xyx_pairs(g_pref)
    em.emit("pairs_gamma_1000", npairs_g, note="Distinct xyx-pairs in gamma(nar)[:1000]")
    em.check("gamma_1000_avoids_S1", find_occurrence(min_graphs["S1"], g_pref, (out_g, inn_g)) is None)

    # --- 4. Five boundary witnesses & full unpruned M1 tree ---
    max_lens = {}
    for name, spec, _mask, witness in MAXIMAL_SPECS:
        G = parse_arcs(spec)
        em.check(f"{name}_witness_avoids", find_occurrence(G, witness) is None)
        em.check(f"{name}_witness_ext0", find_occurrence(G, witness + "0") is not None)
        em.check(f"{name}_witness_ext1", find_occurrence(G, witness + "1") is not None)
        max_lens[name] = len(witness)
        em.emit(f"{name.lower()}_max_len", len(witness), note=f"Length of the right-maximal avoiding witness for {name}" + (" (longest, by the full tree)" if name == "M1" else " (that none is longer comes from external searches)"))

    em.emit("max5_force_len", max(max_lens.values()) + 1, note="max(M1..M5 witness lengths) + 1")

    t_m1 = ExhaustiveTree([max_graphs["M1"]]).run()
    m1_max = max(t_m1.counts)
    m1_avoid = sum(t_m1.counts.values())
    m1_peak_n, m1_peak_cnt = max(t_m1.counts.items(), key=lambda kv: kv[1])
    em.emit("m1_tree_avoid", m1_avoid, note="Non-empty binary words avoiding M1")
    em.emit("m1_tree_tested", t_m1.tested, note="Total binary words tested in M1 tree")
    em.emit("m1_peak_n", m1_peak_n, note="Length attaining peak M1-avoiding count")
    em.emit("m1_peak_cnt", m1_peak_cnt, note="Peak M1-avoiding count")
    em.check("m1_tree_exact", m1_max == 81 and m1_avoid == 31058 and t_m1.tested == 62118 and m1_peak_cnt == 752 and m1_peak_n == 41)

    em.save()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
