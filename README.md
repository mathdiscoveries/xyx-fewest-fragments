# The Fewest Fragments of a 2-Avoidable Four-Variable xyx-Formula

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 7 of 7 proved main results (100%)** establishing that `9` is the exact minimum number of fragments of a 2-avoidable loopless four-variable `xyx`-formula (`7` compared theorems in `Challenge.lean` / `Solution.lean`; `Solution.lean` and the audited `XYXAvoid` proof library contain zero `sorry`, zero `native_decide`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, while `Challenge.lean` intentionally holds the 7 Palomar Comparator `sorry` statement placeholders, checked against `Solution.lean` by Palomar Comparator after submission).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/xyx-fewest-fragments
- **Author:** Tyler B. Hughes (Generated and checked by AI systems; unrefereed)

## Highlights

- **Theorem 1 (`XYXAvoid.Challenge.four_var_le8_unavoidable_uncond`):** Every loopless 4-vertex digraph with at most 8 arcs defines a non-2-avoidable `xyx`-formula over `{0, 1}`.
- **Theorem 2 (`XYXAvoid.Challenge.thm_nine_suffice`):** The binary fixed point $w = \sigma^\omega(0)$ of $0 \mapsto 001011$, $1 \mapsto 0011001$ avoids the 9-fragment formula $F_{S_1}$, establishing 9 as the exact minimum fragment count.
- **Lemmas 3–5 (`lem_card_classes_complete`, `lem_mask_dichotomy_complete`, `lem_le8_unavoidable_complete`):** Exact 217-class $S_4$ census, unconditional exclusive combinatorial partition of all 4,096 masks by the specified upper antichain `min7` ($S_1, G_2 \dots G_6, S_{10}$) and lower antichain `max5` ($M_1 \dots M_5$), and reduction of every $\le 8$-arc class into the downward closure of $M_1 \dots M_5$.
- **Lemma 6 & Proposition 7 (`freeze_or_desub_soundness`, `five_maximal_unavoidable`):** Lexicographic two-move descent soundness and unconditional refutation of all five boundary unavoidable digraphs $M_1 \dots M_5$ (establishing unavoidability of all $\le 8$-arc classes; avoidability among the seven `min7` graphs is proved unconditionally here for $S_1$, while the other six `min7` positive witnesses are not proved in this package).

## Verification

```sh
lake build Challenge Solution
```

No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Pascal Ochem, Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"* ([arXiv:2005.05505](https://arxiv.org/abs/2005.05505), [doi:10.37236/9593](https://doi.org/10.37236/9593)) — Read in full (both journal and arXiv printings). Defines xyx-formulas and their digraph correspondence (Section 5), Lemma 18, Theorem 19, Theorem 23 (12-arc complete 4-vertex digraph is 2-avoidable), and Section 7 open question asking for a 2-avoidable 4-variable xyx-formula with fewer fragments.
- **Jeffrey Shallit**, *"The Narayana Morphism and Related Words"* ([arXiv:2503.01026](https://arxiv.org/abs/2503.01026)) — Read in full (arXiv PDF). Classical Narayana morphism background.
- **OEIS Foundation Inc.**, *"Entry A105083: Trajectory of 1 under the morphism 1 -> 12, 2 -> 3, 3 -> 1"* ([OEIS A105083](https://oeis.org/A105083)) — Read in full (OEIS record). Classical definition of Narayana's word on {1, 2, 3}.
