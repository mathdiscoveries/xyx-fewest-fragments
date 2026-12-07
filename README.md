# The Fewest Fragments of a 2-Avoidable Four-Variable xyx-Formula

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 7 of 7 proved main results (100%)** establishing that `9` is the exact minimum number of fragments of a 2-avoidable loopless four-variable `xyx`-formula (`7` compared theorems in `Challenge.lean` / `Solution.lean`; zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/xyx-fewest-fragments
- **Author:** Tyler B. Hughes (Generated and checked by AI systems; unrefereed)

## Highlights

- **Theorem 1 (`XYXAvoid.Challenge.four_var_le8_unavoidable_uncond`):** Every loopless 4-vertex digraph with at most 8 arcs defines a non-2-avoidable `xyx`-formula over `{0, 1}`.
- **Theorem 2 (`XYXAvoid.Challenge.thm_nine_suffice`):** The binary fixed point $w = \sigma^\omega(0)$ of $0 \mapsto 001011$, $1 \mapsto 0011001$ avoids the 9-fragment formula $F_{S_1}$, establishing 9 as the exact minimum fragment count.
- **Lemmas 3–5 (`lem_card_classes_complete`, `lem_mask_dichotomy_complete`, `lem_le8_unavoidable_complete`):** Exact 217-class $S_4$ census, exclusive dichotomy between the 7 minimal avoidable and 5 maximal unavoidable classes, and reduction of every $\le 8$-arc class to $M_1 \dots M_5$.
- **Lemma 6 & Proposition 7 (`freeze_or_desub_soundness`, `five_maximal_unavoidable`):** Lexicographic two-move descent soundness and unconditional refutation of all five maximal unavoidable digraphs $M_1 \dots M_5$.

## Verification

```sh
lake build Challenge Solution
```

No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"* (`https://doi.org/10.37236/9593`, arXiv:2005.05505) — Defines `xyx`-formulas and their digraph correspondence, proves 12 fragments suffice on 4 variables (Theorem 23), and asks for fewer fragments in Section 7.
- **Jeffrey Shallit**, *"The Narayana Morphism and Related Words"* (`https://arxiv.org/abs/2503.01026`) — Background on the Narayana morphism.
- **OEIS Foundation Inc.**, *"Entry A105083"* (`https://oeis.org/A105083`) — Classical definition of Narayana's word.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
