# The Fewest Fragments of a 2-Avoidable Four-Variable xyx-Formula (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving unconditionally that the minimum number of fragments of a 2-avoidable loopless 4-variable xyx-formula is 9, answering the four-variable fewer-fragments problem in Section 7 of Ochem and Rosenfeld (2021):

- **Upper bound ("Nine suffice"):** The fixed point $w = \sigma^\omega(0)$ of the binary bifix morphism $\sigma(0) = 001011$, $\sigma(1) = 0011001$ avoids the 9-fragment formula $F_{S_1} = ABA.BAB.ACA.CAC.BCB.CBC.ADA.BDB.CDC$, certified by a reflected 2,829-state descent closure (`W_sigma_avoids_S1`, `thm_nine_suffice`).
- **Lower bound ("Eight do not"):** Every loopless 4-vertex digraph with at most 8 arcs embeds into at least one of 5 maximal unavoidable digraphs $M_1, \dots, M_5$, all five proved non-2-avoidable inside Lean 4 via reflected two-sided factor-learning DAGs (`five_maximal_unavoidable`, `r10_2_1_le8_unavoidable_uncond`).
- **Coverage:** 7 of 7 main results (100%), 4 of 4 abstract claims (100%), 2 of 2 headline results (100%) across 56 modules (362 audited public theorems, 36 compared theorems, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Status:** Unrefereed. Generated and checked by AI systems.
- **Companion page & working paper:** https://mathdiscoveries.org/results/xyx-fewest-fragments
