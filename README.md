# Fewest Fragments of a 2-Avoidable 4-Variable xyx-Formula (Exact 9)

Pure-kernel Lean 4.35 + Mathlib formalization covering **both main theorems (2 of 2 main results, 100%) and 5 supporting results** establishing that `9` is the exact minimum number of fragments of a 2-avoidable loopless four-variable `xyx`-formula (`7` compared theorems in `Challenge.lean` / `Solution.lean`; `Solution.lean` and the audited `XYXAvoid` proof library contain zero `sorry`, zero `native_decide`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, while `Challenge.lean` intentionally holds the 7 Palomar Comparator `sorry` statement placeholders, checked against `Solution.lean` by Palomar Comparator after submission).

- **Companion preprint and interactive Lean 4 Proof Blueprint:** https://mathdiscoveries.org/results/xyx-fewest-fragments
- **Author:** Tyler B. Hughes (Generated and checked by AI systems; unrefereed)

## Highlights

- **Theorem 1 (`XYXAvoid.Challenge.four_var_le8_unavoidable_uncond`):** Every loopless 4-vertex digraph with at most 8 arcs defines a non-2-avoidable `xyx`-formula over `{0, 1}`.
- **Theorem 2 (`XYXAvoid.Challenge.thm_nine_suffice`):** The binary fixed point $w = \sigma^\omega(0)$ of $0 \mapsto 001011$, $1 \mapsto 0011001$ avoids the 9-fragment formula $F_{S_1}$, establishing 9 as the exact minimum fragment count.
- **Lemmas 3–5 (`lem_card_classes_complete`, `lem_mask_dichotomy_complete`, `lem_le8_unavoidable_complete`):** Supporting pure-kernel re-verification of the classical 218-class unlabeled 4-vertex digraph count (`217` non-empty; OEIS `A000273(4) = 218`, Harary–Palmer), unconditional exclusive combinatorial partition of all 4,096 masks by the specified upper antichain `min7` ($S_1, G_2 \dots G_6, S_{10}$) and lower antichain `max5` ($M_1 \dots M_5$), and reduction of every $\le 8$-arc class into the downward closure of $M_1 \dots M_5$.
- **Lemma 6 & Proposition 7 (`freeze_or_desub_soundness`, `five_maximal_unavoidable`):** Standalone abstract `(freeVars, \mu)` lexicographic descent lemma (`Descent.lean`; Theorem 2's concrete certificate instead invokes `avoids_W_sigma_of_cert` on `(stateMeasure, freeCount)` in `MaxLeanSigmaBase.lean`) and unconditional refutation of all five boundary unavoidable digraphs $M_1 \dots M_5$ (establishing unavoidability of all $\le 8$-arc classes; avoidability among the seven `min7` graphs is proved unconditionally here for $S_1$, while the other six `min7` positive witnesses are not proved in this package).

## Verification

```sh
lake build Challenge Solution
```

No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"* (`https://doi.org/10.37236/9593`, arXiv:2005.05505) — Defines `xyx`-formulas and their digraph correspondence, proves 12 fragments suffice on 4 variables (Theorem 23), and asks for fewer fragments in Section 7.
- **Jeffrey Shallit**, *"The Narayana Morphism and Related Words"* (`https://arxiv.org/abs/2503.01026`) — Background on the Narayana morphism.
- **OEIS Foundation Inc.**, *"Entry A000273: Number of unlabeled simple digraphs with n nodes."* (`https://oeis.org/A000273`) — Classical count `218` of unlabeled loopless digraphs on 4 vertices (Harary–Palmer, *Graphical Enumeration*), re-verified in Lean 4 in Lemma 3.
- **OEIS Foundation Inc.**, *"Entry A105083"* (`https://oeis.org/A105083`) — Classical definition of Narayana's word.
- **P. Ochem**, *"A family of formulas with reversal of arbitrarily high avoidability index"* (`https://arxiv.org/abs/2103.07693`, 2021) — a neighbouring result: formulas with reversal of unbounded avoidability index, not the fewest fragments of a 2-avoidable xyx-formula.
- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of formulas with two variables"* (`doi:10.37236/6536`, `https://arxiv.org/abs/1606.03955`, *Electronic Journal of Combinatorics* 24(4), 2017, #P4.30) — Abstract and bibliographic metadata inspected only; full text not read. Contextual background on 2-avoidability of formulas with two variables.
- **Guilhem Gamard, Pascal Ochem, Gwénaël Richomme, and Patrice Séébold**, *"Avoidability of circular formulas"* (`doi:10.1016/j.tcs.2017.11.014`, `https://arxiv.org/abs/1610.04439`, *Theoretical Computer Science* 726, 2018, 1–4) — Abstract and bibliographic metadata inspected only; full text not read. Contextual background on circular formulas.
- **James D. Currie, Lucas Mol, and Narad Rampersad**, *"Avoidance bases for formulas with reversal"* (`https://arxiv.org/abs/1711.08025`, *Theoretical Computer Science* 738, 2018, 25–41) — Abstract and bibliographic metadata inspected only; full text not read. Contextual background on formulas with reversal.
- Pascal Ochem, Matthieu Rosenfeld, "On some interesting ternary formulas" ([arXiv:1706.03233](https://arxiv.org/abs/1706.03233)).
- Golnaz Badkobeh, Pascal Ochem, "Avoiding conjugacy classes on the 5-letter alphabet" ([arXiv:1811.08231](https://arxiv.org/abs/1811.08231)).
- James D. Currie, Lucas Mol, "The undirected repetition threshold and undirected pattern avoidance" ([arXiv:2006.07474](https://arxiv.org/abs/2006.07474)).
- Antoine Domenech, Pascal Ochem, "Doubled patterns with reversal and square-free doubled patterns" ([arXiv:2105.04673](https://arxiv.org/abs/2105.04673)).
- Pascal Ochem, "Half-flips are 5-avoidable" ([arXiv:2605.18811](https://arxiv.org/abs/2605.18811)).
- Pascal Ochem, "The avoidability indices of formulas" ([arXiv:2612.26006](https://arxiv.org/abs/2612.26006)).
- Pascal Ochem, "Undecidability of binary avoidability for triples of distinct variables" ([arXiv:2612.33867](https://arxiv.org/abs/2612.33867)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
