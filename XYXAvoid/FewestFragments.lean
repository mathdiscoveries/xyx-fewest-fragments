/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Census
public import XYXAvoid.Descent
public import XYXAvoid.MaxLeanM1
public import XYXAvoid.MaxLeanM2
public import XYXAvoid.MaxLeanM3
public import XYXAvoid.MaxLeanM4
public import XYXAvoid.MaxLeanM5
public import XYXAvoid.MaxLeanSigmaS1

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Minimum-Fragment Threshold

Assembles the exact minimal import closure (excluding the Narayana and pairwise-incompatibility
modules) proving both main theorems (2 of 2 main results) and 5 supporting results
(7 compared declarations) unconditionally inside the
pure Lean 4 kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only):

1. `four_var_le8_unavoidable_uncond`: every loopless 4-vertex digraph with `≤ 8` arcs is not
   2-avoidable ("Eight do not").
2. `thm_nine_suffice`: `W_sigma = fSigma^ω(0)` avoids the 9-fragment formula `S1`, so `S1` is
   2-avoidable and `9` is the exact minimum number of fragments ("Nine suffice").
3. `lem_card_classes_complete`: exact cardinality `217` non-empty (`218` total) `S_4` classes.
4. `lem_mask_dichotomy_complete`: exclusive dichotomy of all `4096` masks into above `min7`
   or below `max5`.
5. `lem_le8_unavoidable_complete`: every non-empty canonical class with `≤ 8` arcs belongs to
   `unavoidableClasses4` and embeds into at least one of `M1..M5`.
6. `freeze_or_desub_soundness` (in `XYXAvoid.Descent`): two-move lexicographic descent soundness.
7. `five_maximal_unavoidable`: all 5 boundary digraphs `M1..M5` are unconditionally not 2-avoidable.
-/

@[expose] public section

namespace XYXAvoid

section FewestFragments

/-- All 5 boundary 4-vertex digraphs (`M1..M5`) are unconditionally NOT 2-avoidable (unavoidable). This proves unavoidability only, not maximality among unavoidable digraphs: e.g. `M2` (mask `1407`) has the strict supergraph `S10` (mask `3455`), whose 2-avoidability is not proved here. -/
theorem five_maximal_unavoidable : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j) := by
  intro j
  fin_cases j
  · exact M1_not_avoidable2
  · exact M2_not_avoidable2
  · exact M3_not_avoidable2
  · exact M4_not_avoidable2
  · exact M5_not_avoidable2

/-- **Unconditional Eight-Do-Not Bound**: every 4-vertex loopless digraph with at most
`8` arcs defines an unavoidable `xyx`-formula over the binary alphabet. -/
theorem four_var_le8_unavoidable_uncond (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) :=
  four_var_le8_unavoidable five_maximal_unavoidable m h8

/-- `S1` (9 arcs) is 2-avoidable (witnessed by `W_sigma`). -/
theorem S1_avoidable2 : Avoidable2 S1_graph :=
  ⟨W_sigma, W_sigma_avoids_S1⟩

/-- **Unconditional Minimum-Fragment Threshold**:
a 4-variable `xyx`-formula with `9` fragments is 2-avoidable (`S1`), and NO 4-variable
`xyx`-formula with `≤ 8` fragments is 2-avoidable. -/
theorem min_avoidable_fragments_eq_9 :
    (∃ m : Mask4, arcCount m.val = 9 ∧ Avoidable2 (maskToDigraph m)) ∧
    (∀ m : Mask4, arcCount m.val ≤ 8 → ¬ Avoidable2 (maskToDigraph m)) :=
  ⟨⟨S1_mask, rfl, S1_avoidable2⟩, four_var_le8_unavoidable_uncond⟩

/-- Headline bundle for Theorem 2 (`thm:nine-suffice`): `W_sigma` avoids `S1_graph`,
`S1_graph` is 2-avoidable, a 9-arc 2-avoidable loopless 4-vertex digraph exists, and no
`≤ 8`-arc loopless 4-vertex digraph is 2-avoidable. -/
theorem thm_nine_suffice :
    AvoidsDigraphInf S1_graph W_sigma ∧
    Avoidable2 S1_graph ∧
    (∃ m : Mask4, arcCount m.val = 9 ∧ Avoidable2 (maskToDigraph m)) ∧
    (∀ m : Mask4, arcCount m.val ≤ 8 → ¬ Avoidable2 (maskToDigraph m)) :=
  ⟨W_sigma_avoids_S1, S1_avoidable2, min_avoidable_fragments_eq_9⟩

/-- Exact cardinality bundle for Lemma 3 (`lem:card-classes`): `217` non-empty and `218` total
`S_4` isomorphism classes of loopless 4-vertex digraphs. -/
theorem lem_card_classes_complete :
    nonemptyClasses4.card = 217 ∧ allClasses4.card = 218 :=
  ⟨card_classes_4, card_all_classes_4⟩

/-- Exclusive antichain dichotomy bundle for Lemma 4 (`lem:mask-dichotomy`):
every `12`-bit loopless 4-vertex digraph lies above `min7` or below
`max5`, and never both. -/
theorem lem_mask_dichotomy_complete (m : Mask4) :
    (isAboveMin7 m ∨ isBelowMax5 m) ∧ ¬ (isAboveMin7 m ∧ isBelowMax5 m) :=
  ⟨mask4_dichotomy m, not_above_and_below m⟩

/-- Reduction bundle for Lemma 5 (`lem:le8-unavoidable-class`): every non-empty canonical class
with `≤ 8` arcs belongs to `unavoidableClasses4` and embeds into at least one of `M1..M5`. -/
theorem lem_le8_unavoidable_complete {c : Mask4} (hc : c ∈ nonemptyClasses4)
    (h8 : arcCount c.val ≤ 8) :
    c ∈ unavoidableClasses4 ∧ isBelowMax5 c := by
  have hunav : c ∈ unavoidableClasses4 := all_le8_arcs_unavoidable hc h8
  have hnotabove : ¬ isAboveMin7 c := (Finset.mem_filter.mp hunav).2
  rcases mask4_dichotomy c with hab | hbel
  · exact absurd hab hnotabove
  · exact ⟨hunav, hbel⟩

/-- Bifix coding bundle for `fSigma` (`0 ↦ 001011`, `1 ↦ 0011001`). -/
theorem sigma_bifix_coding :
    IsPrefixCode fSigma ∧ IsSuffixCode fSigma ∧ Function.Injective (applyMorph fSigma) :=
  ⟨fSigma_isPrefixCode, fSigma_isSuffixCode, applyMorph_fSigma_injective⟩

end FewestFragments

end XYXAvoid
