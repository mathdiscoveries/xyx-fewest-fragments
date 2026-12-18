/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Tactic.FinCases

/-!
# Literal-Mode Statement-Fidelity Sanity Checks for `XYXAvoid.Challenge`

Affirmative and negative tests covering all 49 definitions in `Challenge.lean`
and pure-kernel hypothesis-satisfiability witnesses and binder-inhabitation checks for all 5 quantified compared theorems
(`thm_nine_suffice` and `lem_card_classes_complete` have 0 leading binders).
-/

@[expose] public section

namespace XYXAvoidSanity

open XYXAvoid.Challenge

/-! ## Concrete Helpers -/

def oneArcG : LooplessDigraph (Fin 2) where
  adj u v := u = 0 ∧ v = 1
  loopless v h := by
    have : (0 : Fin 2) = 1 := h.1.symm.trans h.2
    exact absurd this (by decide)

def emptyG : LooplessDigraph (Fin 2) where
  adj _ _ := False
  loopless _ h := h

def natId : ℕ → ℕ := fun n => n

theorem not_occurs_oneArc_natId : ¬ OccursDigraphInf oneArcG natId := by
  rintro ⟨h, hne, hadj⟩
  obtain ⟨i, hi⟩ := hadj 0 1 ⟨rfl, rfl⟩
  have h0pos : 0 < (h 0).length := List.length_pos_iff.mpr (hne 0)
  have h1pos : 0 < (h 1).length := List.length_pos_iff.mpr (hne 1)
  set L0 := (h 0).length
  set L1 := (h 1).length
  have hlen : (h 0 ++ h 1 ++ h 0).length = L0 + L1 + L0 := by simp [L0, L1]; omega
  have e1 := hi 0 (by omega)
  have e2 := hi (L0 + L1) (by omega)
  have eq1 : (h 0 ++ h 1 ++ h 0)[0]'(by omega) = (h 0)[0]'h0pos := by
    have h01 : 0 < (h 0 ++ h 1).length := by simp [L0, L1]; omega
    rw [List.getElem_append_left h01, List.getElem_append_left h0pos]
  have eq2 : (h 0 ++ h 1 ++ h 0)[L0 + L1]'(by omega) = (h 0)[0]'h0pos := by
    have hge : (h 0 ++ h 1).length ≤ L0 + L1 := by simp [L0, L1]
    rw [List.getElem_append_right hge]
    congr 1
    simp [L0, L1]
  have hval : natId (i + 0) = natId (i + (L0 + L1)) :=
    e1.trans (eq1.trans (eq2.symm.trans e2.symm))
  dsimp [natId] at hval
  omega

theorem occurs_oneArc_constBool : OccursDigraphInf oneArcG (fun _ => false) := by
  refine ⟨fun _ => [false], fun _ => by simp, fun u v _ => ?_⟩
  exact ⟨0, fun j hj => by
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j + 3 => simp at hj; omega⟩

/-! ## Positive and Negative Definition Tests (All 49 Definitions) -/

theorem IsFactorInf_pos : IsFactorInf [0, 1, 2] natId :=
  ⟨0, fun j hj => by
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j + 3 => simp at hj; omega⟩

theorem IsFactorInf_neg : ¬ IsFactorInf [0, 0] natId := by
  rintro ⟨i, hi⟩
  have h0 := hi 0 (by decide)
  have h1 := hi 1 (by decide)
  dsimp [natId] at h0 h1
  omega

theorem LooplessDigraph_pos : Nonempty (LooplessDigraph (Fin 2)) := ⟨oneArcG⟩
theorem LooplessDigraph_neg : ¬ ∃ G : LooplessDigraph (Fin 2), G.adj 0 0 := by
  rintro ⟨G, h⟩; exact G.loopless 0 h

theorem DigraphEmb_pos : Nonempty (DigraphEmb emptyG oneArcG) :=
  ⟨⟨Equiv.refl (Fin 2), fun h => False.elim h⟩⟩

theorem DigraphEmb_neg : ¬ Nonempty (DigraphEmb oneArcG emptyG) := by
  rintro ⟨e⟩
  exact e.map_adj ⟨rfl, rfl⟩

theorem OccursDigraphInf_pos : OccursDigraphInf oneArcG (fun _ => false) :=
  occurs_oneArc_constBool

theorem OccursDigraphInf_neg : ¬ OccursDigraphInf oneArcG natId :=
  not_occurs_oneArc_natId

theorem AvoidsDigraphInf_pos : AvoidsDigraphInf oneArcG natId :=
  not_occurs_oneArc_natId

theorem AvoidsDigraphInf_neg : ¬ AvoidsDigraphInf oneArcG (fun _ => false) :=
  fun h => h occurs_oneArc_constBool

theorem Avoidable2_pos {V : Type*} (G : LooplessDigraph V)
    (h : ∃ W : ℕ → Bool, AvoidsDigraphInf G W) : Avoidable2 G := h

theorem Avoidable2_neg : ¬ Avoidable2 emptyG := by
  rintro ⟨W, hW⟩
  exact hW ⟨fun _ => [false], fun _ => by simp, fun _ _ h => False.elim h⟩

theorem occMeasure_pos : occMeasure (fun _ : Fin 2 => [false, true]) = 4 := by decide
theorem occMeasure_neg : occMeasure (fun _ : Fin 2 => [false, true]) ≠ 2 := by decide

theorem Mask4_pos : ((0 : Mask4) : Mask4).val = 0 := rfl
theorem Mask4_neg : (0 : Mask4) ≠ (1 : Mask4) := by decide

theorem pow2_pos : pow2 3 = 8 := by decide
theorem pow2_neg : pow2 3 ≠ 4 := by decide

theorem hasBit_pos : hasBit 5 2 = true := by decide
theorem hasBit_neg : hasBit 5 1 ≠ true := by decide

theorem packBits_pos : packBits (fun i => decide (i.val = 0 ∨ i.val = 2)) = 5 := by decide
theorem packBits_neg : packBits (fun _ => false) ≠ 1 := by decide

theorem arcOfIdx_pos : arcOfIdx 0 = (0, 1) := by decide
theorem arcOfIdx_neg : arcOfIdx 0 ≠ (1, 0) := by decide

theorem idxOfArc_pos : idxOfArc 0 1 = 0 := by decide
theorem idxOfArc_neg : idxOfArc 1 0 ≠ 0 := by decide

theorem maskToDigraph_pos : (maskToDigraph 1).adj 0 1 := by
  dsimp only [maskToDigraph]; decide
theorem maskToDigraph_neg : ¬ (maskToDigraph 1).adj 1 0 := by
  dsimp only [maskToDigraph]; decide

theorem arcCount_pos : arcCount 511 = 9 := by decide
theorem arcCount_neg : arcCount 511 ≠ 8 := by decide

theorem mkPerm4_pos : mkPerm4 1 2 3 0 0 = 1 := by decide
theorem mkPerm4_neg : mkPerm4 1 2 3 0 0 ≠ 0 := by decide

theorem perm4Fun_pos : perm4Fun 0 2 = 2 := by decide
theorem perm4Fun_neg : perm4Fun 1 2 ≠ 2 := by decide

theorem perm4InvIdx_pos : perm4InvIdx 9 = 18 := by decide
theorem perm4InvIdx_neg : perm4InvIdx 9 ≠ 9 := by decide

theorem permArc_pos : permArc 0 4 = 4 := by decide
theorem permArc_neg : permArc 1 1 ≠ 1 := by decide

theorem permArcInv_pos : permArcInv 0 4 = 4 := by decide
theorem permArcInv_neg : permArcInv 1 1 ≠ 1 := by decide

theorem permMaskNat_pos : permMaskNat 0 511 = 511 := by decide
theorem permMaskNat_neg : permMaskNat 6 1 ≠ 1 := by decide

theorem canon4Val_pos : canon4Val 1 = 1 := by decide
theorem canon4Val_neg : canon4Val 2 ≠ 2 := by decide

theorem canon4_pos : canon4 1 = 1 := by decide
theorem canon4_neg : canon4 2 ≠ 2 := by decide

theorem allClasses4_pos : (0 : Mask4) ∈ allClasses4 :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by decide⟩

theorem allClasses4_neg : allClasses4 ≠ ∅ :=
  Finset.Nonempty.ne_empty ⟨0, allClasses4_pos⟩

theorem nonemptyClasses4_pos : (1 : Mask4) ∈ nonemptyClasses4 := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by decide⟩, by decide⟩

theorem nonemptyClasses4_neg : (0 : Mask4) ∉ nonemptyClasses4 := by
  intro h
  exact (Finset.mem_filter.mp h).2 rfl

theorem S1_mask_pos : S1_mask = 511 := rfl
theorem S1_mask_neg : S1_mask ≠ 0 := by decide

theorem G2_mask_pos : G2_mask = 2303 := rfl
theorem G2_mask_neg : G2_mask ≠ 0 := by decide

theorem G3_mask_pos : G3_mask = 895 := rfl
theorem G3_mask_neg : G3_mask ≠ 0 := by decide

theorem G4_mask_pos : G4_mask = 3295 := rfl
theorem G4_mask_neg : G4_mask ≠ 0 := by decide

theorem G5_mask_pos : G5_mask = 1887 := rfl
theorem G5_mask_neg : G5_mask ≠ 0 := by decide

theorem G6_mask_pos : G6_mask = 3511 := rfl
theorem G6_mask_neg : G6_mask ≠ 0 := by decide

theorem S10_mask_pos : S10_mask = 3455 := rfl
theorem S10_mask_neg : S10_mask ≠ 0 := by decide

theorem M1_mask_pos : M1_mask = 1791 := rfl
theorem M1_mask_neg : M1_mask ≠ 0 := by decide

theorem M2_mask_pos : M2_mask = 1407 := rfl
theorem M2_mask_neg : M2_mask ≠ 0 := by decide

theorem M3_mask_pos : M3_mask = 2431 := rfl
theorem M3_mask_neg : M3_mask ≠ 0 := by decide

theorem M4_mask_pos : M4_mask = 3423 := rfl
theorem M4_mask_neg : M4_mask ≠ 0 := by decide

theorem M5_mask_pos : M5_mask = 3487 := rfl
theorem M5_mask_neg : M5_mask ≠ 0 := by decide

theorem min7Masks_pos : min7Masks 0 = S1_mask := rfl
theorem min7Masks_neg : min7Masks 0 ≠ min7Masks 1 := by decide

theorem max5Masks_pos : max5Masks 0 = M1_mask := rfl
theorem max5Masks_neg : max5Masks 0 ≠ max5Masks 1 := by decide

theorem S1_graph_pos : S1_graph.adj 0 1 := by
  dsimp only [S1_graph, maskToDigraph, S1_mask]; decide
theorem S1_graph_neg : ¬ S1_graph.adj 3 0 := by
  dsimp only [S1_graph, maskToDigraph, S1_mask]; decide

theorem min7Graph_pos : (min7Graph 0).adj 0 1 := by
  dsimp only [min7Graph, maskToDigraph, min7Masks, S1_mask]; decide
theorem min7Graph_neg : ¬ (min7Graph 0).adj 3 0 := by
  dsimp only [min7Graph, maskToDigraph, min7Masks, S1_mask]; decide

theorem max5Graph_pos : (max5Graph 0).adj 0 1 := by
  dsimp only [max5Graph, maskToDigraph, max5Masks, M1_mask]; decide
theorem max5Graph_neg : ¬ (max5Graph 0).adj 2 3 := by
  dsimp only [max5Graph, maskToDigraph, max5Masks, M1_mask]; decide

theorem isAboveMin7_pos : isAboveMin7 S1_mask :=
  ⟨0, ⟨⟨Equiv.refl (Fin 4), fun h => h⟩⟩⟩

theorem isAboveMin7_neg : ¬ isAboveMin7 1 := by
  rintro ⟨i, ⟨e⟩⟩
  have h01 : (min7Graph i).adj 0 1 := by
    fin_cases i <;> (dsimp only [min7Graph, maskToDigraph, min7Masks, S1_mask, G2_mask, G3_mask, G4_mask, G5_mask, G6_mask, S10_mask]; decide)
  have h02 : (min7Graph i).adj 0 2 := by
    fin_cases i <;> (dsimp only [min7Graph, maskToDigraph, min7Masks, S1_mask, G2_mask, G3_mask, G4_mask, G5_mask, G6_mask, S10_mask]; decide)
  have ha := e.map_adj h01
  have hb := e.map_adj h02
  have huniq : ∀ u v : Fin 4, (maskToDigraph 1).adj u v → u = 0 ∧ v = 1 := by
    dsimp only [maskToDigraph]; decide
  have h1 := (huniq _ _ ha).2
  have h2 := (huniq _ _ hb).2
  have h12 : (1 : Fin 4) = 2 := e.toEquiv.injective (h1.trans h2.symm)
  exact absurd h12 (by decide)

theorem isBelowMax5_pos : isBelowMax5 M1_mask :=
  ⟨0, ⟨⟨Equiv.refl (Fin 4), fun h => h⟩⟩⟩

theorem isBelowMax5_neg : ¬ isBelowMax5 4095 := by
  rintro ⟨j, ⟨e⟩⟩
  have hmiss : ∃ a b : Fin 4, a ≠ b ∧ ¬ (max5Graph j).adj a b := by
    fin_cases j
    · exact ⟨2, 3, by decide, by dsimp only [max5Graph, maskToDigraph, max5Masks, M1_mask]; decide⟩
    · exact ⟨3, 0, by decide, by dsimp only [max5Graph, maskToDigraph, max5Masks, M2_mask]; decide⟩
    · exact ⟨3, 0, by decide, by dsimp only [max5Graph, maskToDigraph, max5Masks, M3_mask]; decide⟩
    · exact ⟨1, 3, by decide, by dsimp only [max5Graph, maskToDigraph, max5Masks, M4_mask]; decide⟩
    · exact ⟨1, 3, by decide, by dsimp only [max5Graph, maskToDigraph, max5Masks, M5_mask]; decide⟩
  rcases hmiss with ⟨a, b, hab, hnot⟩
  have hne : e.toEquiv.symm a ≠ e.toEquiv.symm b := fun h => hab (e.toEquiv.symm.injective h)
  have hfull : ∀ u v : Fin 4, u ≠ v → (maskToDigraph 4095).adj u v := by
    dsimp only [maskToDigraph]; decide
  have hadj := e.map_adj (hfull _ _ hne)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hadj
  exact hnot hadj

theorem unavoidableClasses4_pos : (1 : Mask4) ∈ unavoidableClasses4 := by
  unfold unavoidableClasses4
  simp only [Finset.mem_filter]
  exact ⟨nonemptyClasses4_pos, isAboveMin7_neg⟩

theorem unavoidableClasses4_neg : (0 : Mask4) ∉ unavoidableClasses4 := by
  unfold unavoidableClasses4
  simp only [Finset.mem_filter]
  intro h
  exact nonemptyClasses4_neg h.1

theorem applyMorph_pos : applyMorph fSigma [false] = [false, false, true, false, true, true] := by decide
theorem applyMorph_neg : applyMorph fSigma [false] ≠ [false] := by decide

theorem iterMorph_pos : iterMorph fSigma 0 [false] = [false] := by decide
theorem iterMorph_neg : iterMorph fSigma 1 [false] ≠ [false] := by decide

theorem fSigma_pos : fSigma true = [false, false, true, true, false, false, true] := by decide
theorem fSigma_neg : fSigma false ≠ fSigma true := by decide

theorem W_sigma_pos : W_sigma 0 = false := by decide
theorem W_sigma_neg : W_sigma 2 ≠ false := by decide

/-! ## Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks (All 5 Quantified Compared Theorems) -/

theorem four_var_le8_unavoidable_uncond_nonvacuous :
    ∃ (m : Mask4) (_ : arcCount m.val ≤ 8), True :=
  ⟨1, by decide, trivial⟩

theorem lem_mask_dichotomy_complete_nonvacuous :
    ∃ (_ : Mask4), True :=
  ⟨1, trivial⟩

theorem lem_le8_unavoidable_complete_nonvacuous :
    ∃ (c : Mask4) (_ : c ∈ nonemptyClasses4) (_ : arcCount c.val ≤ 8), True :=
  ⟨1, nonemptyClasses4_pos, by decide, trivial⟩

theorem freeze_or_desub_soundness_nonvacuous :
    ∃ (V α State : Type) (_ : Fintype V) (G : LooplessDigraph V) (W : ℕ → α)
      (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
      (_ : s₀ ∈ Cert)
      (_ : ∀ h : V → List α, (∀ v, h v ≠ []) →
        (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
        Sat s₀ (occMeasure h))
      (_ : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ →
        (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ μ' : ℕ, Sat s' μ') ∨
        (∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ')), True :=
  ⟨Fin 2, ℕ, Unit, inferInstance, oneArcG, natId, fun _ => 0, fun _ _ => False, {()}, (),
    rfl,
    fun h hne hadj => not_occurs_oneArc_natId ⟨h, hne, hadj⟩,
    fun _ _ _ h => False.elim h,
    trivial⟩

theorem five_maximal_unavoidable_nonvacuous :
    ∃ (_ : Fin 5), True :=
  ⟨0, trivial⟩

end XYXAvoidSanity
