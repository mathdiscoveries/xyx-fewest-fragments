/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import XYXAvoid.FewestFragments

/-!
# Palomar Challenge Bridge for `xyx-fewest-fragments`

Proves the 7 self-contained, proof-free specification theorems in
`XYXAvoid.Challenge` directly from `XYXAvoid.FewestFragments` so that Palomar
Comparator sees byte-identical kernel expressions.
-/

@[expose] public section

namespace XYXAvoid.Challenge

/-- Contiguous factor occurrence of `u` inside an infinite word `W : ℕ → α`. -/
def IsFactorInf {α : Type*} (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

/-- A loopless directed graph on vertex type `V`. -/
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- A vertex-bijective subgraph embedding `H ↪ G`. -/
structure DigraphEmb {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toEquiv : V₁ ≃ V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toEquiv u) (toEquiv v)

/-- Occurrence of the XYX-formula of `G` in an infinite word `W : ℕ → α`. -/
def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

/-- An infinite word `W` avoids the XYX-formula of `G`. -/
def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

/-- The XYX-formula of `G` is 2-avoidable iff some infinite binary word avoids it. -/
def Avoidable2 {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf G W

/-- Total word-length measure of an assignment `h : V → List α`. -/
def occMeasure {V α : Type*} [Fintype V] (h : V → List α) : ℕ :=
  ∑ v : V, (h v).length

/-- 12-bit mask representing a loopless digraph on `Fin 4`. -/
abbrev Mask4 := Fin 4096

/-- Powers of 2 for the 12 arc positions. -/
def pow2 (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | _ => 2048

/-- Bit `i` of a natural number `m`. -/
def hasBit (m : ℕ) (i : Fin 12) : Bool :=
  (m / pow2 i) % 2 == 1

/-- Pack 12 booleans into a 12-bit natural number. -/
def packBits (b : Fin 12 → Bool) : ℕ :=
  (if b 0 then 1 else 0) +
  (if b 1 then 2 else 0) +
  (if b 2 then 4 else 0) +
  (if b 3 then 8 else 0) +
  (if b 4 then 16 else 0) +
  (if b 5 then 32 else 0) +
  (if b 6 then 64 else 0) +
  (if b 7 then 128 else 0) +
  (if b 8 then 256 else 0) +
  (if b 9 then 512 else 0) +
  (if b 10 then 1024 else 0) +
  (if b 11 then 2048 else 0)

/-- Enumeration of the 12 ordered pairs `(u, v)` of distinct vertices in `Fin 4`. -/
def arcOfIdx (i : Fin 12) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 0)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (2, 0)
  | 7 => (2, 1)
  | 8 => (2, 3)
  | 9 => (3, 0)
  | 10 => (3, 1)
  | _ => (3, 2)

/-- Arc index `Fin 12` for an ordered pair `(u, v)` of distinct vertices in `Fin 4`. -/
def idxOfArc (u v : Fin 4) : Fin 12 :=
  match u.val, v.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 0 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 2, 0 => 6
  | 2, 1 => 7
  | 2, 3 => 8
  | 3, 0 => 9
  | 3, 1 => 10
  | 3, 2 => 11
  | _, _ => 0

/-- Convert a 12-bit mask `m : Mask4` into a `LooplessDigraph (Fin 4)`. -/
def maskToDigraph (m : Mask4) : LooplessDigraph (Fin 4) where
  adj u v := u ≠ v ∧ hasBit m.val (idxOfArc u v) = true
  loopless _ h := h.1 rfl

/-- Number of arcs (popcount) of a 12-bit mask. -/
def arcCount (m : ℕ) : ℕ :=
  (List.finRange 12).countP (fun i => hasBit m i)

/-- Helper to build a function `Fin 4 → Fin 4`. -/
def mkPerm4 (a b c d : Fin 4) (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Explicit enumeration of all 24 permutations of `Fin 4` in lexicographic order. -/
def perm4Fun (k : Fin 24) : Fin 4 → Fin 4 :=
  match k.val with
  | 0  => mkPerm4 0 1 2 3
  | 1  => mkPerm4 0 1 3 2
  | 2  => mkPerm4 0 2 1 3
  | 3  => mkPerm4 0 2 3 1
  | 4  => mkPerm4 0 3 1 2
  | 5  => mkPerm4 0 3 2 1
  | 6  => mkPerm4 1 0 2 3
  | 7  => mkPerm4 1 0 3 2
  | 8  => mkPerm4 1 2 0 3
  | 9  => mkPerm4 1 2 3 0
  | 10 => mkPerm4 1 3 0 2
  | 11 => mkPerm4 1 3 2 0
  | 12 => mkPerm4 2 0 1 3
  | 13 => mkPerm4 2 0 3 1
  | 14 => mkPerm4 2 1 0 3
  | 15 => mkPerm4 2 1 3 0
  | 16 => mkPerm4 2 3 0 1
  | 17 => mkPerm4 2 3 1 0
  | 18 => mkPerm4 3 0 1 2
  | 19 => mkPerm4 3 0 2 1
  | 20 => mkPerm4 3 1 0 2
  | 21 => mkPerm4 3 1 2 0
  | 22 => mkPerm4 3 2 0 1
  | _  => mkPerm4 3 2 1 0

/-- Inverse index of each of the 24 permutations in `S_4`. -/
def perm4InvIdx (k : Fin 24) : Fin 24 :=
  match k.val with
  | 0  => 0
  | 1  => 1
  | 2  => 2
  | 3  => 4
  | 4  => 3
  | 5  => 5
  | 6  => 6
  | 7  => 7
  | 8  => 12
  | 9  => 18
  | 10 => 13
  | 11 => 19
  | 12 => 8
  | 13 => 10
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 22
  | 18 => 9
  | 19 => 11
  | 20 => 15
  | 21 => 21
  | 22 => 17
  | _  => 23

/-- Action of permutation `k` on arc index `i`. -/
def permArc (k : Fin 24) (i : Fin 12) : Fin 12 :=
  let p := arcOfIdx i
  idxOfArc (perm4Fun k p.1) (perm4Fun k p.2)

/-- Inverse action of permutation `k` on arc index `j`. -/
def permArcInv (k : Fin 24) (j : Fin 12) : Fin 12 :=
  permArc (perm4InvIdx k) j

/-- Action of permutation `k ∈ S_4` on a 12-bit digraph mask (as a `Nat`). -/
def permMaskNat (k : Fin 24) (m : ℕ) : ℕ :=
  packBits (fun j => hasBit m (permArcInv k j))

/-- Canonical `S_4`-orbit representative value of `m : Mask4`. -/
def canon4Val (m : Mask4) : ℕ :=
  (List.finRange 24).foldl (fun acc k => Nat.min acc (permMaskNat k m.val)) m.val

/-- Canonical `S_4`-orbit representative `canon4 : Mask4 → Mask4`. -/
def canon4 (m : Mask4) : Mask4 :=
  Fin.ofNat 4096 (canon4Val m)

/-- All isomorphism classes of loopless digraphs on `Fin 4` (including the empty digraph). -/
def allClasses4 : Finset Mask4 :=
  Finset.image canon4 Finset.univ

/-- All non-empty isomorphism classes of loopless digraphs on `Fin 4`. -/
def nonemptyClasses4 : Finset Mask4 :=
  allClasses4.filter (fun m => m.val ≠ 0)

def S1_mask  : Mask4 := 511
def G2_mask  : Mask4 := 2303
def G3_mask  : Mask4 := 895
def G4_mask  : Mask4 := 3295
def G5_mask  : Mask4 := 1887
def G6_mask  : Mask4 := 3511
def S10_mask : Mask4 := 3455

def M1_mask  : Mask4 := 1791
def M2_mask  : Mask4 := 1407
def M3_mask  : Mask4 := 2431
def M4_mask  : Mask4 := 3423
def M5_mask  : Mask4 := 3487

/-- The 7 specified upper-antichain 4-vertex loopless digraph masks: `S1, G2, G3, G4, G5, G6, S10`
(unconditional 2-avoidability is proved in this package for `S1`). -/
def min7Masks (i : Fin 7) : Mask4 :=
  match i.val with
  | 0 => S1_mask
  | 1 => G2_mask
  | 2 => G3_mask
  | 3 => G4_mask
  | 4 => G5_mask
  | 5 => G6_mask
  | _ => S10_mask

/-- The 5 boundary unavoidable 4-vertex loopless digraph masks: `M1..M5` (unavoidability proved in `five_maximal_unavoidable`; every `≤ 8`-arc class embeds into one of `M1..M5`). -/
def max5Masks (j : Fin 5) : Mask4 :=
  match j.val with
  | 0 => M1_mask
  | 1 => M2_mask
  | 2 => M3_mask
  | 3 => M4_mask
  | _ => M5_mask

def S1_graph : LooplessDigraph (Fin 4) := maskToDigraph S1_mask
def min7Graph (i : Fin 7) : LooplessDigraph (Fin 4) := maskToDigraph (min7Masks i)
def max5Graph (j : Fin 5) : LooplessDigraph (Fin 4) := maskToDigraph (max5Masks j)

/-- Upward-closure predicate: at least one of the 7 `min7` upper-antichain digraphs embeds into `c`. -/
def isAboveMin7 (c : Mask4) : Prop :=
  ∃ i : Fin 7, Nonempty (DigraphEmb (min7Graph i) (maskToDigraph c))

/-- Downward-closure predicate: `c` embeds into at least one of the 5 `max5` lower-antichain digraphs. -/
def isBelowMax5 (c : Mask4) : Prop :=
  ∃ j : Fin 5, Nonempty (DigraphEmb (maskToDigraph c) (max5Graph j))

open Classical in
/-- The `Finset` of non-empty isomorphism classes in the downward closure of `max5` (complement of `isAboveMin7`). -/
noncomputable def unavoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter (fun c => ¬ isAboveMin7 c)

/-- Apply a morphism letter-by-letter to a finite word. -/
def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

/-- Iterate an endomorphism `f` `n` times on a finite word. -/
def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

/-- The binary bifix morphism `σ : Bool → List Bool`: `0 ↦ 001011`, `1 ↦ 0011001`. -/
def fSigma : Bool → List Bool
  | false => [false, false, true, false, true, true]
  | true => [false, false, true, true, false, false, true]

/-- The infinite binary fixed point `W_sigma = fSigma^ω(0)`. -/
def W_sigma (i : ℕ) : Bool := (iterMorph fSigma i [false]).getD i false

/-! ### Private bridge lemmas to `XYXAvoid` -/

private def toLibG {V : Type*} (G : LooplessDigraph V) : XYXAvoid.LooplessDigraph V :=
  ⟨G.adj, G.loopless⟩

private theorem emb_iff_lib {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) :
    Nonempty (DigraphEmb H G) ↔ Nonempty (XYXAvoid.DigraphEmb (toLibG H) (toLibG G)) :=
  ⟨fun ⟨e⟩ => ⟨⟨e.toEquiv, e.map_adj⟩⟩, fun ⟨e⟩ => ⟨⟨e.toEquiv, e.map_adj⟩⟩⟩

private theorem list_getD_eq {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α) (h : n < l.length), l.getD n d = l[n]'h
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, n + 1, d, h => list_getD_eq t n d (Nat.lt_of_succ_lt_succ h)

private theorem iterMorph_eq {α : Type*} (f : α → List α) :
    ∀ (n : ℕ) (w : List α), iterMorph f n w = XYXAvoid.iterMorph f n w
  | 0, _ => rfl
  | n + 1, w => congrArg (XYXAvoid.applyMorph f) (iterMorph_eq f n w)

private theorem fSigma_eq : fSigma = XYXAvoid.fSigma := by
  funext x
  cases x <;> rfl

private theorem W_sigma_eq : W_sigma = XYXAvoid.W_sigma := by
  funext i
  change (iterMorph fSigma i [false]).getD i false =
    (XYXAvoid.iterMorph XYXAvoid.fSigma i [false])[i]'(
      XYXAvoid.lt_iterMorph_length XYXAvoid.fSigma false XYXAvoid.fSigma_nonempty XYXAvoid.fSigma_prolongable i)
  rw [fSigma_eq, iterMorph_eq]
  exact list_getD_eq _ i false
    (XYXAvoid.lt_iterMorph_length XYXAvoid.fSigma false XYXAvoid.fSigma_nonempty XYXAvoid.fSigma_prolongable i)

private theorem canon4_eq (m : Mask4) : canon4 m = XYXAvoid.canon4 m := by
  apply Fin.ext
  change canon4Val m % 4096 = XYXAvoid.canon4Val m
  exact Nat.mod_eq_of_lt (XYXAvoid.canon4Val_lt m)

private theorem allClasses4_eq : allClasses4 = XYXAvoid.allClasses4 := by
  unfold allClasses4 XYXAvoid.allClasses4
  have hfn : canon4 = XYXAvoid.canon4 := funext canon4_eq
  rw [hfn]

private theorem nonemptyClasses4_eq : nonemptyClasses4 = XYXAvoid.nonemptyClasses4 := by
  unfold nonemptyClasses4 XYXAvoid.nonemptyClasses4
  rw [allClasses4_eq]

private theorem min7Masks_eq (i : Fin 7) : min7Masks i = XYXAvoid.min7Masks i := by
  fin_cases i <;> rfl

private theorem max5Masks_eq (j : Fin 5) : max5Masks j = XYXAvoid.max5Masks j := by
  fin_cases j <;> rfl

private theorem isAboveMin7_iff (c : Mask4) : isAboveMin7 c ↔ XYXAvoid.isAboveMin7 c := by
  constructor
  · rintro ⟨i, he⟩
    refine ⟨i, (XYXAvoid.embedsMask_iff_nonempty_emb (XYXAvoid.min7Masks i) c).mpr ?_⟩
    rw [← min7Masks_eq i]
    exact (emb_iff_lib (min7Graph i) (maskToDigraph c)).mp he
  · rintro ⟨i, he⟩
    have hne := (XYXAvoid.embedsMask_iff_nonempty_emb (XYXAvoid.min7Masks i) c).mp he
    rw [← min7Masks_eq i] at hne
    exact ⟨i, (emb_iff_lib (min7Graph i) (maskToDigraph c)).mpr hne⟩

private theorem isBelowMax5_iff (c : Mask4) : isBelowMax5 c ↔ XYXAvoid.isBelowMax5 c := by
  constructor
  · rintro ⟨j, he⟩
    refine ⟨j, (XYXAvoid.embedsMask_iff_nonempty_emb c (XYXAvoid.max5Masks j)).mpr ?_⟩
    rw [← max5Masks_eq j]
    exact (emb_iff_lib (maskToDigraph c) (max5Graph j)).mp he
  · rintro ⟨j, he⟩
    have hne := (XYXAvoid.embedsMask_iff_nonempty_emb c (XYXAvoid.max5Masks j)).mp he
    rw [← max5Masks_eq j] at hne
    exact ⟨j, (emb_iff_lib (maskToDigraph c) (max5Graph j)).mpr hne⟩

private theorem unavoidableClasses4_eq : unavoidableClasses4 = XYXAvoid.unavoidableClasses4 := by
  ext c
  simp only [unavoidableClasses4, XYXAvoid.unavoidableClasses4, Finset.mem_filter,
    nonemptyClasses4_eq, isAboveMin7_iff]

private theorem avoidable2_iff_lib {V : Type*} (G : LooplessDigraph V) :
    Avoidable2 G ↔ XYXAvoid.Avoidable2 (toLibG G) := Iff.rfl

private theorem mem_nonempty_lib {c : Mask4} (hc : c ∈ nonemptyClasses4) :
    c ∈ XYXAvoid.nonemptyClasses4 := by
  rwa [nonemptyClasses4_eq] at hc

private theorem max5_prop_eq :
    (∀ j : Fin 5, ¬ Avoidable2 (max5Graph j)) =
      (∀ j : Fin 5, ¬ XYXAvoid.Avoidable2 (XYXAvoid.max5Graph j)) := by
  apply propext
  constructor <;> intro h j <;> have hj : toLibG (max5Graph j) = XYXAvoid.max5Graph j := by
    change XYXAvoid.maskToDigraph (max5Masks j) = XYXAvoid.maskToDigraph (XYXAvoid.max5Masks j)
    rw [max5Masks_eq j]
  · rw [← hj, ← avoidable2_iff_lib]; exact h j
  · rw [avoidable2_iff_lib, hj]; exact h j

/-! ### Compared declarations (2 main theorems and 5 supporting results; 7 total) -/

/-- Theorem 1: No loopless 4-vertex digraph with at most 8 arcs is 2-avoidable. -/
theorem four_var_le8_unavoidable_uncond (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) :=
  XYXAvoid.four_var_le8_unavoidable_uncond m h8

/-- Theorem 2: `W_sigma` avoids the 9-fragment formula `S1_graph`, so `S1_graph` is 2-avoidable,
a 9-arc 2-avoidable 4-vertex digraph exists, and no `≤ 8`-arc 4-vertex digraph is 2-avoidable. -/
theorem thm_nine_suffice :
    AvoidsDigraphInf S1_graph W_sigma ∧
    Avoidable2 S1_graph ∧
    (∃ m : Mask4, arcCount m.val = 9 ∧ Avoidable2 (maskToDigraph m)) ∧
    (∀ m : Mask4, arcCount m.val ≤ 8 → ¬ Avoidable2 (maskToDigraph m)) := by
  rw [W_sigma_eq]
  exact XYXAvoid.thm_nine_suffice

/-- Lemma 3: There are 217 non-empty and 218 total `S_4` classes of loopless 4-vertex digraphs. -/
theorem lem_card_classes_complete :
    nonemptyClasses4.card = 217 ∧ allClasses4.card = 218 := by
  rw [nonemptyClasses4_eq, allClasses4_eq]
  exact XYXAvoid.lem_card_classes_complete

/-- Lemma 4: Every mask lies above `min7` or below `max5`, and never both. -/
theorem lem_mask_dichotomy_complete (m : Mask4) :
    (isAboveMin7 m ∨ isBelowMax5 m) ∧ ¬ (isAboveMin7 m ∧ isBelowMax5 m) := by
  rw [isAboveMin7_iff, isBelowMax5_iff]
  exact XYXAvoid.lem_mask_dichotomy_complete m

/-- Lemma 5: Every non-empty canonical class with at most 8 arcs belongs to
`unavoidableClasses4` and embeds into at least one of `M1..M5`. -/
theorem lem_le8_unavoidable_complete {c : Mask4} (hc : c ∈ nonemptyClasses4)
    (h8 : arcCount c.val ≤ 8) :
    c ∈ unavoidableClasses4 ∧ isBelowMax5 c := by
  rw [unavoidableClasses4_eq, isBelowMax5_iff]
  exact XYXAvoid.lem_le8_unavoidable_complete (mem_nonempty_lib hc) h8

/-- Lemma 6: Soundness of the freeze-or-desubstitute descent checker. -/
theorem freeze_or_desub_soundness {V α State : Type*} [Fintype V]
    (G : LooplessDigraph V) (W : ℕ → α)
    (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
    (hstart : s₀ ∈ Cert)
    (hinit : ∀ h : V → List α, (∀ v, h v ≠ []) →
      (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
      Sat s₀ (occMeasure h))
    (hclosed : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ →
      (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ μ' : ℕ, Sat s' μ') ∨
      (∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ')) :
    AvoidsDigraphInf G W :=
  XYXAvoid.freeze_or_desub_soundness (toLibG G) W freeVars Sat Cert s₀ hstart hinit hclosed

/-- Proposition 7: All five boundary unavoidable digraphs `M1..M5` are not 2-avoidable. -/
theorem five_maximal_unavoidable : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j) := by
  rw [max5_prop_eq]
  exact XYXAvoid.five_maximal_unavoidable

end XYXAvoid.Challenge
