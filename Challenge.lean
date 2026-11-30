/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace XYXAvoid

section Words
variable {α β : Type*}

def IsFactorInf (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

end Words

section Digraphs

structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

structure DigraphHom {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toFun : V₁ → V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toFun u) (toFun v)

structure DigraphEmb {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toEquiv : V₁ ≃ V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toEquiv u) (toEquiv v)

def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

def Avoidable2 {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf G W

end Digraphs

section Morphisms
variable {α β : Type*}

def applyMorph (f : α → List β) (w : List α) : List β :=
  w.flatMap f

def iterMorph (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

theorem lt_iterMorph_length (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ) :
    n < (iterMorph f n [a₀]).length := by sorry

def fixedPoint (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (i : ℕ) : α :=
  (iterMorph f i [a₀])[i]'(lt_iterMorph_length f a₀ hne hprol i)

def IsPrefixCode (f : α → List β) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (f a <+: f b)

def IsSuffixCode (f : α → List β) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (f a <:+ f b)

def fSigma : Bool → List Bool
  | false => [false, false, true, false, true, true]
  | true => [false, false, true, true, false, false, true]

theorem fSigma_nonempty : ∀ a : Bool, fSigma a ≠ [] := by sorry

theorem fSigma_prolongable : ∃ t : List Bool, fSigma false = false :: t ∧ t ≠ [] := by sorry

def W_sigma : ℕ → Bool :=
  fixedPoint fSigma false fSigma_nonempty fSigma_prolongable

end Morphisms

def occMeasure {V α : Type*} [Fintype V] (h : V → List α) : ℕ :=
  ∑ v : V, (h v).length

section CensusDefs

abbrev Mask4 := Fin 4096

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


def hasBit (m : ℕ) (i : Fin 12) : Bool :=
  (m / pow2 i) % 2 == 1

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

def maskToDigraph (m : Mask4) : LooplessDigraph (Fin 4) where
  adj u v := u ≠ v ∧ hasBit m.val (idxOfArc u v) = true
  loopless _ h := h.1 rfl

def arcCount (m : ℕ) : ℕ :=
  (List.finRange 12).countP (fun i => hasBit m i)

def mkPerm4 (a b c d : Fin 4) (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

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

def permArc (k : Fin 24) (i : Fin 12) : Fin 12 :=
  let p := arcOfIdx i
  idxOfArc (perm4Fun k p.1) (perm4Fun k p.2)

def permArcInv (k : Fin 24) (j : Fin 12) : Fin 12 :=
  permArc (perm4InvIdx k) j

def permMaskNat (k : Fin 24) (m : ℕ) : ℕ :=
  packBits (fun j => hasBit m (permArcInv k j))

def canon4Val (m : Mask4) : ℕ :=
  (List.finRange 24).foldl (fun acc k => Nat.min acc (permMaskNat k m.val)) m.val

theorem canon4Val_lt (m : Mask4) : canon4Val m < 4096 := by sorry

def canon4 (m : Mask4) : Mask4 :=
  ⟨canon4Val m, canon4Val_lt m⟩

def allClasses4 : Finset Mask4 :=
  Finset.image canon4 Finset.univ

def nonemptyClasses4 : Finset Mask4 :=
  allClasses4.filter (fun m => m.val ≠ 0)

def permMaskFast (k m : ℕ) : ℕ :=
  let b0 := m % 2; let m1 := m / 2
  let b1 := m1 % 2; let m2 := m1 / 2
  let b2 := m2 % 2; let m3 := m2 / 2
  let b3 := m3 % 2; let m4 := m3 / 2
  let b4 := m4 % 2; let m5 := m4 / 2
  let b5 := m5 % 2; let m6 := m5 / 2
  let b6 := m6 % 2; let m7 := m6 / 2
  let b7 := m7 % 2; let m8 := m7 / 2
  let b8 := m8 % 2; let m9 := m8 / 2
  let b9 := m9 % 2; let m10 := m9 / 2
  let b10 := m10 % 2; let b11 := m10 / 2 % 2
  match k with
  |  0 => b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 + b8 * 256 + b9 * 512 + b10 * 1024 + b11 * 2048
  |  1 => b0 + b2 * 2 + b1 * 4 + b3 * 8 + b5 * 16 + b4 * 32 + b9 * 64 + b10 * 128 + b11 * 256 + b6 * 512 + b7 * 1024 + b8 * 2048
  |  2 => b1 + b0 * 2 + b2 * 4 + b6 * 8 + b7 * 16 + b8 * 32 + b3 * 64 + b4 * 128 + b5 * 256 + b9 * 512 + b11 * 1024 + b10 * 2048
  |  3 => b2 + b0 * 2 + b1 * 4 + b9 * 8 + b10 * 16 + b11 * 32 + b3 * 64 + b5 * 128 + b4 * 256 + b6 * 512 + b8 * 1024 + b7 * 2048
  |  4 => b1 + b2 * 2 + b0 * 4 + b6 * 8 + b8 * 16 + b7 * 32 + b9 * 64 + b11 * 128 + b10 * 256 + b3 * 512 + b4 * 1024 + b5 * 2048
  |  5 => b2 + b1 * 2 + b0 * 4 + b9 * 8 + b11 * 16 + b10 * 32 + b6 * 64 + b8 * 128 + b7 * 256 + b3 * 512 + b5 * 1024 + b4 * 2048
  |  6 => b3 + b4 * 2 + b5 * 4 + b0 * 8 + b1 * 16 + b2 * 32 + b7 * 64 + b6 * 128 + b8 * 256 + b10 * 512 + b9 * 1024 + b11 * 2048
  |  7 => b3 + b5 * 2 + b4 * 4 + b0 * 8 + b2 * 16 + b1 * 32 + b10 * 64 + b9 * 128 + b11 * 256 + b7 * 512 + b6 * 1024 + b8 * 2048
  |  8 => b6 + b7 * 2 + b8 * 4 + b1 * 8 + b0 * 16 + b2 * 32 + b4 * 64 + b3 * 128 + b5 * 256 + b11 * 512 + b9 * 1024 + b10 * 2048
  |  9 => b9 + b10 * 2 + b11 * 4 + b2 * 8 + b0 * 16 + b1 * 32 + b5 * 64 + b3 * 128 + b4 * 256 + b8 * 512 + b6 * 1024 + b7 * 2048
  | 10 => b6 + b8 * 2 + b7 * 4 + b1 * 8 + b2 * 16 + b0 * 32 + b11 * 64 + b9 * 128 + b10 * 256 + b4 * 512 + b3 * 1024 + b5 * 2048
  | 11 => b9 + b11 * 2 + b10 * 4 + b2 * 8 + b1 * 16 + b0 * 32 + b8 * 64 + b6 * 128 + b7 * 256 + b5 * 512 + b3 * 1024 + b4 * 2048
  | 12 => b4 + b3 * 2 + b5 * 4 + b7 * 8 + b6 * 16 + b8 * 32 + b0 * 64 + b1 * 128 + b2 * 256 + b10 * 512 + b11 * 1024 + b9 * 2048
  | 13 => b5 + b3 * 2 + b4 * 4 + b10 * 8 + b9 * 16 + b11 * 32 + b0 * 64 + b2 * 128 + b1 * 256 + b7 * 512 + b8 * 1024 + b6 * 2048
  | 14 => b7 + b6 * 2 + b8 * 4 + b4 * 8 + b3 * 16 + b5 * 32 + b1 * 64 + b0 * 128 + b2 * 256 + b11 * 512 + b10 * 1024 + b9 * 2048
  | 15 => b10 + b9 * 2 + b11 * 4 + b5 * 8 + b3 * 16 + b4 * 32 + b2 * 64 + b0 * 128 + b1 * 256 + b8 * 512 + b7 * 1024 + b6 * 2048
  | 16 => b8 + b6 * 2 + b7 * 4 + b11 * 8 + b9 * 16 + b10 * 32 + b1 * 64 + b2 * 128 + b0 * 256 + b4 * 512 + b5 * 1024 + b3 * 2048
  | 17 => b11 + b9 * 2 + b10 * 4 + b8 * 8 + b6 * 16 + b7 * 32 + b2 * 64 + b1 * 128 + b0 * 256 + b5 * 512 + b4 * 1024 + b3 * 2048
  | 18 => b4 + b5 * 2 + b3 * 4 + b7 * 8 + b8 * 16 + b6 * 32 + b10 * 64 + b11 * 128 + b9 * 256 + b0 * 512 + b1 * 1024 + b2 * 2048
  | 19 => b5 + b4 * 2 + b3 * 4 + b10 * 8 + b11 * 16 + b9 * 32 + b7 * 64 + b8 * 128 + b6 * 256 + b0 * 512 + b2 * 1024 + b1 * 2048
  | 20 => b7 + b8 * 2 + b6 * 4 + b4 * 8 + b5 * 16 + b3 * 32 + b11 * 64 + b10 * 128 + b9 * 256 + b1 * 512 + b0 * 1024 + b2 * 2048
  | 21 => b10 + b11 * 2 + b9 * 4 + b5 * 8 + b4 * 16 + b3 * 32 + b8 * 64 + b7 * 128 + b6 * 256 + b2 * 512 + b0 * 1024 + b1 * 2048
  | 22 => b8 + b7 * 2 + b6 * 4 + b11 * 8 + b10 * 16 + b9 * 32 + b4 * 64 + b5 * 128 + b3 * 256 + b1 * 512 + b2 * 1024 + b0 * 2048
  |  _ => b11 + b10 * 2 + b9 * 4 + b8 * 8 + b7 * 16 + b6 * 32 + b5 * 64 + b4 * 128 + b3 * 256 + b2 * 512 + b1 * 1024 + b0 * 2048

def subMask (m₁ m₂ : ℕ) : Bool :=
  (List.finRange 12).all (fun i => !hasBit m₁ i || hasBit m₂ i)

def subMaskFast (m₁ m₂ : ℕ) : Bool :=
  let rec go : ℕ → ℕ → ℕ → Bool
    | 0, _, _ => true
    | n + 1, a, b => (!(a % 2 == 1) || (b % 2 == 1)) && go n (a / 2) (b / 2)
  go 12 m₁ m₂

def embedsMask (m₁ m₂ : Mask4) : Prop :=
  ∃ k : Fin 24, subMask (permMaskNat k m₁.val) m₂.val = true

def embedsMaskBool (m₁ m₂ : ℕ) : Bool :=
  (List.range 24).any (fun k => subMaskFast (permMaskFast k m₁) m₂)

theorem embedsMask_iff_bool (m₁ m₂ : Mask4) :
    embedsMask m₁ m₂ ↔ embedsMaskBool m₁.val m₂.val = true := by sorry

instance instDecidableEmbedsMask (m₁ m₂ : Mask4) : Decidable (embedsMask m₁ m₂) :=
  decidable_of_iff (embedsMaskBool m₁.val m₂.val = true) (embedsMask_iff_bool m₁ m₂).symm

def S1_mask  : Mask4 := ⟨511, of_decide_eq_true rfl⟩
def G2_mask  : Mask4 := ⟨2303, of_decide_eq_true rfl⟩
def G3_mask  : Mask4 := ⟨895, of_decide_eq_true rfl⟩
def G4_mask  : Mask4 := ⟨3295, of_decide_eq_true rfl⟩
def G5_mask  : Mask4 := ⟨1887, of_decide_eq_true rfl⟩
def G6_mask  : Mask4 := ⟨3511, of_decide_eq_true rfl⟩
def S10_mask : Mask4 := ⟨3455, of_decide_eq_true rfl⟩

def M1_mask  : Mask4 := ⟨1791, of_decide_eq_true rfl⟩
def M2_mask  : Mask4 := ⟨1407, of_decide_eq_true rfl⟩
def M3_mask  : Mask4 := ⟨2431, of_decide_eq_true rfl⟩
def M4_mask  : Mask4 := ⟨3423, of_decide_eq_true rfl⟩
def M5_mask  : Mask4 := ⟨3487, of_decide_eq_true rfl⟩

def min7Masks (i : Fin 7) : Mask4 :=
  match i.val with
  | 0 => S1_mask
  | 1 => G2_mask
  | 2 => G3_mask
  | 3 => G4_mask
  | 4 => G5_mask
  | 5 => G6_mask
  | _ => S10_mask

def max5Masks (j : Fin 5) : Mask4 :=
  match j.val with
  | 0 => M1_mask
  | 1 => M2_mask
  | 2 => M3_mask
  | 3 => M4_mask
  | _ => M5_mask

def S1_graph  : LooplessDigraph (Fin 4) := maskToDigraph S1_mask
def max5Graph (j : Fin 5) : LooplessDigraph (Fin 4) := maskToDigraph (max5Masks j)

def isAboveMin7 (c : Mask4) : Prop :=
  ∃ i : Fin 7, embedsMask (min7Masks i) c

def isBelowMax5 (c : Mask4) : Prop :=
  ∃ j : Fin 5, embedsMask c (max5Masks j)

instance instDecidableIsAboveMin7 (c : Mask4) : Decidable (isAboveMin7 c) :=
  inferInstanceAs (Decidable (∃ i : Fin 7, embedsMask (min7Masks i) c))

def avoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter isAboveMin7

def unavoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter (fun c => ¬ isAboveMin7 c)

end CensusDefs

-- Compared theorems (exact kernel signatures matching Solution.lean)
theorem r10_2_1_le8_unavoidable_uncond (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) := by sorry
theorem thm_nine_suffice :
    AvoidsDigraphInf S1_graph W_sigma ∧
    Avoidable2 S1_graph ∧
    (∃ m : Mask4, arcCount m.val = 9 ∧ Avoidable2 (maskToDigraph m)) ∧
    (∀ m : Mask4, arcCount m.val ≤ 8 → ¬ Avoidable2 (maskToDigraph m)) := by sorry
theorem min_avoidable_fragments_eq_9 :
    (∃ m : Mask4, arcCount m.val = 9 ∧ Avoidable2 (maskToDigraph m)) ∧
    (∀ m : Mask4, arcCount m.val ≤ 8 → ¬ Avoidable2 (maskToDigraph m)) := by sorry
theorem W_sigma_avoids_S1 : AvoidsDigraphInf S1_graph W_sigma := by sorry
theorem S1_avoidable2 : Avoidable2 S1_graph := by sorry
theorem lem_card_classes_complete :
    nonemptyClasses4.card = 217 ∧ allClasses4.card = 218 := by sorry
theorem card_classes_4 : nonemptyClasses4.card = 217 := by sorry
theorem card_all_classes_4 : allClasses4.card = 218 := by sorry
theorem lem_mask_dichotomy_complete (m : Mask4) :
    (isAboveMin7 m ∨ isBelowMax5 m) ∧ ¬ (isAboveMin7 m ∧ isBelowMax5 m) := by sorry
theorem mask4_dichotomy (m : Mask4) : isAboveMin7 m ∨ isBelowMax5 m := by sorry
theorem not_above_and_below (c : Mask4) : ¬ (isAboveMin7 c ∧ isBelowMax5 c) := by sorry
theorem lem_le8_unavoidable_complete {c : Mask4} (hc : c ∈ nonemptyClasses4)
    (h8 : arcCount c.val ≤ 8) :
    c ∈ unavoidableClasses4 ∧ isBelowMax5 c := by sorry
theorem all_le8_arcs_unavoidable {c : Mask4} (hc : c ∈ nonemptyClasses4) (h8 : arcCount c.val ≤ 8) :
    c ∈ unavoidableClasses4 := by sorry
theorem arcCount_ge_9_of_avoidable {c : Mask4} (hc : c ∈ avoidableClasses4) :
    9 ≤ arcCount c.val := by sorry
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
    AvoidsDigraphInf G W := by sorry
theorem five_maximal_unavoidable : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j) := by sorry
theorem M1_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M1_mask) := by sorry
theorem M2_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M2_mask) := by sorry
theorem M3_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M3_mask) := by sorry
theorem M4_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M4_mask) := by sorry
theorem M5_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M5_mask) := by sorry
theorem sigma_bifix_coding :
    IsPrefixCode fSigma ∧ IsSuffixCode fSigma ∧ Function.Injective (applyMorph fSigma) := by sorry
theorem fSigma_isPrefixCode : IsPrefixCode fSigma := by sorry
theorem fSigma_isSuffixCode : IsSuffixCode fSigma := by sorry
theorem applyMorph_fSigma_injective : Function.Injective (applyMorph fSigma) := by sorry
theorem avoidable2_of_hom {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) (hH : Avoidable2 H) : Avoidable2 G := by sorry
theorem avoidable2_of_emb {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphEmb H G) (hH : Avoidable2 H) : Avoidable2 G := by sorry
theorem min7_antichain : ∀ i j : Fin 7, i ≠ j → ¬ embedsMask (min7Masks i) (min7Masks j) := by sorry
theorem max5_antichain : ∀ i j : Fin 5, i ≠ j → ¬ embedsMask (max5Masks i) (max5Masks j) := by sorry
theorem no_min7_embeds_max5 : ∀ (i : Fin 7) (j : Fin 5), ¬ embedsMask (min7Masks i) (max5Masks j) := by sorry
theorem r10_2_1_le8_unavoidable
    (h_max5 : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j))
    (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) := by sorry

end XYXAvoid
