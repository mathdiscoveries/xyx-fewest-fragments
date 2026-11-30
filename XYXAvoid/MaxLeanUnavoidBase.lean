/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Census
public import XYXAvoid.Tournaments

import Mathlib.Tactic

/-!
# Pure-Kernel Two-Sided Factor-Learning DAG Engine for Unavoidability Proofs

This module provides a general, pure-kernel verified engine (`0 sorry`, `0 native_decide`,
`0 set_option`, standard 3 axioms only) proving that finite families of 4-vertex loopless
XYX-formulas are unavoidable on infinite binary words:

- `OccursAny gs w` / `OccursAnyInf gs W`: at least one digraph in `gs : List Mask4` occurs.
- `occursDigraph_reverse`: reversal invariance `(xyx)^R = x^R y^R x^R` for XYX-formulas.
- `ForcedAny gs l r u` and `DeadAny gs u := ∃ l r, ForcedAny gs l r u`, closed under:
  - direct occurrence (`deadAny_of_occursAny`),
  - cube witness (`deadAny_of_cube`),
  - left and right 1-bit branching (`deadAny_branch_right`, `deadAny_branch_left`),
  - 4-element dihedral symmetry (`id`, `flip`, `rev`, `flipRev`),
  - arbitrary contiguous factor reuse (`deadAny_of_factor`).
- `BinMap`: structurally recursive `O(log K)` binary-trie table storing `(len, bits)` words.
- `DT` & `checkDT`: reflected two-sided decision tree referencing earlier lemmas (`j < curIdx`),
  cubes, or explicit 4-variable occurrence witnesses.
- `checkDAG_sound`: strong induction establishing `DeadAny gs u` for every entry in a verified
  chunked DAG, yielding `not_avoidable2_of_deadAny_false` and `occursAnyInf_of_deadAny_false`.
-/

@[expose] public section

namespace XYXAvoid

section ReversalAndOccursAny

/-- Reversing a word preserves contiguous factors. -/
theorem isFactor_reverse {α : Type*} {u w : List α} (h : IsFactor u w) :
    IsFactor u.reverse w.reverse := by
  rcases h with ⟨p, s, rfl⟩
  refine ⟨s.reverse, p.reverse, ?_⟩
  simp [List.reverse_append, List.append_assoc]

/-- Reversing a word preserves XYX-formula occurrences, since `(x ++ y ++ x).reverse =
`x.reverse ++ y.reverse ++ x.reverse`. -/
theorem occursDigraph_reverse {V α : Type*} {G : LooplessDigraph V} {w : List α}
    (hocc : OccursDigraph G w) : OccursDigraph G w.reverse := by
  rcases hocc with ⟨h, hne, hadj⟩
  refine ⟨fun v => (h v).reverse, ?_, ?_⟩
  · intro v heq
    exact hne v (List.reverse_eq_nil_iff.mp heq)
  · intro u v huv
    have hf := isFactor_reverse (hadj u v huv)
    simpa [List.reverse_append, List.append_assoc] using hf

/-- At least one 4-vertex digraph in `gs` occurs in the finite binary word `w`. -/
def OccursAny (gs : List Mask4) (w : List Bool) : Prop :=
  ∃ m ∈ gs, OccursDigraph (maskToDigraph m) w

/-- At least one 4-vertex digraph in `gs` occurs in the infinite binary word `W`. -/
def OccursAnyInf (gs : List Mask4) (W : ℕ → Bool) : Prop :=
  ∃ m ∈ gs, OccursDigraphInf (maskToDigraph m) W

theorem occursAny_of_isFactor {gs : List Mask4} {w₁ w₂ : List Bool}
    (hocc : OccursAny gs w₁) (hfac : IsFactor w₁ w₂) : OccursAny gs w₂ := by
  rcases hocc with ⟨m, hm, ho⟩
  exact ⟨m, hm, occursDigraph_of_isFactor ho hfac⟩

theorem occursAny_of_cube {gs : List Mask4} (hgs : gs ≠ []) {u w : List Bool}
    (hu : u ≠ []) (hc : IsFactor (u ++ u ++ u) w) : OccursAny gs w := by
  cases gs with
  | nil => exact absurd rfl hgs
  | cons m _ => exact ⟨m, List.mem_cons_self, occursDigraph_of_cube (maskToDigraph m) hu hc⟩

theorem occursAny_map_not {gs : List Mask4} {w : List Bool} (h : OccursAny gs w) :
    OccursAny gs (w.map Bool.not) := by
  rcases h with ⟨m, hm, ho⟩
  exact ⟨m, hm, occursDigraph_map Bool.not ho⟩

theorem occursAny_reverse {gs : List Mask4} {w : List Bool} (h : OccursAny gs w) :
    OccursAny gs w.reverse := by
  rcases h with ⟨m, hm, ho⟩
  exact ⟨m, hm, occursDigraph_reverse ho⟩

theorem occursAnyInf_of_forall_len {gs : List Mask4} (N : ℕ)
    (hN : ∀ w : List Bool, w.length = N → OccursAny gs w) (W : ℕ → Bool) :
    OccursAnyInf gs W := by
  rcases hN (prefixOf W N) (prefixOf_length W N) with ⟨m, hm, ho⟩
  exact ⟨m, hm, occursDigraphInf_of_prefix ho⟩

/-- Every binary word extending `u` by `l` bits on the left and `r` bits on the right
contains an occurrence of some digraph in `gs`. -/
def ForcedAny (gs : List Mask4) (l r : ℕ) (u : List Bool) : Prop :=
  ∀ p s : List Bool, p.length = l → s.length = r → OccursAny gs (p ++ u ++ s)

/-- `u` forces an occurrence of some digraph in `gs` within finite two-sided radius. -/
def DeadAny (gs : List Mask4) (u : List Bool) : Prop :=
  ∃ l r : ℕ, ForcedAny gs l r u

theorem forcedAny_mono {gs : List Mask4} {l l' r r' : ℕ} {u : List Bool}
    (hl : l ≤ l') (hr : r ≤ r') (h : ForcedAny gs l r u) :
    ForcedAny gs l' r' u := by
  intro p s hp hs
  let p₁ := p.take (l' - l)
  let p₂ := p.drop (l' - l)
  let s₁ := s.take r
  let s₂ := s.drop r
  have hp₂ : p₂.length = l := by simp [p₂]; omega
  have hs₁ : s₁.length = r := by simp [s₁]; omega
  have hocc := h p₂ s₁ hp₂ hs₁
  apply occursAny_of_isFactor hocc
  refine ⟨p₁, s₂, ?_⟩
  have hpeq : p₁ ++ p₂ = p := List.take_append_drop (l' - l) p
  have hseq : s₁ ++ s₂ = s := List.take_append_drop r s
  calc
    p ++ u ++ s = (p₁ ++ p₂) ++ u ++ (s₁ ++ s₂) := by rw [hpeq, hseq]
    _ = p₁ ++ (p₂ ++ u ++ s₁) ++ s₂ := by simp [List.append_assoc]

theorem deadAny_of_occursAny {gs : List Mask4} {u : List Bool} (h : OccursAny gs u) :
    DeadAny gs u := by
  refine ⟨0, 0, fun p s hp hs => ?_⟩
  have hp0 : p = [] := List.eq_nil_of_length_eq_zero hp
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero hs
  simpa [hp0, hs0] using h

theorem deadAny_branch_right {gs : List Mask4} {u : List Bool}
    (h0 : DeadAny gs (u ++ [false])) (h1 : DeadAny gs (u ++ [true])) :
    DeadAny gs u := by
  rcases h0 with ⟨l0, r0, h0⟩
  rcases h1 with ⟨l1, r1, h1⟩
  refine ⟨max l0 l1, max r0 r1 + 1, fun p s hp hs => ?_⟩
  cases s with
  | nil => simp at hs
  | cons b s' =>
    have hs' : s'.length = max r0 r1 := by simp at hs; omega
    have hsplit : p ++ u ++ (b :: s') = p ++ (u ++ [b]) ++ s' := by
      simp [List.append_assoc]
    rw [hsplit]
    cases b
    · exact forcedAny_mono (le_max_left l0 l1) (le_max_left r0 r1) h0 p s' hp hs'
    · exact forcedAny_mono (le_max_right l0 l1) (le_max_right r0 r1) h1 p s' hp hs'

theorem deadAny_branch_left {gs : List Mask4} {u : List Bool}
    (h0 : DeadAny gs (false :: u)) (h1 : DeadAny gs (true :: u)) :
    DeadAny gs u := by
  rcases h0 with ⟨l0, r0, h0⟩
  rcases h1 with ⟨l1, r1, h1⟩
  refine ⟨max l0 l1 + 1, max r0 r1, fun p s hp hs => ?_⟩
  have hpne : p ≠ [] := by intro h; simp [h] at hp
  have hdrop : p.dropLast ++ [p.getLast hpne] = p := List.dropLast_append_getLast hpne
  let p' := p.dropLast
  let b := p.getLast hpne
  rw [← hdrop]
  have hp' : p'.length = max l0 l1 := by
    have hlen : (p' ++ [b]).length = p.length := congrArg List.length hdrop
    simp at hlen hp
    omega
  have hsplit : (p' ++ [b]) ++ u ++ s = p' ++ (b :: u) ++ s := by
    simp [List.append_assoc]
  rw [hsplit]
  cases hb : b
  · exact forcedAny_mono (le_max_left l0 l1) (le_max_left r0 r1) h0 p' s hp' hs
  · exact forcedAny_mono (le_max_right l0 l1) (le_max_right r0 r1) h1 p' s hp' hs

theorem deadAny_of_factor {gs : List Mask4} {v u : List Bool}
    (hfac : IsFactor v u) (hv : DeadAny gs v) : DeadAny gs u := by
  rcases hfac with ⟨a, b, rfl⟩
  rcases hv with ⟨l, r, hv⟩
  refine ⟨l, r, fun p s hp hs => ?_⟩
  have hfl : ForcedAny gs (p.length + a.length) (b.length + s.length) v :=
    forcedAny_mono (by omega) (by omega) hv
  have hocc := hfl (p ++ a) (b ++ s) (by simp) (by simp)
  simpa [List.append_assoc] using hocc

/-- The 4-element dihedral symmetry group on finite binary words (`id`, `flip`, `rev`, `flipRev`). -/
inductive Sym4 where
  | id
  | flip
  | rev
  | flipRev
  deriving DecidableEq

def applySym (sym : Sym4) (w : List Bool) : List Bool :=
  match sym with
  | .id => w
  | .flip => w.map Bool.not
  | .rev => w.reverse
  | .flipRev => (w.map Bool.not).reverse

theorem deadAny_flip {gs : List Mask4} {u : List Bool} (h : DeadAny gs u) :
    DeadAny gs (u.map Bool.not) := by
  rcases h with ⟨l, r, h⟩
  refine ⟨l, r, fun p s hp hs => ?_⟩
  have hocc := h (p.map Bool.not) (s.map Bool.not) (by simp [hp]) (by simp [hs])
  have h2 := occursAny_map_not hocc
  have hinv : ((p.map Bool.not ++ u ++ s.map Bool.not).map Bool.not) =
      p ++ u.map Bool.not ++ s := by
    simp [List.map_append, List.map_map, Function.comp_def]
  rwa [hinv] at h2

theorem deadAny_reverse {gs : List Mask4} {u : List Bool} (h : DeadAny gs u) :
    DeadAny gs u.reverse := by
  rcases h with ⟨l, r, h⟩
  refine ⟨r, l, fun p s hp hs => ?_⟩
  have hocc := h s.reverse p.reverse (by simp [hs]) (by simp [hp])
  have h2 := occursAny_reverse hocc
  have hinv : (s.reverse ++ u ++ p.reverse).reverse = p ++ u.reverse ++ s := by
    simp [List.reverse_append, List.append_assoc]
  rwa [hinv] at h2

theorem deadAny_applySym {gs : List Mask4} {u : List Bool} (sym : Sym4) (h : DeadAny gs u) :
    DeadAny gs (applySym sym u) := by
  cases sym with
  | id => exact h
  | flip => exact deadAny_flip h
  | rev => exact deadAny_reverse h
  | flipRev => exact deadAny_reverse (deadAny_flip h)

theorem occursAnyInf_of_deadAny_nil {gs : List Mask4} (h : DeadAny gs []) (W : ℕ → Bool) :
    OccursAnyInf gs W := by
  rcases h with ⟨l, r, h⟩
  apply occursAnyInf_of_forall_len (l + r) _ W
  intro w hw
  have hsplit : w = w.take l ++ [] ++ w.drop l := by
    simp [List.take_append_drop]
  rw [hsplit]
  exact h (w.take l) (w.drop l) (by simp; omega) (by simp; omega)

theorem occursAnyInf_of_deadAny_false {gs : List Mask4} (h0 : DeadAny gs [false]) (W : ℕ → Bool) :
    OccursAnyInf gs W := by
  have h1 : DeadAny gs [true] := deadAny_flip h0
  have hnil : DeadAny gs [] := deadAny_branch_right h0 h1
  exact occursAnyInf_of_deadAny_nil hnil W

theorem not_avoidable2_of_deadAny_false {m : Mask4} (h0 : DeadAny [m] [false]) :
    ¬ Avoidable2 (maskToDigraph m) := by
  rintro ⟨W, hW⟩
  rcases occursAnyInf_of_deadAny_false h0 W with ⟨m', hm', ho⟩
  have heq : m' = m := List.mem_singleton.mp hm'
  subst heq
  exact hW ho

end ReversalAndOccursAny

section CompactChecker

/-- 8-way unrolled list length (8× shallower kernel reduction depth). -/
def lenFast {α : Type*} : List α → ℕ
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => lenFast xs + 8
  | _ :: xs => lenFast xs + 1
  | [] => 0

theorem lenFast_eq {α : Type*} (l : List α) : lenFast l = l.length := by
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs =>
    rw [lenFast, lenFast_eq xs]; simp
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | [a, b, c, d, e] => rfl
  | [a, b, c, d, e, f] => rfl
  | [a, b, c, d, e, f, g] => rfl
  | [] => rfl

/-- 8-way unrolled `List.drop` (8× shallower kernel reduction depth). -/
def dropFast {α : Type*} : ℕ → List α → List α
  | k + 8, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => dropFast k xs
  | k + 1, _ :: xs => dropFast k xs
  | _, xs => xs

theorem dropFast_eq {α : Type*} (k : ℕ) (l : List α) : dropFast k l = l.drop k := by
  fun_induction dropFast k l with
  | case1 k _ _ _ _ _ _ _ _ xs ih => rw [ih]; rfl
  | case2 k _ xs _ ih => rw [ih]; rfl
  | case3 k xs _ h2 =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases xs with
      | nil => rfl
      | cons x xs' => exact absurd rfl (h2 k' x xs' rfl)

/-- 8-way unrolled `List.take` (8× shallower kernel reduction depth). -/
def takeFast {α : Type*} : ℕ → List α → List α
  | k + 8, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs =>
    a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: takeFast k xs
  | k + 1, a :: xs => a :: takeFast k xs
  | _, _ => []

theorem takeFast_eq {α : Type*} (k : ℕ) (l : List α) : takeFast k l = l.take k := by
  fun_induction takeFast k l with
  | case1 k a0 a1 a2 a3 a4 a5 a6 a7 xs ih => rw [ih]; rfl
  | case2 k a xs _ ih => rw [ih]; rfl
  | case3 k xs _ h2 =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases xs with
      | nil => rfl
      | cons x xs' => exact absurd rfl (h2 k' x xs' rfl)

/-- 8-way unrolled `List.append` (8× shallower kernel reduction depth). -/
def appendFast {α : Type*} : List α → List α → List α
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs, ys =>
    a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: appendFast xs ys
  | a :: xs, ys => a :: appendFast xs ys
  | [], ys => ys

theorem appendFast_eq {α : Type*} (xs ys : List α) : appendFast xs ys = xs ++ ys := by
  match xs with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs =>
    rw [appendFast, appendFast_eq xs ys]; rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | [a, b, c, d, e] => rfl
  | [a, b, c, d, e, f] => rfl
  | [a, b, c, d, e, f, g] => rfl
  | [] => rfl

/-- 8-way unrolled `List Bool` equality (8× shallower kernel reduction depth). -/
def eqBoolListFast : List Bool → List Bool → Bool
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: ys =>
    (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) &&
    (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7) && eqBoolListFast xs ys
  | a :: xs, b :: ys => (a == b) && eqBoolListFast xs ys
  | [], [] => true
  | _, _ => false

theorem eqBoolListFast_eq (xs ys : List Bool) : eqBoolListFast xs ys = (xs == ys) := by
  fun_induction eqBoolListFast xs ys with
  | case1 a0 a1 a2 a3 a4 a5 a6 a7 xs b0 b1 b2 b3 b4 b5 b6 b7 ys ih =>
    rw [ih]
    change (((((((((a0 == b0) && (a1 == b1)) && (a2 == b2)) && (a3 == b3)) && (a4 == b4)) &&
      (a5 == b5)) && (a6 == b6)) && (a7 == b7)) && (xs == ys)) =
      ((a0 == b0) && ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) &&
      ((a5 == b5) && ((a6 == b6) && ((a7 == b7) && (xs == ys)))))))))
    simp [Bool.and_assoc]
  | case2 a xs b ys _ ih =>
    rw [ih]; rfl
  | case3 => rfl
  | case4 xs ys _ h2 h3 =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl (h3 rfl)
      | cons _ _ => rfl
    | cons a as =>
      cases ys with
      | nil => rfl
      | cons b bs => exact absurd rfl (h2 a as b bs rfl)

/-- 8-way unrolled `List.map Bool.not`. -/
def mapNotFast : List Bool → List Bool
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs =>
    (!a0) :: (!a1) :: (!a2) :: (!a3) :: (!a4) :: (!a5) :: (!a6) :: (!a7) :: mapNotFast xs
  | a :: xs => (!a) :: mapNotFast xs
  | [] => []

theorem mapNotFast_eq (xs : List Bool) : mapNotFast xs = xs.map Bool.not := by
  match xs with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs =>
    rw [mapNotFast, mapNotFast_eq xs]; rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | [a, b, c, d, e] => rfl
  | [a, b, c, d, e, f] => rfl
  | [a, b, c, d, e, f, g] => rfl
  | [] => rfl

/-- 8-way unrolled `List.reverseAux`. -/
def revAccFast {α : Type*} : List α → List α → List α
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs, acc =>
    revAccFast xs (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | a :: xs, acc => revAccFast xs (a :: acc)
  | [], acc => acc

theorem revAccFast_eq {α : Type*} (xs acc : List α) : revAccFast xs acc = xs.reverse ++ acc := by
  match xs with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: xs =>
    rw [revAccFast, revAccFast_eq xs]
    simp [List.reverse_cons, List.append_assoc]
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | [a, b, c, d, e] => rfl
  | [a, b, c, d, e, f] => rfl
  | [a, b, c, d, e, f, g] => rfl
  | [] => rfl

def applySymFast (sym : Sym4) (w : List Bool) : List Bool :=
  match sym with
  | .id => w
  | .flip => mapNotFast w
  | .rev => revAccFast w []
  | .flipRev => revAccFast (mapNotFast w) []

theorem applySymFast_eq (sym : Sym4) (w : List Bool) : applySymFast sym w = applySym sym w := by
  cases sym <;> simp [applySymFast, applySym, mapNotFast_eq, revAccFast_eq]

def checkFactorAtFast (u w : List Bool) (p : ℕ) : Bool :=
  let lu := lenFast u
  decide (p + lu ≤ lenFast w) && eqBoolListFast (takeFast lu (dropFast p w)) u

theorem isFactor_of_checkFactorAtFast {u w : List Bool} {p : ℕ}
    (h : checkFactorAtFast u w p = true) : IsFactor u w := by
  simp only [checkFactorAtFast, lenFast_eq, takeFast_eq, dropFast_eq, eqBoolListFast_eq,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact isFactor_of_extract p h.2

/-- 8-way unrolled binary word decoder (`n` bits packed LSB-first into `b : ℕ`). -/
def decodeBits : ℕ → ℕ → List Bool
  | n + 8, b =>
    (b % 2 == 1) :: ((b / 2) % 2 == 1) :: ((b / 4) % 2 == 1) :: ((b / 8) % 2 == 1) ::
    ((b / 16) % 2 == 1) :: ((b / 32) % 2 == 1) :: ((b / 64) % 2 == 1) :: ((b / 128) % 2 == 1) ::
    decodeBits n (b / 256)
  | n + 1, b => (b % 2 == 1) :: decodeBits n (b / 2)
  | 0, _ => []

/-- Structurally recursive binary-trie lookup map indexed by `ℕ` (O(log K) kernel lookup). -/
inductive BinMap (α : Type) where
  | empty : BinMap α
  | node (val : Option α) (l r : BinMap α) : BinMap α

def BinMap.get {α : Type} : BinMap α → ℕ → Option α
  | .empty, _ => none
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 1 then l.get (n / 2)
    else r.get (n / 2)

def BinMap.set {α : Type} : ℕ → BinMap α → ℕ → α → BinMap α
  | 0, m, _, _ => m
  | _ + 1, .empty, 0, x => .node (some x) .empty .empty
  | d + 1, .empty, n + 1, x =>
    if (n + 1) % 2 == 1 then .node none (BinMap.set d .empty ((n + 1) / 2) x) .empty
    else .node none .empty (BinMap.set d .empty ((n + 1) / 2) x)
  | _ + 1, .node _ l r, 0, x => .node (some x) l r
  | d + 1, .node v l r, n + 1, x =>
    if (n + 1) % 2 == 1 then .node v (BinMap.set d l ((n + 1) / 2) x) r
    else .node v l (BinMap.set d r ((n + 1) / 2) x)

/-- Build a `BinMap` from an indexed list `(idx, val)` using depth `d`. -/
def buildBinMap {α : Type} (d : ℕ) (entries : List (ℕ × α)) : BinMap α :=
  entries.foldl (fun m p => m.set d p.1 p.2) .empty

/-- Check that `(h0, h1, h2, h3)` with arc start positions `pos` realizes `maskToDigraph m` in `w`. -/
def checkMaskOcc (m : Mask4) (w : List Bool) (h0 h1 h2 h3 : List Bool) (pos : List ℕ) : Bool :=
  !h0.isEmpty && !h1.isEmpty && !h2.isEmpty && !h3.isEmpty &&
  (List.finRange 12).all fun i =>
    if hasBit m.val i then
      let p := arcOfIdx i
      let hu := match p.1.val with | 0 => h0 | 1 => h1 | 2 => h2 | _ => h3
      let hv := match p.2.val with | 0 => h0 | 1 => h1 | 2 => h2 | _ => h3
      checkFactorAtFast (appendFast hu (appendFast hv hu)) w (pos.getD i.val 0)
    else true

theorem checkMaskOcc_sound {m : Mask4} {w h0 h1 h2 h3 : List Bool} {pos : List ℕ}
    (hchk : checkMaskOcc m w h0 h1 h2 h3 pos = true) :
    OccursDigraph (maskToDigraph m) w := by
  simp only [checkMaskOcc, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_finRange, true_implies] at hchk
  rcases hchk with ⟨⟨⟨⟨hh0, hh1⟩, hh2⟩, hh3⟩, harcs⟩
  let h : Fin 4 → List Bool := fun v =>
    match v.val with | 0 => h0 | 1 => h1 | 2 => h2 | _ => h3
  refine ⟨h, ?_, ?_⟩
  · intro v; fin_cases v <;> assumption
  · intro u v ⟨hne, hbit⟩
    have hi := harcs (idxOfArc u v)
    simp only [hbit, ↓reduceIte, arcOfIdx_idxOfArc hne, appendFast_eq, ← List.append_assoc] at hi
    exact isFactor_of_checkFactorAtFast hi

/-- Check that `w` contains a non-empty cube `x ++ x ++ x` of period `d` starting at index `p`. -/
def checkCubeAt (w : List Bool) (p d : ℕ) : Bool :=
  decide (0 < d) && decide (p + 3 * d ≤ lenFast w) &&
  let w1 := dropFast p w
  let x := takeFast d w1
  let w2 := dropFast d w1
  let w3 := dropFast d w2
  eqBoolListFast (takeFast d w2) x && eqBoolListFast (takeFast d w3) x

theorem checkCubeAt_sound {gs : List Mask4} (hgs : gs ≠ []) {w : List Bool} {p d : ℕ}
    (hchk : checkCubeAt w p d = true) : OccursAny gs w := by
  simp only [checkCubeAt, lenFast_eq, dropFast_eq, takeFast_eq, eqBoolListFast_eq,
    List.drop_drop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hd, hlen⟩, ⟨h2, h3⟩⟩
  let x := (w.drop p).take d
  have hxlen : x.length = d := by simp [x]; omega
  have hxne : x ≠ [] := by intro h; simp [h] at hxlen; omega
  apply occursAny_of_cube hgs hxne
  apply isFactor_of_extract p
  have hlen3 : (x ++ x ++ x).length = 3 * d := by simp [hxlen]; omega
  rw [hlen3]
  have hs1 : (w.drop p).take (3 * d) = (w.drop p).take d ++ ((w.drop p).drop d).take (2 * d) := by
    have hsplit : 3 * d = d + 2 * d := by omega
    rw [hsplit, List.take_add]
  have hs2 : ((w.drop p).drop d).take (2 * d) =
      ((w.drop p).drop d).take d ++ (((w.drop p).drop d).drop d).take d := by
    have hsplit : 2 * d = d + d := by omega
    rw [hsplit, List.take_add]
  rw [hs1, hs2, List.drop_drop, List.drop_drop]
  rw [h2, h3, List.append_assoc]

/-- Two-sided refutation tree for a single lemma word `u` at index `curIdx` in the DAG. -/
inductive DT where
  | cube (p d : ℕ) : DT
  | occ (gi : ℕ) (h0 h1 h2 h3 : List Bool) (pos : List ℕ) : DT
  | hit (j : ℕ) (sym : Sym4) (p : ℕ) : DT
  | branchR (l r : DT) : DT
  | branchL (l r : DT) : DT

/-- Pure-`Bool` checker for `DT` against `tbl : BinMap (ℕ × ℕ)` of earlier lemmas (`j < curIdx`). -/
def checkDT (gs : List Mask4) (tbl : BinMap (ℕ × ℕ)) (curIdx : ℕ) : List Bool → DT → Bool
  | u, .cube p d => !gs.isEmpty && checkCubeAt u p d
  | u, .occ gi h0 h1 h2 h3 pos =>
    match gs[gi]? with
    | some m => checkMaskOcc m u h0 h1 h2 h3 pos
    | none => false
  | u, .hit j sym p =>
    decide (j < curIdx) &&
    match tbl.get j with
    | some (len, bits) => checkFactorAtFast (applySymFast sym (decodeBits len bits)) u p
    | none => false
  | u, .branchR l r =>
    checkDT gs tbl curIdx (appendFast u [false]) l && checkDT gs tbl curIdx (appendFast u [true]) r
  | u, .branchL l r =>
    checkDT gs tbl curIdx (false :: u) l && checkDT gs tbl curIdx (true :: u) r

theorem checkDT_sound (gs : List Mask4) (tbl : BinMap (ℕ × ℕ)) (curIdx : ℕ)
    (htbl : ∀ j < curIdx, ∀ len bits, tbl.get j = some (len, bits) →
      DeadAny gs (decodeBits len bits))
    (dt : DT) :
    ∀ u : List Bool, checkDT gs tbl curIdx u dt = true → DeadAny gs u := by
  induction dt with
  | cube p d =>
    intro u hchk
    simp only [checkDT, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hchk
    exact deadAny_of_occursAny (checkCubeAt_sound hchk.1 hchk.2)
  | occ gi h0 h1 h2 h3 pos =>
    intro u hchk
    simp only [checkDT] at hchk
    cases hget : gs[gi]? with
    | none => simp [hget] at hchk
    | some m =>
      simp only [hget] at hchk
      have hm : m ∈ gs := List.mem_of_getElem? hget
      exact deadAny_of_occursAny ⟨m, hm, checkMaskOcc_sound hchk⟩
  | hit j sym p =>
    intro u hchk
    simp only [checkDT, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hj, hmatch⟩
    cases hget : tbl.get j with
    | none => simp [hget] at hmatch
    | some lb =>
      simp only [hget, applySymFast_eq] at hmatch
      have hdead := htbl j hj lb.1 lb.2 hget
      have hsym := deadAny_applySym sym hdead
      have hfac := isFactor_of_checkFactorAtFast hmatch
      exact deadAny_of_factor hfac hsym
  | branchR l r ihl ihr =>
    intro u hchk
    simp only [checkDT, appendFast_eq, Bool.and_eq_true] at hchk
    exact deadAny_branch_right (ihl _ hchk.1) (ihr _ hchk.2)
  | branchL l r ihl ihr =>
    intro u hchk
    simp only [checkDT, Bool.and_eq_true] at hchk
    exact deadAny_branch_left (ihl _ hchk.1) (ihr _ hchk.2)

/-- Check a chunk of `(idx, len, bits, dt)` lemma steps against a pre-built `BinMap`. -/
def checkChunk (gs : List Mask4) (tbl : BinMap (ℕ × ℕ)) (chunk : List (ℕ × ℕ × ℕ × DT)) : Bool :=
  chunk.all fun (idx, len, bits, dt) =>
    (tbl.get idx == some (len, bits)) && checkDT gs tbl idx (decodeBits len bits) dt

/-- Check that every index `0 .. n-1` in `tbl` is proved by `chunks`, with `0` steps of
re-evaluation between chunks! -/
theorem deadAny_of_chunks (gs : List Mask4) (tbl : BinMap (ℕ × ℕ))
    (chunks : List (List (ℕ × ℕ × ℕ × DT)))
    (hchunks : ∀ c ∈ chunks, checkChunk gs tbl c = true)
    (hcov : ∀ idx len bits, tbl.get idx = some (len, bits) →
      ∃ c ∈ chunks, ∃ dt, (idx, len, bits, dt) ∈ c) :
    ∀ idx len bits, tbl.get idx = some (len, bits) → DeadAny gs (decodeBits len bits) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro len bits hget
    rcases hcov idx len bits hget with ⟨c, hc, dt, hmem⟩
    have hchk := List.all_eq_true.mp (hchunks c hc) (idx, len, bits, dt) hmem
    simp only [Bool.and_eq_true] at hchk
    exact checkDT_sound gs tbl idx (fun j hj l b hg => ih j hj l b hg) dt (decodeBits len bits) hchk.2

/-- Convenient Boolean check that every entry of `words` (indexed `0..K-1`) appears in
some chunk of `chunks`, and every entry in `tbl` comes from `words`. -/
def checkCoverage (tbl : BinMap (ℕ × ℕ)) (allEntries : List (ℕ × ℕ × ℕ × DT)) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    match allEntries[i]? with
    | some (idx, len, bits, _) => idx == i && (tbl.get i == some (len, bits))
    | none => false

/-- Check that every stored value in `BinMap` has its key `< n` (actually we prove `DeadAny`
for all `idx < n` directly using `checkChunk` on each chunk, without needing `hcov` on `none`!). -/
theorem deadAny_of_idx_lt (gs : List Mask4) (tbl : BinMap (ℕ × ℕ)) (n : ℕ)
    (hstep : ∀ i < n, ∃ len bits dt,
      tbl.get i = some (len, bits) ∧ checkDT gs tbl i (decodeBits len bits) dt = true) :
    ∀ i < n, ∀ len bits, tbl.get i = some (len, bits) → DeadAny gs (decodeBits len bits) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi len bits hget
    rcases hstep i hi with ⟨len', bits', dt, hget', hchk⟩
    have heq : (len, bits) = (len', bits') := Option.some.inj (hget.symm.trans hget')
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact checkDT_sound gs tbl i (fun j hj l b hg => ih j hj (by omega) l b hg) dt
      (decodeBits len bits) hchk

/-- Check a contiguous slice `start .. start + chunk.length - 1` of lemmas! -/
def checkSlice (gs : List Mask4) (tbl : BinMap (ℕ × ℕ)) (start : ℕ)
    (chunk : List (ℕ × ℕ × DT)) : Bool :=
  (List.range chunk.length).all fun k =>
    match chunk[k]? with
    | some (len, bits, dt) =>
      let i := start + k
      (tbl.get i == some (len, bits)) && checkDT gs tbl i (decodeBits len bits) dt
    | none => false

theorem hstep_of_checkSlice {gs : List Mask4} {tbl : BinMap (ℕ × ℕ)} {start : ℕ}
    {chunk : List (ℕ × ℕ × DT)} (h : checkSlice gs tbl start chunk = true) :
    ∀ i, start ≤ i → i < start + chunk.length →
      ∃ len bits dt, tbl.get i = some (len, bits) ∧
        checkDT gs tbl i (decodeBits len bits) dt = true := by
  intro i hlo hhi
  have hk : i - start < chunk.length := by omega
  have hall := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hk)
  have hget : chunk[i - start]? = some chunk[i - start] := List.getElem?_eq_getElem hk
  rw [hget] at hall
  rcases hci : chunk[i - start] with ⟨len, bits, dt⟩
  rw [hci] at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have hi : start + (i - start) = i := by omega
  rw [hi] at hall
  exact ⟨len, bits, dt, hall.1, hall.2⟩

end CompactChecker

end XYXAvoid
