/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase
public import XYXAvoid.Descent

import Mathlib.Tactic

/-!
# Pure-Kernel Simultaneous-Freeze & Half-Variable-Desub Descent Engine for `W_sigma`

This module formalizes the binary bifix endomorphism `fSigma : Bool → List Bool`
(`0 ↦ 001011`, `1 ↦ 0011001`) and its fixed point `W_sigma = fSigma^ω(0)`, together with a
pure-kernel verified descent checker (`0 sorry`, `0 native_decide`, `0 set_option`, standard
3 axioms only) discharging `AvoidsDigraphInf G W_sigma`:

1. **Bifix coding & expansion**: `fSigma_isPrefixCode`, `fSigma_isSuffixCode`,
   `applyMorph_fSigma_injective`, and `6 * w.length ≤ (applyMorph fSigma w).length`.
2. **Exact length-12 factor trie & recursive factor over-approximation (`inSigmaF`)**:
   - `isFactorInf_W_sigma_le12` via closure of `F_12` under `fSigma(F_3)`.
   - `fSigma_sync8`: synchronization of `fSigma` at window length `8` over ALL `Bool*`.
   - `isFactorInf_W_sigma_imp_inSigmaF`: every factor of `W_sigma` passes `inSigmaF`.
3. **Long-factor synchronization decomposition & weak outer covers**:
   - Every factor `X` of `W_sigma` of length `≥ 13` decomposes uniquely as
     `X = s ++ applyMorph fSigma X' ++ p` with `s ∈ sigmaPS`, `p ∈ sigmaPP`, `X' ≠ []`,
     `X'.length < X.length`, aligned with codeword boundaries in EVERY occurrence.
   - `weakLcovSigma` / `weakRcovSigma` sound over-approximation of outer letter context.
4. **Witnessed Prefix/Suffix-Trie Freeze + Half-Variable Desubstitution Checker**:
   - Lexicographic well-founded induction on `(stateMeasure st h, freeCount st)` in `ℕ × ℕ`,
     supporting unrestricted subsumption on strictly measure-decreasing moves (Short/Desub),
     free-count-decreasing subsumption on Long moves, early-long-dead `DesubTree` pruning,
     and single-fragment witnesses for dead branches.
-/

@[expose] public section

namespace XYXAvoid

section SigmaMorphism

/-- The R10-2-1 binary bifix morphism `σ : Bool → List Bool`:
`0 ↦ 001011`, `1 ↦ 0011001`. -/
def fSigma : Bool → List Bool
  | false => [false, false, true, false, true, true]
  | true => [false, false, true, true, false, false, true]

theorem fSigma_nonempty : ∀ a : Bool, fSigma a ≠ [] := by
  intro a; cases a <;> decide

theorem fSigma_prolongable : ∃ t : List Bool, fSigma false = false :: t ∧ t ≠ [] :=
  ⟨[false, true, false, true, true], rfl, by decide⟩

/-- The infinite binary fixed point `W_sigma = fSigma^ω(0)`. -/
def W_sigma : ℕ → Bool :=
  fixedPoint fSigma false fSigma_nonempty fSigma_prolongable

private theorem isFactorInf_of_isFactor {α : Type*} {u v : List α} {W : ℕ → α}
    (huv : IsFactor u v) (hv : IsFactorInf v W) : IsFactorInf u W := by
  rw [isFactorInf_iff_exists_prefix] at hv ⊢
  rcases hv with ⟨n, hn⟩
  exact ⟨n, isFactor_trans huv hn⟩

theorem fSigma_isPrefixCode : IsPrefixCode fSigma := by
  intro a b hab
  cases a <;> cases b
  all_goals first | exact absurd rfl hab | decide

theorem fSigma_isSuffixCode : IsSuffixCode fSigma := by
  intro a b hab
  cases a <;> cases b
  all_goals first | exact absurd rfl hab | decide

theorem applyMorph_fSigma_injective : Function.Injective (applyMorph fSigma) :=
  applyMorph_injective_of_prefixCode fSigma_isPrefixCode fSigma_nonempty

theorem fSigma_len_bounds (a : Bool) : 6 ≤ (fSigma a).length ∧ (fSigma a).length ≤ 7 := by
  cases a <;> decide

theorem applyMorph_fSigma_length_ge (w : List Bool) :
    6 * w.length ≤ (applyMorph fSigma w).length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha := (fSigma_len_bounds a).1
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    omega

theorem applyMorph_fSigma_length_le (w : List Bool) :
    (applyMorph fSigma w).length ≤ 7 * w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha := (fSigma_len_bounds a).2
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    omega

/-- Every finite factor of `W_sigma` is a factor of `iterMorph fSigma (n + 1) [false]`
for some `n`, hence of `applyMorph fSigma (iterMorph fSigma n [false])`. -/
theorem exists_iter_sigma_of_isFactorInf {u : List Bool} (h : IsFactorInf u W_sigma) :
    ∃ n : ℕ, IsFactor u (applyMorph fSigma (iterMorph fSigma n [false])) := by
  rcases isFactorInf_iff_exists_prefix.mp h with ⟨k, hk⟩
  have hlt : k ≤ (iterMorph fSigma (k + 1) [false]).length := by
    have h1 := lt_iterMorph_length fSigma false fSigma_nonempty fSigma_prolongable (k + 1)
    omega
  have hpref : prefixOf W_sigma k <+: iterMorph fSigma (k + 1) [false] := by
    unfold W_sigma
    rw [fixedPoint_prefix_take fSigma false fSigma_nonempty fSigma_prolongable (k + 1) k hlt]
    exact List.take_prefix k _
  exact ⟨k, isFactor_of_prefix hk hpref⟩

theorem isFactorInf_W_sigma_of_iter {u : List Bool} {n : ℕ}
    (h : IsFactor u (iterMorph fSigma n [false])) : IsFactorInf u W_sigma :=
  fixedPoint_isFactorInf_of_iter fSigma false fSigma_nonempty fSigma_prolongable h

end SigmaMorphism

section FactorTrieAndSync

/-- Prefix-closed binary trie storing finite binary words. -/
inductive BoolTrie where
  | empty : BoolTrie
  | node (ok : Bool) (l r : BoolTrie) : BoolTrie

def BoolTrie.mem : BoolTrie → List Bool → Bool
  | .empty, _ => false
  | .node ok _ _, [] => ok
  | .node _ l _, false :: xs => l.mem xs
  | .node _ _ r, true :: xs => r.mem xs

abbrev BE := BoolTrie.empty
abbrev BN := BoolTrie.node

/-- Exact trie of all `175` factors of `W_sigma` of length `≤ 12` (including `[]`). -/
def sigma12Trie : BoolTrie :=
  (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true (BN true BE (BN true BE BE)) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE BE) BE) BE)) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true BE BE))) (BN true (BN true (BN true BE BE) BE) BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE BE)) (BN true (BN true BE BE) BE))) BE) BE)) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE BE) (BN true BE BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true BE BE)) BE) BE)) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true BE BE) BE))) (BN true (BN true (BN true BE (BN true BE BE)) BE) BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true BE BE))) (BN true (BN true (BN true BE BE) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true BE BE)) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE BE) BE) BE)) BE) BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true (BN true BE BE) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true BE BE) BE)) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE BE)) (BN true (BN true BE BE) BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE BE) (BN true BE BE))) BE) BE)) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true (BN true BE BE) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true BE BE) BE)) BE) BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true (BN true BE (BN true BE (BN true (BN true BE BE) BE))) (BN true (BN true (BN true BE (BN true BE BE)) BE) BE))) (BN true BE (BN true (BN true (BN true BE (BN true BE (BN true BE BE))) BE) BE))) (BN true (BN true (BN true BE (BN true (BN true (BN true BE (BN true BE BE)) BE) BE)) BE) BE))) BE) BE)))

/-- Peel off codewords from the left and right of `w` around a factor `u` of `applyMorph f w`. -/
private theorem factor_of_applyMorph_tight {α β : Type*} (f : α → List β)
    {u : List β} {w : List α} (hfac : IsFactor u (applyMorph f w)) :
    ∃ v : List α, IsFactor v w ∧
      ∃ p s : List β, applyMorph f v = p ++ u ++ s ∧
        (∀ a rest, v = a :: rest → p.length < (f a).length) ∧
        (∀ init b, v = init ++ [b] → s.length < (f b).length) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases hfac with ⟨p, s, heq⟩
    cases w with
    | nil =>
      refine ⟨[], ⟨[], [], by simp⟩, p, s, heq, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro init b h; have := congrArg List.length h; simp at this
    | cons a rest =>
      by_cases hleft : (f a).length ≤ p.length
      · have hpref : f a ++ applyMorph f rest = p ++ (u ++ s) := by
          simpa [applyMorph_cons, List.append_assoc] using heq
        have hdrop : applyMorph f rest = p.drop (f a).length ++ u ++ s := by
          have := congrArg (List.drop (f a).length) hpref
          rw [List.drop_left, List.drop_append_of_le_length hleft] at this
          simpa [List.append_assoc] using this
        rcases ih rest.length (by simp at hn; omega) ⟨p.drop (f a).length, s, hdrop⟩ rfl with
          ⟨v, hv, p', s', heq', hl', hr'⟩
        rcases hv with ⟨wp, ws, rfl⟩
        exact ⟨v, ⟨a :: wp, ws, by simp⟩, p', s', heq', hl', hr'⟩
      · have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
        let init := (a :: rest).dropLast
        let b := (a :: rest).getLast hne
        have hsplit : a :: rest = init ++ [b] := (List.dropLast_append_getLast hne).symm
        by_cases hright : (f b).length ≤ s.length
        · have heq2 : applyMorph f init ++ f b = (p ++ u) ++ s := by
            have h1 : applyMorph f (a :: rest) = applyMorph f init ++ f b := by
              conv_lhs => rw [hsplit]
              rw [applyMorph_append, applyMorph_singleton]
            rw [← h1]; simpa [List.append_assoc] using heq
          have hlen_init : (applyMorph f init).length = p.length + u.length + (s.length - (f b).length) := by
            have hl := congrArg List.length heq2
            simp only [List.length_append] at hl
            omega
          have htake : applyMorph f init = p ++ u ++ s.take (s.length - (f b).length) := by
            have h1 := congrArg (List.take (applyMorph f init).length) heq2
            rw [List.take_left, hlen_init] at h1
            have hp1 : p.length + u.length + (s.length - (f b).length) =
                (p ++ u).length + (s.length - (f b).length) := by simp
            rw [hp1, List.take_append] at h1
            have hpu : (p ++ u).take ((p ++ u).length + (s.length - (f b).length)) = p ++ u :=
              List.take_of_length_le (by omega)
            have hsub : (p ++ u).length + (s.length - (f b).length) - (p ++ u).length = s.length - (f b).length := by omega
            rw [hpu, hsub] at h1
            simpa [List.append_assoc] using h1
          have hinit_lt : init.length < n := by
            have hl := congrArg List.length hsplit
            simp only [List.length_cons, List.length_append] at hl
            simp only [List.length_cons] at hn
            omega
          rcases ih init.length hinit_lt ⟨p, s.take (s.length - (f b).length), htake⟩ rfl with
            ⟨v, hv, p', s', heq', hl', hr'⟩
          rcases hv with ⟨wp, ws, hinit_eq⟩
          exact ⟨v, ⟨wp, ws ++ [b], by rw [hsplit, hinit_eq]; simp [List.append_assoc]⟩, p', s', heq', hl', hr'⟩
        · refine ⟨a :: rest, ⟨[], [], by simp⟩, p, s, heq, ?_, ?_⟩
          · intro a' rest' h
            have ha' : a' = a := (List.cons.inj h).1.symm
            subst ha'; omega
          · intro init' b' h
            have hb' : b' = b := by
              have h1 := congrArg (fun l => l.getLast?) h
              have h2 := congrArg (fun l => l.getLast?) hsplit
              rw [h1] at h2
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.some.injEq] at h2
              exact h2
            subst hb'; omega

/-- Any factor `u` of `applyMorph fSigma w` of length `≤ 12` lies inside `applyMorph fSigma v`
for some factor `v` of `w` of length `≤ 3`. -/
theorem factor_of_applyMorph_fSigma_le12 {u w : List Bool}
    (hu : u.length ≤ 12) (hfac : IsFactor u (applyMorph fSigma w)) :
    ∃ v : List Bool, IsFactor v w ∧ v.length ≤ 3 ∧ IsFactor u (applyMorph fSigma v) := by
  rcases factor_of_applyMorph_tight fSigma hfac with ⟨v, hv, p, s, heq, hleft, hright⟩
  refine ⟨v, hv, ?_, ⟨p, s, heq⟩⟩
  by_contra hgt
  push Not at hgt
  match v with
  | [] => simp at hgt
  | [_] => simp at hgt
  | [_, _] => simp at hgt
  | [_, _, _] => simp at hgt
  | a :: b :: c :: d :: rest =>
    have hne : (b :: c :: d :: rest) ≠ [] := List.cons_ne_nil _ _
    let mid := (b :: c :: d :: rest).dropLast
    let z := (b :: c :: d :: rest).getLast hne
    have hsp : b :: c :: d :: rest = mid ++ [z] := (List.dropLast_append_getLast hne).symm
    have hfull : a :: b :: c :: d :: rest = (a :: mid) ++ [z] := by
      simp [hsp]
    have hp := hleft a (b :: c :: d :: rest) rfl
    have hs := hright (a :: mid) z hfull
    have hmid_len : 2 ≤ mid.length := by
      have hl := congrArg List.length hsp
      simp at hl; omega
    have hmid_img := applyMorph_fSigma_length_ge mid
    have hlen_eq : (applyMorph fSigma (a :: b :: c :: d :: rest)).length =
        p.length + u.length + s.length := by
      rw [heq]; simp [Nat.add_assoc]
    have hlen_split : (applyMorph fSigma (a :: b :: c :: d :: rest)).length =
        (fSigma a).length + (applyMorph fSigma mid).length + (fSigma z).length := by
      rw [hfull, applyMorph_append, applyMorph_cons, applyMorph_singleton]
      simp [Nat.add_assoc]
    omega

/-- Check that every contiguous factor of `w` of length `≤ 12` lies in `sigma12Trie`. -/
def checkAllFactorsLe12 (w : List Bool) : Bool :=
  (List.range (w.length + 1)).all fun i =>
    (List.range 13).all fun k =>
      if i + k ≤ w.length then sigma12Trie.mem ((w.drop i).take k) else true

private theorem sigma12Trie_of_checkAllFactorsLe12 {w u : List Bool}
    (hchk : checkAllFactorsLe12 w = true) (hu : u.length ≤ 12) (hfac : IsFactor u w) :
    sigma12Trie.mem u = true := by
  rcases hfac with ⟨p, s, rfl⟩
  have hi : p.length < (p ++ u ++ s).length + 1 := by simp
  have hk : u.length < 13 := by omega
  have h1 := List.all_eq_true.mp hchk p.length (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 u.length (List.mem_range.mpr hk)
  have hle : p.length + u.length ≤ (p ++ u ++ s).length := by simp
  simp only [hle, ↓reduceIte] at h2
  have hext : ((p ++ u ++ s).drop p.length).take u.length = u := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  rwa [hext] at h2

private def allBoolWordsLe3 : List (List Bool) :=
  [ [], [false], [true],
    [false, false], [false, true], [true, false], [true, true],
    [false, false, false], [false, false, true], [false, true, false], [false, true, true],
    [true, false, false], [true, false, true], [true, true, false], [true, true, true] ]

private theorem mem_allBoolWordsLe3 {v : List Bool} (hv : v.length ≤ 3) :
    v ∈ allBoolWordsLe3 := by
  match v with
  | [] => decide
  | [a] => cases a <;> decide
  | [a, b] => cases a <;> cases b <;> decide
  | [a, b, c] => cases a <;> cases b <;> cases c <;> decide
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hv; omega

private theorem sigma12Trie_closed_fSigma :
    allBoolWordsLe3.all (fun v => !sigma12Trie.mem v || checkAllFactorsLe12 (applyMorph fSigma v)) = true :=
  rfl

private theorem sigma12Trie_iterMorph_fSigma (n : ℕ) :
    ∀ u : List Bool, u.length ≤ 12 → IsFactor u (iterMorph fSigma n [false]) →
      sigma12Trie.mem u = true := by
  induction n with
  | zero =>
    intro u _ hfac
    rcases hfac with ⟨p, s, heq⟩
    have hlen : p.length + u.length + s.length = 1 := by
      have := congrArg List.length heq
      simp only [iterMorph, List.length_singleton, List.length_append] at this
      omega
    cases u with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil =>
        cases p with
        | nil =>
          cases s with
          | nil =>
            simp only [iterMorph, List.nil_append, List.append_nil, List.cons.injEq] at heq
            rcases heq with ⟨rfl, _⟩; rfl
          | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons _ _ => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
    intro u hu hfac
    rw [iterMorph_succ] at hfac
    rcases factor_of_applyMorph_fSigma_le12 hu hfac with ⟨v, hv_fac, hv_len, hu_img⟩
    have hv_mem : sigma12Trie.mem v = true := ih v (by omega) hv_fac
    have hall := List.all_eq_true.mp sigma12Trie_closed_fSigma v (mem_allBoolWordsLe3 hv_len)
    simp only [hv_mem, Bool.not_true, Bool.false_or] at hall
    exact sigma12Trie_of_checkAllFactorsLe12 hall hu hu_img

/-- Every factor of `W_sigma` of length `≤ 12` belongs to `sigma12Trie`. -/
theorem isFactorInf_W_sigma_le12 {u : List Bool} (hu : u.length ≤ 12)
    (hfac : IsFactorInf u W_sigma) : sigma12Trie.mem u = true := by
  rcases exists_iter_sigma_of_isFactorInf hfac with ⟨n, hn⟩
  exact sigma12Trie_iterMorph_fSigma (n + 1) u hu hn

/-! ### Synchronization of `fSigma` at Window Length 8 -/

/-- Position `pos` is a codeword boundary of `applyMorph f w`. -/
def IsBoundary {α β : Type*} (f : α → List β) (w : List α) (pos : ℕ) : Prop :=
  ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ (applyMorph f w₁).length = pos

theorem boundary_prefix_unique {α β : Type*} {f : α → List β} (hne : ∀ a, f a ≠ [])
    {w w₁ w₂ w₁' w₂' : List α} (h1 : w = w₁ ++ w₂) (h2 : w = w₁' ++ w₂')
    (hlen : (applyMorph f w₁).length = (applyMorph f w₁').length) :
    w₁ = w₁' ∧ w₂ = w₂' := by
  have h12 : w₁ ++ w₂ = w₁' ++ w₂' := h1.symm.trans h2
  have hlen_eq : w₁.length = w₁'.length := by
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · have htake : w₁' = w₁ ++ (w₁'.drop w₁.length) := by
        have htk := congrArg (List.take w₁.length) h12
        rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
        have htd := (List.take_append_drop w₁.length w₁').symm
        rwa [← htk] at htd
      have hdne : w₁'.drop w₁.length ≠ [] := by
        intro he; have := congrArg List.length he; simp at this; omega
      have hpos : 0 < (applyMorph f (w₁'.drop w₁.length)).length :=
        List.length_pos_of_ne_nil (applyMorph_ne_nil f hne hdne)
      rw [htake, applyMorph_append, List.length_append] at hlen
      omega
    · have htake : w₁ = w₁' ++ (w₁.drop w₁'.length) := by
        have htk := congrArg (List.take w₁'.length) h12.symm
        rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
        have htd := (List.take_append_drop w₁'.length w₁).symm
        rwa [← htk] at htd
      have hdne : w₁.drop w₁'.length ≠ [] := by
        intro he; have := congrArg List.length he; simp at this; omega
      have hpos : 0 < (applyMorph f (w₁.drop w₁'.length)).length :=
        List.length_pos_of_ne_nil (applyMorph_ne_nil f hne hdne)
      rw [htake, applyMorph_append, List.length_append] at hlen
      omega
  have hw1 : w₁ = w₁' := by
    have := congrArg (List.take w₁.length) h12
    rw [List.take_left, hlen_eq, List.take_left] at this
    exact this
  subst hw1
  exact ⟨rfl, List.append_cancel_left h12⟩

theorem boundary_slice {α β : Type*} {f : α → List β} (hne : ∀ a, f a ≠ [])
    {w : List α} {pos₁ pos₂ : ℕ} (hle : pos₁ ≤ pos₂)
    (hb1 : IsBoundary f w pos₁) (hb2 : IsBoundary f w pos₂) :
    ∃ w₁ w_mid w₂ : List α, w = w₁ ++ w_mid ++ w₂ ∧
      (applyMorph f w₁).length = pos₁ ∧
      (applyMorph f (w₁ ++ w_mid)).length = pos₂ ∧
      applyMorph f w_mid = ((applyMorph f w).drop pos₁).take (pos₂ - pos₁) := by
  rcases hb1 with ⟨w₁, t₁, hw1, hl1⟩
  rcases hb2 with ⟨w₂, t₂, hw2, hl2⟩
  have h12 : w₁ ++ t₁ = w₂ ++ t₂ := hw1.symm.trans hw2
  have hwlen : w₁.length ≤ w₂.length := by
    by_contra hgt
    push Not at hgt
    have htake : w₁ = w₂ ++ (w₁.drop w₂.length) := by
      have htk := congrArg (List.take w₂.length) h12.symm
      rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
      have htd := (List.take_append_drop w₂.length w₁).symm
      rwa [← htk] at htd
    have hdne : w₁.drop w₂.length ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; omega
    have hpos : 0 < (applyMorph f (w₁.drop w₂.length)).length :=
      List.length_pos_of_ne_nil (applyMorph_ne_nil f hne hdne)
    rw [htake, applyMorph_append, List.length_append] at hl1
    omega
  have hpref : w₁ ++ w₂.drop w₁.length = w₂ := by
    have htk := congrArg (List.take w₁.length) h12
    rw [List.take_left, List.take_append_of_le_length hwlen] at htk
    have htd := List.take_append_drop w₁.length w₂
    rwa [← htk] at htd
  let w_mid := w₂.drop w₁.length
  refine ⟨w₁, w_mid, t₂, by rw [hw2, ← hpref], hl1, by rw [hpref, hl2], ?_⟩
  have hmid_len : (applyMorph f w_mid).length = pos₂ - pos₁ := by
    have h2 : (applyMorph f w₁).length + (applyMorph f w_mid).length = pos₂ := by
      rw [← List.length_append, ← applyMorph_append, hpref, hl2]
    omega
  have hdrop : (applyMorph f w).drop pos₁ = applyMorph f w_mid ++ applyMorph f t₂ := by
    rw [hw2, ← hpref, applyMorph_append, applyMorph_append, List.append_assoc, ← hl1, List.drop_left]
  rw [hdrop, ← hmid_len, List.take_left]

/-- Exact synchronizing cut map on all `19` length-8 factors of `fSigma(Bool*)`:
returns `(firstCut, lastCut)` with `firstCut ≤ 6`, `2 ≤ lastCut ≤ 8`. -/
def cut8 : List Bool → Option (ℕ × ℕ)
  | [false, false, true, false, false, true, false, true] => some (3, 3)
  | [false, false, true, false, false, true, true, false] => some (3, 3)
  | [false, false, true, false, true, true, false, false] => some (0, 6)
  | [false, false, true, true, false, false, true, false] => some (0, 7)
  | [false, true, false, false, true, false, true, true] => some (2, 8)
  | [false, true, false, false, true, true, false, false] => some (2, 2)
  | [false, true, false, true, true, false, false, true] => some (5, 5)
  | [false, true, true, false, false, true, false, false] => some (6, 6)
  | [false, true, true, false, false, true, false, true] => some (3, 3)
  | [false, true, true, false, false, true, true, false] => some (3, 3)
  | [true, false, false, true, false, false, true, false] => some (4, 4)
  | [true, false, false, true, false, false, true, true] => some (4, 4)
  | [true, false, false, true, false, true, true, false] => some (1, 7)
  | [true, false, false, true, true, false, false, true] => some (1, 8)
  | [true, false, true, true, false, false, true, false] => some (4, 4)
  | [true, false, true, true, false, false, true, true] => some (4, 4)
  | [true, true, false, false, true, false, false, true] => some (5, 5)
  | [true, true, false, false, true, false, true, true] => some (2, 8)
  | [true, true, false, false, true, true, false, false] => some (2, 2)
  | _ => none

/-- The 11 possible proper codeword suffixes `s` arising from `cut8` first cuts. -/
def sigmaPS : List (List Bool) :=
  [ [],
    [false, false, true],
    [false, true],
    [false, true, false, true, true],
    [false, true, true],
    [false, true, true, false, false, true],
    [true],
    [true, false, false, true],
    [true, false, true, true],
    [true, true],
    [true, true, false, false, true] ]

/-- The 9 possible proper codeword prefixes `p` arising from `cut8` last cuts. -/
def sigmaPP : List (List Bool) :=
  [ [],
    [false],
    [false, false],
    [false, false, true],
    [false, false, true, false],
    [false, false, true, false, true],
    [false, false, true, true],
    [false, false, true, true, false],
    [false, false, true, true, false, false] ]

private def isCutIn2 (a b : Bool) (pos : ℕ) : Bool :=
  pos == 0 || pos == (fSigma a).length || pos == (fSigma a).length + (fSigma b).length

private def isCutIn3 (a b c : Bool) (pos : ℕ) : Bool :=
  pos == 0 || pos == (fSigma a).length ||
  pos == (fSigma a).length + (fSigma b).length ||
  pos == (fSigma a).length + (fSigma b).length + (fSigma c).length

private def checkSync8Len2 : Bool :=
  [false, true].all fun a =>
  [false, true].all fun b =>
  (List.range 7).all fun p =>
    if p < (fSigma a).length && p + 8 ≤ (fSigma a ++ fSigma b).length then
      let x := ((fSigma a ++ fSigma b).drop p).take 8
      match cut8 x with
      | some (cL, cR) =>
        decide (cL ≤ 6) && decide (2 ≤ cR) && decide (cR ≤ 8) &&
        isCutIn2 a b (p + cL) && isCutIn2 a b (p + cR) &&
        sigmaPS.contains (x.take cL) && sigmaPP.contains (x.drop cR)
      | none => false
    else true

private def checkSync8Len3 : Bool :=
  [false, true].all fun a =>
  [false, true].all fun b =>
  [false, true].all fun c =>
  (List.range 7).all fun p =>
    if p < (fSigma a).length then
      let x := ((fSigma a ++ fSigma b ++ fSigma c).drop p).take 8
      match cut8 x with
      | some (cL, cR) =>
        decide (cL ≤ 6) && decide (2 ≤ cR) && decide (cR ≤ 8) &&
        isCutIn3 a b c (p + cL) && isCutIn3 a b c (p + cR) &&
        sigmaPS.contains (x.take cL) && sigmaPP.contains (x.drop cR)
      | none => false
    else true

private theorem checkSync8Len2_ok : checkSync8Len2 = true := rfl
private theorem checkSync8Len3_ok : checkSync8Len3 = true := rfl

private theorem isBoundary_of_isCutIn2 {a b : Bool} {pos : ℕ} (h : isCutIn2 a b pos = true) :
    IsBoundary fSigma [a, b] pos := by
  simp only [isCutIn2, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨[], [a, b], rfl, rfl⟩
  · exact ⟨[a], [b], rfl, by simp⟩
  · exact ⟨[a, b], [], by simp, by simp⟩

private theorem isBoundary_of_isCutIn3 {a b c : Bool} {rest : List Bool} {pos : ℕ}
    (h : isCutIn3 a b c pos = true) :
    IsBoundary fSigma (a :: b :: c :: rest) pos := by
  simp only [isCutIn3, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨[], a :: b :: c :: rest, rfl, rfl⟩
  · exact ⟨[a], b :: c :: rest, rfl, by simp⟩
  · exact ⟨[a, b], c :: rest, rfl, by simp⟩
  · exact ⟨[a, b, c], rest, rfl, by simp [Nat.add_assoc]⟩

/-- **Global Synchronization of `fSigma` at Window Length 8**:
Every length-8 window inside `applyMorph fSigma w` (for ANY binary word `w`) uniquely
identifies two codeword boundaries `(p + cL, p + cR)` with `cL ≤ 6`, `2 ≤ cR ≤ 8`,
proper suffix `x.take cL ∈ sigmaPS`, and proper prefix `x.drop cR ∈ sigmaPP`. -/
theorem fSigma_sync8 (w : List Bool) (p : ℕ) (hp : p + 8 ≤ (applyMorph fSigma w).length) :
    ∃ cL cR : ℕ,
      cut8 (((applyMorph fSigma w).drop p).take 8) = some (cL, cR) ∧
      cL ≤ 6 ∧ 2 ≤ cR ∧ cR ≤ 8 ∧
      IsBoundary fSigma w (p + cL) ∧ IsBoundary fSigma w (p + cR) ∧
      (((applyMorph fSigma w).drop p).take 8).take cL ∈ sigmaPS ∧
      (((applyMorph fSigma w).drop p).take 8).drop cR ∈ sigmaPP := by
  induction w generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    by_cases hle : (fSigma a).length ≤ p
    · have hp' : (p - (fSigma a).length) + 8 ≤ (applyMorph fSigma rest).length := by
        simp only [applyMorph_cons, List.length_append] at hp; omega
      have hdrop : (applyMorph fSigma (a :: rest)).drop p =
          (applyMorph fSigma rest).drop (p - (fSigma a).length) := by
        simp only [applyMorph_cons, List.drop_append]
        have hnil : (fSigma a).drop p = [] := List.drop_eq_nil_of_le hle
        rw [hnil, List.nil_append]
      rcases ih (p - (fSigma a).length) hp' with
        ⟨cL, cR, hcut, hcL, hcR1, hcR2, ⟨w1, w2, hreq, hl1⟩, ⟨u1, u2, hreq2, hl2⟩, hps, hpp⟩
      refine ⟨cL, cR, ?_, hcL, hcR1, hcR2, ?_, ?_, ?_, ?_⟩
      · rwa [hdrop]
      · exact ⟨a :: w1, w2, by simp [hreq], by simp [applyMorph_cons, hl1]; omega⟩
      · exact ⟨a :: u1, u2, by simp [hreq2], by simp [applyMorph_cons, hl2]; omega⟩
      · rwa [hdrop]
      · rwa [hdrop]
    · have hplt : p < (fSigma a).length := Nat.lt_of_not_le hle
      have hp7 : p < 7 := by have := (fSigma_len_bounds a).2; omega
      cases rest with
      | nil =>
        have ha7 := (fSigma_len_bounds a).2
        simp only [applyMorph_cons, applyMorph_nil, List.append_nil] at hp
        omega
      | cons b rest' =>
        cases rest' with
        | nil =>
          have ha_m : a ∈ [false, true] := by cases a <;> simp
          have hb_m : b ∈ [false, true] := by cases b <;> simp
          have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkSync8Len2_ok a ha_m) b hb_m) p (List.mem_range.mpr hp7)
          have hcond : (p < (fSigma a).length && p + 8 ≤ (fSigma a ++ fSigma b).length) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hplt, by simpa [applyMorph_cons, applyMorph_nil] using hp⟩
          simp only [hcond, ↓reduceIte] at h2
          cases hcut : cut8 (((fSigma a ++ fSigma b).drop p).take 8) with
          | none => simp [hcut] at h2
          | some cr =>
            rcases cr with ⟨cL, cR⟩
            simp only [hcut, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h2
            rcases h2 with ⟨⟨⟨⟨⟨⟨hcL, hcR1⟩, hcR2⟩, hbL⟩, hbR⟩, hps⟩, hpp⟩
            have heq : applyMorph fSigma [a, b] = fSigma a ++ fSigma b := by simp
            rw [heq]
            exact ⟨cL, cR, hcut, hcL, hcR1, hcR2,
              isBoundary_of_isCutIn2 hbL, isBoundary_of_isCutIn2 hbR, hps, hpp⟩
        | cons c rest'' =>
          have ha_m : a ∈ [false, true] := by cases a <;> simp
          have hb_m : b ∈ [false, true] := by cases b <;> simp
          have hc_m : c ∈ [false, true] := by cases c <;> simp
          have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkSync8Len3_ok a ha_m) b hb_m) c hc_m) p (List.mem_range.mpr hp7)
          simp only [hplt, ↓reduceIte] at h3
          have htake_eq : ((applyMorph fSigma (a :: b :: c :: rest'')).drop p).take 8 =
              ((fSigma a ++ fSigma b ++ fSigma c).drop p).take 8 := by
            have h3len : 8 ≤ ((fSigma a ++ fSigma b ++ fSigma c).drop p).length := by
              have ha := (fSigma_len_bounds a).1
              have hb := (fSigma_len_bounds b).1
              have hc := (fSigma_len_bounds c).1
              simp only [List.length_drop, List.length_append]; omega
            have hbig : applyMorph fSigma (a :: b :: c :: rest'') =
                (fSigma a ++ fSigma b ++ fSigma c) ++ applyMorph fSigma rest'' := by
              simp [applyMorph_cons, List.append_assoc]
            rw [hbig, List.drop_append, List.take_append_of_le_length h3len]
          cases hcut : cut8 (((fSigma a ++ fSigma b ++ fSigma c).drop p).take 8) with
          | none => rw [hcut] at h3; simp at h3
          | some cr =>
            rcases cr with ⟨cL, cR⟩
            rw [hcut] at h3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
            rcases h3 with ⟨⟨⟨⟨⟨⟨hcL, hcR1⟩, hcR2⟩, hbL⟩, hbR⟩, hps⟩, hpp⟩
            rw [htake_eq]
            exact ⟨cL, cR, hcut, hcL, hcR1, hcR2,
              isBoundary_of_isCutIn3 hbL, isBoundary_of_isCutIn3 hbR,
              List.contains_iff_mem.mp hps, List.contains_iff_mem.mp hpp⟩

/-- Exact deterministic left-to-right parser for `applyMorph fSigma`. -/
def parseSigma : List Bool → Option (List Bool)
  | [] => some []
  | false :: false :: true :: false :: true :: true :: rest =>
    (parseSigma rest).map (false :: ·)
  | false :: false :: true :: true :: false :: false :: true :: rest =>
    (parseSigma rest).map (true :: ·)
  | _ => none

theorem parseSigma_applyMorph (w : List Bool) :
    parseSigma (applyMorph fSigma w) = some w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [applyMorph_cons, fSigma, parseSigma, ih]

theorem parseSigma_sound {u w : List Bool} (h : parseSigma u = some w) :
    applyMorph fSigma w = u := by
  fun_induction parseSigma u generalizing w with
  | case1 => cases h; rfl
  | case2 rest ih =>
    cases hp : parseSigma rest with
    | none => simp [hp] at h
    | some w' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      simp [applyMorph_cons, fSigma, ih hp]
  | case3 rest ih =>
    cases hp : parseSigma rest with
    | none => simp [hp] at h
    | some w' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      simp [applyMorph_cons, fSigma, ih hp]
  | case4 => cases h

def isSuffixBool (u w : List Bool) : Bool :=
  decide (u.length ≤ w.length) && (w.drop (w.length - u.length) == u)

def isPrefixBool (u w : List Bool) : Bool :=
  decide (u.length ≤ w.length) && (w.take u.length == u)

theorem isSuffixBool_iff (u w : List Bool) : isSuffixBool u w = true ↔ u <:+ w := by
  simp only [isSuffixBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hle, hdrop⟩
    refine ⟨w.take (w.length - u.length), ?_⟩
    have htd := List.take_append_drop (w.length - u.length) w
    rwa [hdrop] at htd
  · rintro ⟨p, rfl⟩
    refine ⟨by simp, ?_⟩
    have hsub : (p ++ u).length - u.length = p.length := by simp
    rw [hsub, List.drop_left]

theorem isPrefixBool_iff (u w : List Bool) : isPrefixBool u w = true ↔ u <+: w := by
  simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hle, htake⟩
    refine ⟨w.drop u.length, ?_⟩
    have htd := List.take_append_drop u.length w
    rwa [htake] at htd
  · rintro ⟨s, rfl⟩
    exact ⟨by simp, List.take_left⟩

/-- Fuel-bounded recursive factor over-approximation for `W_sigma`:
uses `sigma12Trie` for `|u| ≤ 12` and synchronized desubstitution for `|u| ≥ 13`. -/
def inSigmaF_go : ℕ → List Bool → Bool
  | 0, u => sigma12Trie.mem u
  | fuel + 1, u =>
    if u.length ≤ 12 then sigma12Trie.mem u
    else
      match cut8 (u.take 8), cut8 (u.drop (u.length - 8)) with
      | some (cL, _), some (_, cR8) =>
        let cR := u.length - 8 + cR8
        if cL ≤ cR then
          match parseSigma ((u.drop cL).take (cR - cL)) with
          | some mid =>
            let s := u.take cL
            let p := u.drop cR
            let ls : List (List Bool) :=
              if s.isEmpty then [[]]
              else ([false, true].filter (fun c => isSuffixBool s (fSigma c))).map (fun c => [c])
            let rs : List (List Bool) :=
              if p.isEmpty then [[]]
              else ([false, true].filter (fun c => isPrefixBool p (fSigma c))).map (fun c => [c])
            ls.any fun l => rs.any fun r => inSigmaF_go fuel (l ++ mid ++ r)
          | none => false
        else false
      | _, _ => false

def inSigmaF (u : List Bool) : Bool :=
  inSigmaF_go u.length u

private theorem suffix_last_codeword {s : List Bool} {w : List Bool}
    (hsne : s ≠ []) (hslen : s.length ≤ 6) (hsuf : s <:+ applyMorph fSigma w) :
    ∃ (init : List Bool) (a : Bool), w = init ++ [a] ∧ s <:+ fSigma a := by
  cases w with
  | nil =>
    rcases hsuf with ⟨p, hp⟩
    simp only [applyMorph_nil, List.append_eq_nil_iff] at hp
    exact (hsne hp.2).elim
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil x xs
    let init := (x :: xs).dropLast
    let a := (x :: xs).getLast hne
    have hsp : x :: xs = init ++ [a] := (List.dropLast_append_getLast hne).symm
    refine ⟨init, a, hsp, ?_⟩
    rw [hsp, applyMorph_append, applyMorph_singleton] at hsuf
    rcases hsuf with ⟨p, hp⟩
    have ha6 := (fSigma_len_bounds a).1
    have hplen : (applyMorph fSigma init).length ≤ p.length := by
      have hl := congrArg List.length hp
      simp only [List.length_append] at hl
      omega
    have hd := congrArg (List.drop (applyMorph fSigma init).length) hp
    rw [List.drop_left, List.drop_append] at hd
    have hpnil : p.drop (applyMorph fSigma init).length ++ s.drop ((applyMorph fSigma init).length - p.length) =
        p.drop (applyMorph fSigma init).length ++ s := by
      have hsub : (applyMorph fSigma init).length - p.length = 0 := by omega
      rw [hsub, List.drop_zero]
    rw [hpnil] at hd
    exact ⟨p.drop (applyMorph fSigma init).length, hd⟩

private theorem prefix_first_codeword {p : List Bool} {w : List Bool}
    (hpne : p ≠ []) (hplen : p.length ≤ 6) (hpref : p <+: applyMorph fSigma w) :
    ∃ (b : Bool) (tail : List Bool), w = b :: tail ∧ p <+: fSigma b := by
  cases w with
  | nil =>
    rcases hpref with ⟨s, hs⟩
    simp only [applyMorph_nil, List.append_eq_nil_iff] at hs
    exact (hpne hs.1).elim
  | cons b tail =>
    refine ⟨b, tail, rfl, ?_⟩
    rcases hpref with ⟨s, hs⟩
    simp only [applyMorph_cons] at hs
    have hb6 := (fSigma_len_bounds b).1
    refine ⟨s.take ((fSigma b).length - p.length), ?_⟩
    have h1 : p ++ s.take ((fSigma b).length - p.length) = (p ++ s).take (fSigma b).length := by
      rw [List.take_append, List.take_of_length_le (l := p) (by omega)]
    rw [h1, hs, List.take_left]

private theorem inSigmaF_go_sound (n : ℕ) :
    ∀ u : List Bool, u.length ≤ n → IsFactorInf u W_sigma → inSigmaF_go n u = true := by
  induction n with
  | zero =>
    intro u hu hfac
    exact isFactorInf_W_sigma_le12 (by omega) hfac
  | succ n ih =>
    intro u hu hfac
    unfold inSigmaF_go
    by_cases h12 : u.length ≤ 12
    · simp only [h12, ↓reduceIte]
      exact isFactorInf_W_sigma_le12 h12 hfac
    · simp only [h12, ↓reduceIte]
      have h13 : 13 ≤ u.length := by omega
      rcases exists_iter_sigma_of_isFactorInf hfac with ⟨k, ⟨pref, suf, heq⟩⟩
      let w := iterMorph fSigma k [false]
      have hlen_w : pref.length + u.length + suf.length = (applyMorph fSigma w).length := by
        have := congrArg List.length heq
        simp only [List.length_append] at this
        simpa [w] using this.symm
      have htake8 : ((applyMorph fSigma w).drop pref.length).take 8 = u.take 8 := by
        rw [heq, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
      have hdrop8 : ((applyMorph fSigma w).drop (pref.length + (u.length - 8))).take 8 =
          u.drop (u.length - 8) := by
        rw [heq, List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by omega)]
        rw [List.take_append_of_le_length (by simp; omega)]
        exact List.take_of_length_le (by simp; omega)
      rcases fSigma_sync8 w pref.length (by omega) with
        ⟨cL, _, hcutL, hcL6, _, _, hbL, _, _, _⟩
      rcases fSigma_sync8 w (pref.length + (u.length - 8)) (by omega) with
        ⟨_, cR8, hcutR, _, hcR2, hcR8, _, hbR, _, _⟩
      rw [htake8] at hcutL
      rw [hdrop8] at hcutR
      simp only [hcutL, hcutR]
      let cR := u.length - 8 + cR8
      have hcLcR : cL ≤ u.length - 8 + cR8 := by omega
      simp only [hcLcR, ↓reduceIte]
      have hb_le : pref.length + cL ≤ pref.length + (u.length - 8) + cR8 := by omega
      rcases boundary_slice fSigma_nonempty hb_le hbL hbR with
        ⟨w₁, mid, w₂, hw_eq, hl1, hl2, hmid_eq⟩
      have hslice_eq : ((applyMorph fSigma w).drop (pref.length + cL)).take
          (pref.length + (u.length - 8) + cR8 - (pref.length + cL)) =
          (u.drop cL).take (cR - cL) := by
        have hsub : pref.length + (u.length - 8) + cR8 - (pref.length + cL) = cR - cL := by omega
        rw [hsub, heq, List.append_assoc, ← List.drop_drop, List.drop_left,
          List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)]
      rw [hslice_eq] at hmid_eq
      rw [← hmid_eq, parseSigma_applyMorph]
      -- Extract left letter `l` (len ≤ 1) and right letter `r` (len ≤ 1) from `w₁` and `w₂`
      let s := u.take cL
      let p := u.drop cR
      have hs_suf : s <:+ applyMorph fSigma w₁ := by
        have h1 : applyMorph fSigma w₁ = pref ++ s := by
          have := congrArg (List.take (pref.length + cL)) heq
          have hw1 : (applyMorph fSigma w).take (pref.length + cL) = applyMorph fSigma w₁ := by
            rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, ← hl1, List.take_left]
          rw [hw1] at this
          rw [this, List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
          have hsub : pref.length + cL - pref.length = cL := by omega
          rw [hsub, List.take_append_of_le_length (by omega)]
        exact ⟨pref, h1.symm⟩
      have hp_pref : p <+: applyMorph fSigma w₂ := by
        have h2 : applyMorph fSigma w₂ = p ++ suf := by
          have := congrArg (List.drop (pref.length + cR)) heq
          have hw2 : (applyMorph fSigma w).drop (pref.length + cR) = applyMorph fSigma w₂ := by
            have hlen12 : (applyMorph fSigma (w₁ ++ mid)).length = pref.length + cR := by
              rw [hl2]; omega
            rw [hw_eq, applyMorph_append, ← hlen12, List.drop_left]
          rw [hw2] at this
          rw [this, List.append_assoc, ← List.drop_drop, List.drop_left,
            List.drop_append_of_le_length (by omega)]
        exact ⟨suf, h2.symm⟩
      have hmid_len : 6 * mid.length ≤ u.length := by
        have h6 := applyMorph_fSigma_length_ge mid
        have hml : (applyMorph fSigma mid).length ≤ u.length := by
          rw [hmid_eq]; simp
        omega
      -- Construct l ∈ ls and r ∈ rs with l <:+ w₁ and r <+: w₂
      have hexL : ∃ l ∈ (if s.isEmpty then [[]]
          else ([false, true].filter (fun c => isSuffixBool s (fSigma c))).map (fun c => [c])),
          l <:+ w₁ ∧ l.length ≤ 1 := by
        by_cases hs0 : s = []
        · exact ⟨[], by simp [hs0], List.nil_suffix, by simp⟩
        · have hslen : s.length ≤ 6 := by simp [s]; omega
          rcases suffix_last_codeword hs0 hslen hs_suf with ⟨init, a, hw1_eq, hsa⟩
          refine ⟨[a], ?_, ⟨init, hw1_eq.symm⟩, by simp⟩
          have hne_s : s.isEmpty = false := by cases h : s with | nil => exact (hs0 h).elim | cons _ _ => rfl
          simp only [hne_s, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨a, ⟨by cases a <;> simp, (isSuffixBool_iff s (fSigma a)).mpr hsa⟩, rfl⟩
      have hexR : ∃ r ∈ (if p.isEmpty then [[]]
          else ([false, true].filter (fun c => isPrefixBool p (fSigma c))).map (fun c => [c])),
          r <+: w₂ ∧ r.length ≤ 1 := by
        by_cases hp0 : p = []
        · exact ⟨[], by simp [hp0], List.nil_prefix, by simp⟩
        · have hplen : p.length ≤ 6 := by simp [p]; omega
          rcases prefix_first_codeword hp0 hplen hp_pref with ⟨b, tail, hw2_eq, hpb⟩
          refine ⟨[b], ?_, ⟨tail, hw2_eq.symm⟩, by simp⟩
          have hne_p : p.isEmpty = false := by cases h : p with | nil => exact (hp0 h).elim | cons _ _ => rfl
          simp only [hne_p, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨b, ⟨by cases b <;> simp, (isPrefixBool_iff p (fSigma b)).mpr hpb⟩, rfl⟩
      rcases hexL with ⟨l, hl_mem, ⟨w₁', hw₁'⟩, hl_len⟩
      rcases hexR with ⟨r, hr_mem, ⟨w₂', hw₂'⟩, hr_len⟩
      rw [List.any_eq_true]
      refine ⟨l, hl_mem, ?_⟩
      rw [List.any_eq_true]
      refine ⟨r, hr_mem, ?_⟩
      apply ih (l ++ mid ++ r)
      · simp only [List.length_append]; omega
      · apply isFactorInf_W_sigma_of_iter (n := k)
        exact ⟨w₁', w₂', by rw [← hw₁', ← hw₂'] at hw_eq; simpa [w, List.append_assoc] using hw_eq⟩

/-- **Soundness of `inSigmaF`**: every finite factor of `W_sigma` passes `inSigmaF`. -/
theorem isFactorInf_W_sigma_imp_inSigmaF {u : List Bool} (h : IsFactorInf u W_sigma) :
    inSigmaF u = true :=
  inSigmaF_go_sound u.length u (Nat.le_refl _) h

end FactorTrieAndSync

section LongDecompAndCovers

/-- Extract the synchronizing `(s, p)` decomposition of a word `X` with `13 ≤ X.length`. -/
theorem sigma_long_decomp {X : List Bool} (h13 : 13 ≤ X.length) (hX : IsFactorInf X W_sigma) :
    ∃ (si : Fin 11) (pi : Fin 9) (X' : List Bool),
      X' ≠ [] ∧ X'.length < X.length ∧
      X = sigmaPS[si.val] ++ applyMorph fSigma X' ++ sigmaPP[pi.val] ∧
      (∀ (w : List Bool) (pref suf : List Bool),
        applyMorph fSigma w = pref ++ X ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[si.val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[si.val]).length + (applyMorph fSigma X').length)) := by
  rcases exists_iter_sigma_of_isFactorInf hX with ⟨k₀, ⟨pref₀, suf₀, heq₀⟩⟩
  let w₀ := iterMorph fSigma k₀ [false]
  have hlen₀ : pref₀.length + X.length + suf₀.length = (applyMorph fSigma w₀).length := by
    have := congrArg List.length heq₀
    simp only [List.length_append] at this
    simpa [w₀] using this.symm
  have htake8₀ : ((applyMorph fSigma w₀).drop pref₀.length).take 8 = X.take 8 := by
    rw [heq₀, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
  have hdrop8₀ : ((applyMorph fSigma w₀).drop (pref₀.length + (X.length - 8))).take 8 =
      X.drop (X.length - 8) := by
    rw [heq₀, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact List.take_of_length_le (by simp; omega)
  rcases fSigma_sync8 w₀ pref₀.length (by omega) with
    ⟨cL, _, hcutL, hcL6, _, _, hbL₀, _, hps₀, _⟩
  rcases fSigma_sync8 w₀ (pref₀.length + (X.length - 8)) (by omega) with
    ⟨_, cR8, hcutR, _, hcR2, hcR8, _, hbR₀, _, hpp₀⟩
  rw [htake8₀] at hcutL hps₀
  rw [hdrop8₀] at hcutR hpp₀
  let cR := X.length - 8 + cR8
  have hcL_lt_cR : cL < cR := by omega
  have hps_eq : (X.take 8).take cL = X.take cL := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hpp_eq : (X.drop (X.length - 8)).drop cR8 = X.drop cR := by
    rw [List.drop_drop]
  rw [hps_eq] at hps₀
  rw [hpp_eq] at hpp₀
  rcases List.mem_iff_getElem.mp hps₀ with ⟨si, hsi_lt, hsi_eq⟩
  rcases List.mem_iff_getElem.mp hpp₀ with ⟨pi, hpi_lt, hpi_eq⟩
  rcases boundary_slice fSigma_nonempty (by omega : pref₀.length + cL ≤ pref₀.length + (X.length - 8) + cR8)
      hbL₀ hbR₀ with ⟨_, X', _, _, _, _, hX'_eq⟩
  have hmid_slice : ((applyMorph fSigma w₀).drop (pref₀.length + cL)).take
      (pref₀.length + (X.length - 8) + cR8 - (pref₀.length + cL)) =
      (X.drop cL).take (cR - cL) := by
    have hsub : pref₀.length + (X.length - 8) + cR8 - (pref₀.length + cL) = cR - cL := by omega
    rw [hsub, heq₀, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [hmid_slice] at hX'_eq
  have hX_split : X = X.take cL ++ (X.drop cL).take (cR - cL) ++ X.drop cR := by
    have h1 : X.take cR = X.take cL ++ (X.drop cL).take (cR - cL) := by
      have hadd : cR = cL + (cR - cL) := by omega
      conv_lhs => rw [hadd, List.take_add]
    rw [← h1, List.take_append_drop]
  have hX'_len_eq : (applyMorph fSigma X').length = cR - cL := by
    rw [hX'_eq]; simp; omega
  have hX'_ne : X' ≠ [] := by
    intro hnil; rw [hnil, applyMorph_nil, List.length_nil] at hX'_len_eq; omega
  have hX'_lt : X'.length < X.length := by
    have h6 := applyMorph_fSigma_length_ge X'; omega
  refine ⟨⟨si, hsi_lt⟩, ⟨pi, hpi_lt⟩, X', hX'_ne, hX'_lt, ?_, ?_⟩
  · rw [hsi_eq, hpi_eq, hX'_eq]; exact hX_split
  · intro w pref suf heq
    have hlen_w : pref.length + X.length + suf.length = (applyMorph fSigma w).length := by
      have := congrArg List.length heq
      simp only [List.length_append] at this
      exact this.symm
    have ht8 : ((applyMorph fSigma w).drop pref.length).take 8 = X.take 8 := by
      rw [heq, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
    have hd8 : ((applyMorph fSigma w).drop (pref.length + (X.length - 8))).take 8 =
        X.drop (X.length - 8) := by
      rw [heq, List.append_assoc, ← List.drop_drop, List.drop_left,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      exact List.take_of_length_le (by simp; omega)
    rcases fSigma_sync8 w pref.length (by omega) with
      ⟨cL', _, hcutL', _, _, _, hbL, _, _, _⟩
    rcases fSigma_sync8 w (pref.length + (X.length - 8)) (by omega) with
      ⟨_, cR8', hcutR', _, _, _, _, hbR, _, _⟩
    rw [ht8] at hcutL'; rw [hd8] at hcutR'
    have hcL_eq : cL' = cL := by
      have := Option.some.inj (hcutL'.symm.trans hcutL); exact (Prod.mk.inj this).1
    have hcR_eq : cR8' = cR8 := by
      have := Option.some.inj (hcutR'.symm.trans hcutR); exact (Prod.mk.inj this).2
    rw [hcL_eq] at hbL
    rw [hcR_eq] at hbR
    have hsl : (sigmaPS[si]).length = cL := by rw [hsi_eq]; simp; omega
    rw [hsl, hX'_len_eq]
    have hsum : pref.length + cL + (cR - cL) = pref.length + (X.length - 8) + cR8 := by omega
    rw [hsum]
    exact ⟨hbL, hbR⟩

/-- Raw suffix-cover generator for `fSigma` (fuel-bounded). -/
def lcovRawSigma : ℕ → List Bool → List (List Bool)
  | _, [] => [[]]
  | 0, _ => []
  | fuel + 1, u =>
    [false, true].flatMap fun c =>
      let cw := fSigma c
      if u.length ≤ cw.length then
        if isSuffixBool u cw then [[c]] else []
      else
        if isSuffixBool cw u then
          (lcovRawSigma fuel (u.take (u.length - cw.length))).map (· ++ [c])
        else []

/-- Raw prefix-cover generator for `fSigma` (fuel-bounded). -/
def rcovRawSigma : ℕ → List Bool → List (List Bool)
  | _, [] => [[]]
  | 0, _ => []
  | fuel + 1, u =>
    [false, true].flatMap fun c =>
      let cw := fSigma c
      if u.length ≤ cw.length then
        if isPrefixBool u cw then [[c]] else []
      else
        if isPrefixBool cw u then
          (rcovRawSigma fuel (u.drop cw.length)).map (c :: ·)
        else []

/-- Longest common prefix of two binary words. -/
def lcpBool : List Bool → List Bool → List Bool
  | a :: xs, b :: ys => if a == b then a :: lcpBool xs ys else []
  | _, _ => []

theorem lcpBool_prefix_left (u v : List Bool) : lcpBool u v <+: u := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    cases v with
    | nil => exact List.nil_prefix
    | cons b ys =>
      unfold lcpBool
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        rcases ih ys with ⟨t, ht⟩
        exact ⟨t, by simp [ht]⟩
      · exact List.nil_prefix

theorem lcpBool_prefix_right (u v : List Bool) : lcpBool u v <+: v := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    cases v with
    | nil => exact List.nil_prefix
    | cons b ys =>
      unfold lcpBool
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        rcases ih ys with ⟨t, ht⟩
        exact ⟨t, by simp [ht]⟩
      · exact List.nil_prefix

/-- Longest common suffix of two binary words. -/
def lcsBool (u v : List Bool) : List Bool :=
  (lcpBool u.reverse v.reverse).reverse

theorem lcsBool_suffix_left (u v : List Bool) : lcsBool u v <:+ u := by
  unfold lcsBool
  exact List.reverse_prefix.mp (by simpa using lcpBool_prefix_left u.reverse v.reverse)

theorem lcsBool_suffix_right (u v : List Bool) : lcsBool u v <:+ v := by
  unfold lcsBool
  exact List.reverse_prefix.mp (by simpa using lcpBool_prefix_right u.reverse v.reverse)

def weakLcovSigma (t : List Bool) : Option (List Bool) :=
  if t.isEmpty then some []
  else
    match (lcovRawSigma t.length t).filter inSigmaF with
    | [] => none
    | x :: xs => some (xs.foldl lcsBool x)

def weakRcovSigma (t : List Bool) : Option (List Bool) :=
  if t.isEmpty then some []
  else
    match (rcovRawSigma t.length t).filter inSigmaF with
    | [] => none
    | x :: xs => some (xs.foldl lcpBool x)

def decodeSigma (t : List Bool) : Option (List Bool) :=
  match parseSigma t with
  | some d => if inSigmaF d then some d else none
  | none => none

private theorem lcovRawSigma_complete :
    ∀ (fuel : ℕ) (t w : List Bool), t.length ≤ fuel → t <:+ applyMorph fSigma w →
      ∃ u ∈ lcovRawSigma fuel t, u <:+ w := by
  intro fuel
  induction fuel with
  | zero =>
    intro t w ht _
    cases t with
    | nil => exact ⟨[], by simp [lcovRawSigma], List.nil_suffix⟩
    | cons _ _ => simp at ht
  | succ fuel ih =>
    intro t w ht hsuf
    cases t with
    | nil => exact ⟨[], by simp [lcovRawSigma], List.nil_suffix⟩
    | cons b bs =>
      have htne : (b :: bs) ≠ [] := List.cons_ne_nil _ _
      cases w with
      | nil =>
        rcases hsuf with ⟨p, hp⟩
        simp only [applyMorph_nil, List.append_eq_nil_iff] at hp
        exact (htne hp.2).elim
      | cons x xs =>
        have hwne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
        let init := (x :: xs).dropLast
        let c := (x :: xs).getLast hwne
        have hsp : x :: xs = init ++ [c] := (List.dropLast_append_getLast hwne).symm
        rw [hsp, applyMorph_append, applyMorph_singleton] at hsuf
        rcases hsuf with ⟨p, hp⟩
        have hc6 := (fSigma_len_bounds c).1
        by_cases hle : (b :: bs).length ≤ (fSigma c).length
        · have hsuf_c : (b :: bs) <:+ fSigma c := by
            have hplen : (applyMorph fSigma init).length ≤ p.length := by
              have hl := congrArg List.length hp; simp only [List.length_append] at hl; omega
            have hd := congrArg (List.drop (applyMorph fSigma init).length) hp
            rw [List.drop_left, List.drop_append] at hd
            have hsub0 : (applyMorph fSigma init).length - p.length = 0 := by omega
            rw [hsub0, List.drop_zero] at hd
            exact ⟨p.drop (applyMorph fSigma init).length, hd⟩
          refine ⟨[c], ?_, ⟨init, hsp.symm⟩⟩
          simp only [lcovRawSigma, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨c, by cases c <;> simp, ?_⟩
          simp only [hle, ↓reduceIte, (isSuffixBool_iff _ _).mpr hsuf_c, List.mem_singleton]
        · have hgt : (fSigma c).length < (b :: bs).length := Nat.lt_of_not_le hle
          have htot : p.length + (b :: bs).length = (applyMorph fSigma init).length + (fSigma c).length := by
            have := congrArg List.length hp; simpa [List.length_append] using this
          have hplen : p.length < (applyMorph fSigma init).length := by omega
          have hsplit_t : (b :: bs) = (b :: bs).take ((b :: bs).length - (fSigma c).length) ++ fSigma c := by
            have hd := congrArg (List.drop (applyMorph fSigma init).length) hp
            rw [List.drop_left, List.drop_append] at hd
            have hpnil : p.drop (applyMorph fSigma init).length = [] := List.drop_eq_nil_of_le (by omega)
            rw [hpnil, List.nil_append] at hd
            have hidx : (applyMorph fSigma init).length - p.length = (b :: bs).length - (fSigma c).length := by omega
            rw [hidx] at hd
            have htd := (List.take_append_drop ((b :: bs).length - (fSigma c).length) (b :: bs)).symm
            rwa [hd] at htd
          have hc_suf : fSigma c <:+ (b :: bs) :=
            ⟨(b :: bs).take ((b :: bs).length - (fSigma c).length), hsplit_t.symm⟩
          have ht'_suf : (b :: bs).take ((b :: bs).length - (fSigma c).length) <:+ applyMorph fSigma init := by
            refine ⟨p, ?_⟩
            have hcancel : p ++ (b :: bs).take ((b :: bs).length - (fSigma c).length) ++ fSigma c =
                applyMorph fSigma init ++ fSigma c := by
              rw [List.append_assoc, ← hsplit_t]; exact hp
            exact List.append_cancel_right hcancel
          have ht'_len : ((b :: bs).take ((b :: bs).length - (fSigma c).length)).length ≤ fuel := by
            simp only [List.length_take, List.length_cons] at ht ⊢; omega
          rcases ih _ init ht'_len ht'_suf with ⟨u', hu'_mem, ⟨wp, hwp⟩⟩
          refine ⟨u' ++ [c], ?_, ⟨wp, by rw [hsp, ← hwp, List.append_assoc]⟩⟩
          simp only [lcovRawSigma, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨c, by cases c <;> simp, ?_⟩
          simp only [hle, ↓reduceIte, (isSuffixBool_iff _ _).mpr hc_suf, List.mem_map]
          exact ⟨u', hu'_mem, rfl⟩

private theorem rcovRawSigma_complete :
    ∀ (fuel : ℕ) (t w : List Bool), t.length ≤ fuel → t <+: applyMorph fSigma w →
      ∃ u ∈ rcovRawSigma fuel t, u <+: w := by
  intro fuel
  induction fuel with
  | zero =>
    intro t w ht _
    cases t with
    | nil => exact ⟨[], by simp [rcovRawSigma], List.nil_prefix⟩
    | cons _ _ => simp at ht
  | succ fuel ih =>
    intro t w ht hpref
    cases t with
    | nil => exact ⟨[], by simp [rcovRawSigma], List.nil_prefix⟩
    | cons b bs =>
      have htne : (b :: bs) ≠ [] := List.cons_ne_nil _ _
      cases w with
      | nil =>
        rcases hpref with ⟨s, hs⟩
        simp only [applyMorph_nil, List.append_eq_nil_iff] at hs
        exact (htne hs.1).elim
      | cons c tail =>
        rcases hpref with ⟨s, hs⟩
        simp only [applyMorph_cons] at hs
        have hc6 := (fSigma_len_bounds c).1
        by_cases hle : (b :: bs).length ≤ (fSigma c).length
        · have hpref_c : (b :: bs) <+: fSigma c := by
            refine ⟨s.take ((fSigma c).length - (b :: bs).length), ?_⟩
            have h1 : (b :: bs) ++ s.take ((fSigma c).length - (b :: bs).length) =
                ((b :: bs) ++ s).take (fSigma c).length := by
              rw [List.take_append, List.take_of_length_le hle]
            rw [h1, hs, List.take_left]
          refine ⟨[c], ?_, ⟨tail, rfl⟩⟩
          simp only [rcovRawSigma, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨c, by cases c <;> simp, ?_⟩
          simp only [hle, ↓reduceIte, (isPrefixBool_iff _ _).mpr hpref_c, List.mem_singleton]
        · have hgt : (fSigma c).length < (b :: bs).length := Nat.lt_of_not_le hle
          have hsplit_t : (b :: bs) = fSigma c ++ (b :: bs).drop (fSigma c).length := by
            have ht1 := congrArg (List.take (fSigma c).length) hs
            rw [List.take_left, List.take_append_of_le_length (by omega)] at ht1
            calc
              b :: bs = (b :: bs).take (fSigma c).length ++ (b :: bs).drop (fSigma c).length :=
                (List.take_append_drop (fSigma c).length (b :: bs)).symm
              _ = fSigma c ++ (b :: bs).drop (fSigma c).length := by rw [ht1]
          have hc_pref : fSigma c <+: (b :: bs) := ⟨(b :: bs).drop (fSigma c).length, hsplit_t.symm⟩
          have ht'_pref : (b :: bs).drop (fSigma c).length <+: applyMorph fSigma tail := by
            refine ⟨s, ?_⟩
            have h1 : fSigma c ++ ((b :: bs).drop (fSigma c).length ++ s) =
                fSigma c ++ applyMorph fSigma tail := by
              rw [← List.append_assoc, ← hsplit_t]; exact hs
            exact List.append_cancel_left h1
          have ht'_len : ((b :: bs).drop (fSigma c).length).length ≤ fuel := by
            simp only [List.length_drop, List.length_cons] at ht ⊢; omega
          rcases ih _ tail ht'_len ht'_pref with ⟨u', hu'_mem, ⟨ws, hws⟩⟩
          refine ⟨c :: u', ?_, ⟨ws, by simp [hws]⟩⟩
          simp only [rcovRawSigma, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨c, by cases c <;> simp, ?_⟩
          simp only [hle, ↓reduceIte, (isPrefixBool_iff _ _).mpr hc_pref, List.mem_map]
          exact ⟨u', hu'_mem, rfl⟩

private theorem foldl_lcsBool_suffix (x : List Bool) (xs : List (List Bool)) :
    ∀ y ∈ x :: xs, xs.foldl lcsBool x <:+ y := by
  induction xs generalizing x with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy; subst hy; exact List.suffix_refl _
  | cons z zs ih =>
    intro y hy
    simp only [List.foldl_cons]
    have hstep := ih (lcsBool x z)
    simp only [List.mem_cons] at hy
    rcases hy with h1 | h2 | hy'
    · rw [h1]; exact (hstep (lcsBool x z) List.mem_cons_self).trans (lcsBool_suffix_left x z)
    · rw [h2]; exact (hstep (lcsBool x z) List.mem_cons_self).trans (lcsBool_suffix_right x z)
    · exact hstep y (List.mem_cons_of_mem _ hy')

private theorem foldl_lcpBool_prefix (x : List Bool) (xs : List (List Bool)) :
    ∀ y ∈ x :: xs, xs.foldl lcpBool x <+: y := by
  induction xs generalizing x with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy; subst hy; exact List.prefix_refl _
  | cons z zs ih =>
    intro y hy
    simp only [List.foldl_cons]
    have hstep := ih (lcpBool x z)
    simp only [List.mem_cons] at hy
    rcases hy with h1 | h2 | hy'
    · rw [h1]; exact (hstep (lcpBool x z) List.mem_cons_self).trans (lcpBool_prefix_left x z)
    · rw [h2]; exact (hstep (lcpBool x z) List.mem_cons_self).trans (lcpBool_prefix_right x z)
    · exact hstep y (List.mem_cons_of_mem _ hy')

/-- If `w` is a factor of `W_sigma` and `t <:+ applyMorph fSigma w`, then `weakLcovSigma t`
returns `some l'` with `l' <:+ w`. -/
theorem weakLcovSigma_sound {t w : List Bool} (hw : IsFactorInf w W_sigma)
    (hsuf : t <:+ applyMorph fSigma w) :
    ∃ l', weakLcovSigma t = some l' ∧ l' <:+ w := by
  unfold weakLcovSigma
  by_cases ht : t.isEmpty
  · exact ⟨[], by simp [ht], List.nil_suffix⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rcases lcovRawSigma_complete t.length t w (Nat.le_refl _) hsuf with ⟨u, hu_mem, hu_suf⟩
    have hu_fac : IsFactorInf u W_sigma := isFactorInf_of_isFactor (by rcases hu_suf with ⟨p, rfl⟩; exact ⟨p, [], by simp⟩) hw
    have hu_in : inSigmaF u = true := isFactorInf_W_sigma_imp_inSigmaF hu_fac
    have hu_filt : u ∈ (lcovRawSigma t.length t).filter inSigmaF :=
      List.mem_filter.mpr ⟨hu_mem, hu_in⟩
    cases hfilt : (lcovRawSigma t.length t).filter inSigmaF with
    | nil => rw [hfilt] at hu_filt; cases hu_filt
    | cons x xs =>
      rw [hfilt] at hu_filt
      exact ⟨xs.foldl lcsBool x, rfl, (foldl_lcsBool_suffix x xs u hu_filt).trans hu_suf⟩

/-- If `w` is a factor of `W_sigma` and `t <+: applyMorph fSigma w`, then `weakRcovSigma t`
returns `some r'` with `r' <+: w`. -/
theorem weakRcovSigma_sound {t w : List Bool} (hw : IsFactorInf w W_sigma)
    (hpref : t <+: applyMorph fSigma w) :
    ∃ r', weakRcovSigma t = some r' ∧ r' <+: w := by
  unfold weakRcovSigma
  by_cases ht : t.isEmpty
  · exact ⟨[], by simp [ht], List.nil_prefix⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rcases rcovRawSigma_complete t.length t w (Nat.le_refl _) hpref with ⟨u, hu_mem, hu_pref⟩
    have hu_fac : IsFactorInf u W_sigma := isFactorInf_of_isFactor (by rcases hu_pref with ⟨s, rfl⟩; exact ⟨[], s, by simp⟩) hw
    have hu_in : inSigmaF u = true := isFactorInf_W_sigma_imp_inSigmaF hu_fac
    have hu_filt : u ∈ (rcovRawSigma t.length t).filter inSigmaF :=
      List.mem_filter.mpr ⟨hu_mem, hu_in⟩
    cases hfilt : (rcovRawSigma t.length t).filter inSigmaF with
    | nil => rw [hfilt] at hu_filt; cases hu_filt
    | cons x xs =>
      rw [hfilt] at hu_filt
      exact ⟨xs.foldl lcpBool x, rfl, (foldl_lcpBool_prefix x xs u hu_filt).trans hu_pref⟩

end LongDecompAndCovers

section WitnessedSigmaChecker

/-- Bitmask helper on `Fin 4`. -/
def hasBit4 (m : ℕ) (v : Fin 4) : Bool :=
  match v.val with
  | 0 => m % 2 == 1
  | 1 => (m / 2) % 2 == 1
  | 2 => (m / 4) % 2 == 1
  | _ => (m / 8) % 2 == 1

def setBit4 (m : ℕ) (v : Fin 4) : ℕ :=
  if hasBit4 m v then m else m + (match v.val with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8)

theorem hasBit4_setBit4 (m : ℕ) (v w : Fin 4) :
    hasBit4 (setBit4 m v) w = (hasBit4 m w || decide (w = v)) := by
  have hm : ∀ (k : ℕ), hasBit4 (setBit4 k v) w = (hasBit4 k w || decide (w = v)) := by
    intro k
    have hmod : k = 16 * (k / 16) + k % 16 := (Nat.div_add_mod k 16).symm
    have h16 : ∀ r : Fin 16, hasBit4 (16 * (k / 16) + r.val) w = hasBit4 r.val w := by
      intro r; fin_cases w <;> simp [hasBit4] <;> omega
    have h16v : ∀ r : Fin 16, hasBit4 (16 * (k / 16) + r.val) v = hasBit4 r.val v := by
      intro r; fin_cases v <;> simp [hasBit4] <;> omega
    have h16s : ∀ r : Fin 16, hasBit4 (setBit4 (16 * (k / 16) + r.val) v) w =
        hasBit4 (setBit4 r.val v) w := by
      intro r
      unfold setBit4
      rw [h16v r]
      split
      · exact h16 r
      · fin_cases v <;> fin_cases w <;> simp [hasBit4] <;> omega
    rw [hmod, h16s ⟨k % 16, Nat.mod_lt k (by omega)⟩, h16 ⟨k % 16, Nat.mod_lt k (by omega)⟩]
    generalize (⟨k % 16, Nat.mod_lt k (by omega)⟩ : Fin 16) = r
    clear hmod h16 h16v h16s k
    revert r v w; decide
  exact hm m

/-- A fragment constraint `l ++ X_{v_0} ++ g_1 ++ ... ++ X_{v_m} ++ r` on 4 variables. -/
structure SFrag where
  vars : List (Fin 4)
  gaps : List (List Bool)
  l : List Bool
  r : List Bool
  deriving BEq, DecidableEq

/-- A descent state `(frags, lmask)` where `lmask` marks variables known to have length `≥ 13`. -/
structure SState where
  frags : List SFrag
  lmask : ℕ
  deriving BEq, DecidableEq

/-- Evaluate the body `X_{v_0} ++ g_1 ++ X_{v_1} ++ ... ++ X_{v_m}` under `h`. -/
def evalSBody (h : Fin 4 → List Bool) : List (Fin 4) → List (List Bool) → List Bool
  | [], _ => []
  | [v], _ => h v
  | v :: vs, g :: gs => h v ++ g ++ evalSBody h vs gs
  | v :: _, [] => h v

def SFrag.wf (f : SFrag) : Bool :=
  !f.vars.isEmpty && decide (f.gaps.length + 1 == f.vars.length)

def SatSFrag (h : Fin 4 → List Bool) (f : SFrag) : Prop :=
  IsFactorInf (f.l ++ evalSBody h f.vars f.gaps ++ f.r) W_sigma

theorem hasBit4_of_bools (b0 b1 b2 b3 : Bool) (v : Fin 4) :
    hasBit4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) v =
      (match v.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases v <;> rfl

def hasVarSFrags (fs : List SFrag) (v : Fin 4) : Bool :=
  fs.any fun f => f.vars.any fun u => u == v

theorem hasVarSFrags_eq_true (fs : List SFrag) (v : Fin 4) :
    hasVarSFrags fs v = true ↔ ∃ f ∈ fs, v ∈ f.vars := by
  simp only [hasVarSFrags, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨f, hf, u, hu, rfl⟩; exact ⟨f, hf, hu⟩
  · rintro ⟨f, hf, hv⟩; exact ⟨f, hf, v, hv, rfl⟩

def fragActiveMask (f : SFrag) : ℕ :=
  (if f.vars.any (· == 0) then 1 else 0) +
  (if f.vars.any (· == 1) then 2 else 0) +
  (if f.vars.any (· == 2) then 4 else 0) +
  (if f.vars.any (· == 3) then 8 else 0)

def stateActiveMask (st : SState) : ℕ :=
  (if hasVarSFrags st.frags 0 then 1 else 0) +
  (if hasVarSFrags st.frags 1 then 2 else 0) +
  (if hasVarSFrags st.frags 2 then 4 else 0) +
  (if hasVarSFrags st.frags 3 then 8 else 0)

theorem hasBit4_stateActiveMask (st : SState) (v : Fin 4) :
    hasBit4 (stateActiveMask st) v = true ↔ ∃ f ∈ st.frags, v ∈ f.vars := by
  rw [stateActiveMask, hasBit4_of_bools]
  fin_cases v <;> exact hasVarSFrags_eq_true st.frags _

/-- Total length of active variables of `st` under assignment `h`. -/
def stateMeasure (st : SState) (h : Fin 4 → List Bool) : ℕ :=
  ∑ v : Fin 4, if hasBit4 (stateActiveMask st) v then (h v).length else 0

/-- Number of active variables in `st` not yet marked Long (`≥ 13`). -/
def freeCount (st : SState) : ℕ :=
  ((List.finRange 4).filter fun v => hasBit4 (stateActiveMask st) v && !hasBit4 st.lmask v).length

/-- Satisfaction of state `st` at lexicographic measure `p = (stateMeasure, freeCount)`. -/
def SatSState (st : SState) (p : ℕ × ℕ) : Prop :=
  ∃ h : Fin 4 → List Bool,
    (∀ v, h v ≠ []) ∧
    (∀ v : Fin 4, hasBit4 st.lmask v = true → 13 ≤ (h v).length) ∧
    stateMeasure st h = p.1 ∧
    freeCount st = p.2 ∧
    ∀ f ∈ st.frags, SatSFrag h f

/-- Subsumption witness pointing into the verified state table `tbl`. -/
structure SubWit where
  target : ℕ
  r0 : Fin 4
  r1 : Fin 4
  r2 : Fin 4
  r3 : Fin 4
  fmap : List ℕ

def applyRen4 (r0 r1 r2 r3 : Fin 4) (v : Fin 4) : Fin 4 :=
  match v.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3

def checkSub (tbl : BinMap SState) (cur : SState) (sw : SubWit) (checkFree : Bool) : Bool :=
  match tbl.get sw.target with
  | none => false
  | some tgt =>
    let ren := applyRen4 sw.r0 sw.r1 sw.r2 sw.r3
    let actT := stateActiveMask tgt
    let actC := stateActiveMask cur
    -- ren is injective on active vars of tgt, maps active(tgt) -> active(cur), preserves lmask
    ((List.finRange 4).all fun u =>
      if hasBit4 actT u then
        hasBit4 actC (ren u) &&
        (!hasBit4 tgt.lmask u || hasBit4 cur.lmask (ren u)) &&
        ((List.finRange 4).all fun v =>
          if hasBit4 actT v && (ren u == ren v) then u == v else true)
      else true) &&
    (!checkFree || decide (freeCount tgt ≤ freeCount cur)) &&
    (sw.fmap.length == tgt.frags.length) &&
    (List.range tgt.frags.length).all fun i =>
      match tgt.frags[i]?, sw.fmap[i]? with
      | some uf, some si =>
        match cur.frags[si]? with
        | some sf =>
          (uf.vars.map ren == sf.vars) &&
          (uf.gaps == sf.gaps) &&
          isSuffixBool uf.l sf.l &&
          isPrefixBool uf.r sf.r
        | none => false
      | _, _ => false

private theorem evalSBody_map_ren (h : Fin 4 → List Bool) (ren : Fin 4 → Fin 4)
    (vs : List (Fin 4)) (gs : List (List Bool)) :
    evalSBody (h ∘ ren) vs gs = evalSBody h (vs.map ren) gs := by
  induction vs generalizing gs with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons v2 vs' =>
      cases gs with
      | nil => rfl
      | cons g gs' =>
        simp only [List.map_cons, evalSBody, Function.comp_apply]
        rw [ih gs']
        rfl

theorem checkSub_sound {tbl : BinMap SState} {cur : SState} {sw : SubWit} {checkFree : Bool}
    {h : Fin 4 → List Bool}
    (hchk : checkSub tbl cur sw checkFree = true)
    (hne : ∀ v, h v ≠ [])
    (hlong : ∀ v : Fin 4, hasBit4 cur.lmask v = true → 13 ≤ (h v).length)
    (hfrags : ∀ f ∈ cur.frags, SatSFrag h f)
    (htgt_dead : ∀ tgt, tbl.get sw.target = some tgt →
      ∀ p' : ℕ × ℕ,
        (if checkFree then (p'.1 < stateMeasure cur h ∨ (p'.1 = stateMeasure cur h ∧ p'.2 ≤ freeCount cur))
         else p'.1 ≤ stateMeasure cur h) →
        ¬ SatSState tgt p') :
    False := by
  unfold checkSub at hchk
  cases hget : tbl.get sw.target with
  | none => simp [hget] at hchk
  | some tgt =>
    simp only [hget, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.mem_range] at hchk
    rcases hchk with ⟨⟨⟨hvars, hfree⟩, hflen⟩, hfmap⟩
    let ren := applyRen4 sw.r0 sw.r1 sw.r2 sw.r3
    -- Define h' u = h (ren u)
    let h' : Fin 4 → List Bool := fun u =>
      if hasBit4 (stateActiveMask tgt) u then h (ren u) else List.replicate 13 false
    have h'_ne : ∀ u, h' u ≠ [] := by
      intro u; dsimp [h']; split
      · exact hne _
      · decide
    have h'_long : ∀ u : Fin 4, hasBit4 tgt.lmask u = true → 13 ≤ (h' u).length := by
      intro u hu
      dsimp [h']
      split
      · rename_i hact
        have hv := hvars u
        simp only [hact, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
        rcases hv.1.2 with hnl | hcl
        · rw [hu] at hnl; cases hnl
        · exact hlong (ren u) hcl
      · simp
    have h'_meas : stateMeasure tgt h' ≤ stateMeasure cur h := by
      unfold stateMeasure
      let sT : Finset (Fin 4) := Finset.univ.filter fun u => hasBit4 (stateActiveMask tgt) u = true
      let sC : Finset (Fin 4) := Finset.univ.filter fun v => hasBit4 (stateActiveMask cur) v = true
      have hsumT : (∑ u : Fin 4, if hasBit4 (stateActiveMask tgt) u = true then (h' u).length else 0) =
          ∑ u ∈ sT, (h (ren u)).length := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        have hact : hasBit4 (stateActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        simp [h', hact]
      have hsumC : (∑ v : Fin 4, if hasBit4 (stateActiveMask cur) v = true then (h v).length else 0) =
          ∑ v ∈ sC, (h v).length := by
        rw [← Finset.sum_filter]
      rw [hsumT, hsumC]
      have hinj : Set.InjOn ren sT := by
        intro u hu v hv heq
        have hu' : hasBit4 (stateActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        have hv' : hasBit4 (stateActiveMask tgt) v = true := (Finset.mem_filter.mp hv).2
        have h2 := hvars u
        simp only [hu', ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          true_implies] at h2
        have h3 := h2.2 v
        have heq' : applyRen4 sw.r0 sw.r1 sw.r2 sw.r3 u = applyRen4 sw.r0 sw.r1 sw.r2 sw.r3 v := heq
        simp only [hv', heq', and_self, ↓reduceIte, beq_iff_eq] at h3
        exact h3
      have hsub : sT.image ren ⊆ sC := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        have hu' : hasBit4 (stateActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        have h2 := hvars u
        simp only [hu', ↓reduceIte, Bool.and_eq_true] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1.1⟩
      calc
        ∑ u ∈ sT, (h (ren u)).length = ∑ v ∈ sT.image ren, (h v).length :=
          (Finset.sum_image (f := fun v => (h v).length) (g := ren) hinj).symm
        _ ≤ ∑ v ∈ sC, (h v).length := Finset.sum_le_sum_of_subset hsub
    have h'_frags : ∀ uf ∈ tgt.frags, SatSFrag h' uf := by
      intro uf huf
      rcases List.mem_iff_getElem.mp huf with ⟨i, hi, rfl⟩
      have hfi := hfmap i hi
      have hgetT : tgt.frags[i]? = some tgt.frags[i] := List.getElem?_eq_getElem hi
      have hsi_lt : i < sw.fmap.length := by omega
      have hgetM : sw.fmap[i]? = some sw.fmap[i] := List.getElem?_eq_getElem hsi_lt
      simp only [hgetT, hgetM] at hfi
      cases hgetC : cur.frags[sw.fmap[i]]? with
      | none => simp [hgetC] at hfi
      | some sf =>
        simp only [hgetC, Bool.and_eq_true, beq_iff_eq] at hfi
        rcases hfi with ⟨⟨⟨hveq, hgeq⟩, hlsuf⟩, hrpref⟩
        have hsf_sat : SatSFrag h sf := hfrags sf (List.mem_of_getElem? hgetC)
        have heval : evalSBody h' tgt.frags[i].vars tgt.frags[i].gaps =
            evalSBody h sf.vars sf.gaps := by
          have hagree : ∀ u ∈ tgt.frags[i].vars, h' u = h (ren u) := by
            intro u hu
            have hact : hasBit4 (stateActiveMask tgt) u = true :=
              (hasBit4_stateActiveMask tgt u).mpr ⟨tgt.frags[i], List.getElem_mem hi, hu⟩
            simp [h', hact]
          have hbody_eq : ∀ (vs : List (Fin 4)) (gs : List (List Bool)),
              (∀ u ∈ vs, h' u = h (ren u)) → evalSBody h' vs gs = evalSBody (h ∘ ren) vs gs := by
            intro vs
            induction vs with
            | nil => intro _ _; rfl
            | cons v vs ih =>
              intro gs hag
              cases vs with
              | nil => exact hag v List.mem_cons_self
              | cons v2 vs' =>
                cases gs with
                | nil => exact hag v List.mem_cons_self
                | cons g gs' =>
                  simp only [evalSBody, Function.comp_apply]
                  rw [hag v List.mem_cons_self, ih gs' (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
          rw [hbody_eq _ _ hagree, evalSBody_map_ren, hveq, hgeq]
        unfold SatSFrag
        rw [heval]
        rcases (isSuffixBool_iff _ _).mp hlsuf with ⟨pl, hpl⟩
        rcases (isPrefixBool_iff _ _).mp hrpref with ⟨sr, hsr⟩
        apply isFactorInf_of_isFactor _ hsf_sat
        refine ⟨pl, sr, ?_⟩
        rw [← hpl, ← hsr]
        simp [List.append_assoc]
    have hsat' : SatSState tgt (stateMeasure tgt h', freeCount tgt) :=
      ⟨h', h'_ne, h'_long, rfl, rfl, h'_frags⟩
    apply htgt_dead tgt hget (stateMeasure tgt h', freeCount tgt) _ hsat'
    cases checkFree with
    | false => exact h'_meas
    | true =>
      rcases hfree with hcf | hfc
      · cases hcf
      · rcases Nat.lt_or_eq_of_le h'_meas with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hfc⟩

/-- Structurally recursive substitution of `var := val` into a fragment body `(vars, gaps)`.
Returns `(lead, vars', gaps', trail)` where:
- if `vars' = []`, the substituted body equals `lead`;
- if `vars' ≠ []`, it equals `lead ++ evalSBody h vars' gaps' ++ trail`, and all newly formed
  inner gaps passed `inSigmaF`. -/
def substSBody (var : Fin 4) (val : List Bool) :
    List (Fin 4) → List (List Bool) → Option (List Bool × List (Fin 4) × List (List Bool) × List Bool)
  | [], _ => some ([], [], [], [])
  | [v], _ =>
    if v == var then some (val, [], [], [])
    else some ([], [v], [], [])
  | v :: v₂ :: vs, g :: gs =>
    match substSBody var val (v₂ :: vs) gs with
    | none => none
    | some (lead, vars', gaps', trail) =>
      if v == var then
        some (val ++ g ++ lead, vars', gaps', trail)
      else
        match vars' with
        | [] => some ([], [v], [], g ++ lead)
        | _ :: _ =>
          let gap := g ++ lead
          if inSigmaF gap then some ([], v :: vars', gap :: gaps', trail)
          else none
  | v :: _, [] =>
    if v == var then some (val, [], [], [])
    else some ([], [v], [], [])

/-- Substitute `var := val` into a single fragment `f`. -/
def substSFrag (f : SFrag) (var : Fin 4) (val : List Bool) : Option (Option SFrag) :=
  match substSBody var val f.vars f.gaps with
  | none => none
  | some (lead, vars', gaps', trail) =>
    match vars' with
    | [] => if inSigmaF (f.l ++ lead ++ f.r) then some none else none
    | _ :: _ =>
      let nl := f.l ++ lead
      let nr := trail ++ f.r
      if inSigmaF nl && inSigmaF nr then some (some ⟨vars', gaps', nl, nr⟩)
      else none

/-- Substitute `var := val` across all fragments of a state (eliminating `var`). -/
def substSState (st : SState) (var : Fin 4) (val : List Bool) : Option SState :=
  let rec go : List SFrag → Option (List SFrag)
    | [] => some []
    | f :: fs =>
      match substSFrag f var val with
      | none => none
      | some none => go fs
      | some (some f') => (go fs).map (f' :: ·)
  (go st.frags).map fun fs => ⟨fs, st.lmask⟩

private theorem substSBody_sound (h : Fin 4 → List Bool) (var : Fin 4) (val : List Bool)
    (hvar : h var = val) :
    ∀ (vars : List (Fin 4)) (gaps : List (List Bool)),
      IsFactorInf (evalSBody h vars gaps) W_sigma →
      ∃ lead vars' gaps' trail,
        substSBody var val vars gaps = some (lead, vars', gaps', trail) ∧
        (∀ u ∈ vars', u ≠ var ∧ u ∈ vars) ∧
        (vars' = [] → evalSBody h vars gaps = lead) ∧
        (vars' ≠ [] → evalSBody h vars gaps = lead ++ evalSBody h vars' gaps' ++ trail) := by
  intro vars
  induction vars with
  | nil =>
    intro gaps _
    exact ⟨[], [], [], [], rfl, by simp, fun _ => rfl, fun hne => (hne rfl).elim⟩
  | cons v rest ih =>
    intro gaps hfac
    cases rest with
    | nil =>
      by_cases hv : v = var
      · subst hv
        refine ⟨val, [], [], [], by simp [substSBody], by simp, fun _ => ?_, fun hne => (hne rfl).elim⟩
        simpa [evalSBody] using hvar
      · have hbeq : (v == var) = false := beq_false_of_ne hv
        refine ⟨[], [v], [], [], by simp [substSBody, hbeq], ?_, (fun hne => by cases hne), fun _ => ?_⟩
        · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
        · simp [evalSBody]
    | cons v₂ vs =>
      cases gaps with
      | nil =>
        by_cases hv : v = var
        · subst hv
          refine ⟨val, [], [], [], by simp [substSBody], by simp, fun _ => ?_, fun hne => (hne rfl).elim⟩
          simpa [evalSBody] using hvar
        · have hbeq : (v == var) = false := beq_false_of_ne hv
          refine ⟨[], [v], [], [], by simp [substSBody, hbeq], ?_, (fun hne => by cases hne), fun _ => ?_⟩
          · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
          · simp [evalSBody]
      | cons g gs =>
        have hfac_tail : IsFactorInf (evalSBody h (v₂ :: vs) gs) W_sigma :=
          isFactorInf_of_isFactor ⟨h v ++ g, [], by simp [evalSBody, List.append_assoc]⟩ hfac
        rcases ih gs hfac_tail with ⟨lead, vars', gaps', trail, hsub, hmem, hnil, hcons⟩
        by_cases hv : v = var
        · subst hv
          refine ⟨val ++ g ++ lead, vars', gaps', trail, by simp [substSBody, hsub], ?_, ?_, ?_⟩
          · intro u hu; rcases hmem u hu with ⟨hne, hm⟩; exact ⟨hne, List.mem_cons_of_mem _ hm⟩
          · intro h0
            simp only [evalSBody, hvar, hnil h0, List.append_assoc]
          · intro hne
            simp only [evalSBody, hvar, hcons hne, List.append_assoc]
        · have hbeq : (v == var) = false := beq_false_of_ne hv
          cases vars' with
          | nil =>
            refine ⟨[], [v], [], g ++ lead, by simp [substSBody, hsub, hbeq], ?_,
              (fun hne => by cases hne), fun _ => ?_⟩
            · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
            · simp only [evalSBody, hnil rfl, List.nil_append, List.append_assoc]
          | cons u us =>
            have hne : u :: us ≠ [] := List.cons_ne_nil u us
            have hgap_fac : IsFactorInf (g ++ lead) W_sigma := by
              have hfull : evalSBody h (v :: v₂ :: vs) (g :: gs) =
                  h v ++ (g ++ lead) ++ (evalSBody h (u :: us) gaps' ++ trail) := by
                simp only [evalSBody, hcons hne, List.append_assoc]
              rw [hfull] at hfac
              exact isFactorInf_of_isFactor ⟨h v, evalSBody h (u :: us) gaps' ++ trail, rfl⟩ hfac
            have hin_gap : inSigmaF (g ++ lead) = true := isFactorInf_W_sigma_imp_inSigmaF hgap_fac
            refine ⟨[], v :: u :: us, (g ++ lead) :: gaps', trail,
              by simp [substSBody, hsub, hbeq, hin_gap], ?_, (fun h0 => by cases h0), fun _ => ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨hv, List.mem_cons_self⟩
              · rcases hmem w hw' with ⟨hne', hm'⟩
                exact ⟨hne', List.mem_cons_of_mem _ hm'⟩
            · simp only [evalSBody, hcons hne, List.nil_append, List.append_assoc]

theorem substSFrag_sound {h : Fin 4 → List Bool} {var : Fin 4} {val : List Bool} {f : SFrag}
    (hvar : h var = val) (hsat : SatSFrag h f) :
    match substSFrag f var val with
    | none => False
    | some none => True
    | some (some f') => SatSFrag h f' ∧ ∀ u ∈ f'.vars, u ≠ var ∧ u ∈ f.vars := by
  have hbody_fac : IsFactorInf (evalSBody h f.vars f.gaps) W_sigma :=
    isFactorInf_of_isFactor ⟨f.l, f.r, rfl⟩ hsat
  rcases substSBody_sound h var val hvar f.vars f.gaps hbody_fac with
    ⟨lead, vars', gaps', trail, hsub, hmem, hnil, hcons⟩
  unfold substSFrag
  rw [hsub]
  cases vars' with
  | nil =>
    have heq := hnil rfl
    have hsat' : IsFactorInf (f.l ++ lead ++ f.r) W_sigma := by rwa [← heq]
    have hin := isFactorInf_W_sigma_imp_inSigmaF hsat'
    simp only [hin, ↓reduceIte]
  | cons u us =>
    have heq := hcons (List.cons_ne_nil u us)
    have hsat' : IsFactorInf ((f.l ++ lead) ++ evalSBody h (u :: us) gaps' ++ (trail ++ f.r)) W_sigma := by
      unfold SatSFrag at hsat
      simpa [heq, List.append_assoc] using hsat
    have hinL : inSigmaF (f.l ++ lead) = true :=
      isFactorInf_W_sigma_imp_inSigmaF
        (isFactorInf_of_isFactor ⟨[], evalSBody h (u :: us) gaps' ++ (trail ++ f.r), by simp [List.append_assoc]⟩ hsat')
    have hinR : inSigmaF (trail ++ f.r) = true :=
      isFactorInf_W_sigma_imp_inSigmaF
        (isFactorInf_of_isFactor ⟨(f.l ++ lead) ++ evalSBody h (u :: us) gaps', [], by simp [List.append_assoc]⟩ hsat')
    simp only [hinL, hinR, Bool.and_self, ↓reduceIte]
    exact ⟨hsat', hmem⟩

theorem substSState_sound {h : Fin 4 → List Bool} {st : SState} {var : Fin 4} {val : List Bool}
    (hvar : h var = val) (hact : hasBit4 (stateActiveMask st) var = true)
    (hne : ∀ v, h v ≠ [])
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f) :
    ∃ st', substSState st var val = some st' ∧
      st'.lmask = st.lmask ∧
      stateMeasure st' h < stateMeasure st h ∧
      ∀ f' ∈ st'.frags, SatSFrag h f' := by
  have aux : ∀ (fs : List SFrag), (∀ f ∈ fs, SatSFrag h f) →
      ∃ fs', substSState.go var val fs = some fs' ∧
        (∀ f' ∈ fs', SatSFrag h f') ∧
        (∀ f' ∈ fs', ∀ u ∈ f'.vars, u ≠ var ∧ ∃ f ∈ fs, u ∈ f.vars) := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons f fs ih =>
      intro hfs
      have hf := substSFrag_sound hvar (hfs f List.mem_cons_self)
      rcases ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) with ⟨fs', hgo, hsat', hvars'⟩
      unfold substSState.go
      cases hsf : substSFrag f var val with
      | none => rw [hsf] at hf; exact hf.elim
      | some opt =>
        rw [hsf] at hf
        cases opt with
        | none =>
          refine ⟨fs', hgo, hsat', fun f' hf' u hu => ?_⟩
          rcases hvars' f' hf' u hu with ⟨hne', g, hg, hug⟩
          exact ⟨hne', g, List.mem_cons_of_mem _ hg, hug⟩
        | some f0 =>
          refine ⟨f0 :: fs', by simp [hgo], ?_, ?_⟩
          · intro f' hf'
            simp only [List.mem_cons] at hf'
            rcases hf' with rfl | hf''
            · exact hf.1
            · exact hsat' f' hf''
          · intro f' hf' u hu
            simp only [List.mem_cons] at hf'
            rcases hf' with rfl | hf''
            · rcases hf.2 u hu with ⟨hne', huf⟩
              exact ⟨hne', f, List.mem_cons_self, huf⟩
            · rcases hvars' f' hf'' u hu with ⟨hne', g, hg, hug⟩
              exact ⟨hne', g, List.mem_cons_of_mem _ hg, hug⟩
  rcases aux st.frags hfrags with ⟨fs', hgo, hsat', hvars'⟩
  refine ⟨⟨fs', st.lmask⟩, by simp [substSState, hgo], rfl, ?_, hsat'⟩
  -- Prove stateMeasure ⟨fs', st.lmask⟩ h < stateMeasure st h (var dropped and h var ≠ []!)
  unfold stateMeasure
  have hle : ∀ v : Fin 4,
      (if hasBit4 (stateActiveMask ⟨fs', st.lmask⟩) v = true then (h v).length else 0) ≤
      (if hasBit4 (stateActiveMask st) v = true then (h v).length else 0) := by
    intro v
    by_cases hv : hasBit4 (stateActiveMask ⟨fs', st.lmask⟩) v = true
    · rcases (hasBit4_stateActiveMask ⟨fs', st.lmask⟩ v).mp hv with ⟨f', hf', hvf'⟩
      rcases hvars' f' hf' v hvf' with ⟨_, f, hf, hvf⟩
      have hv_orig : hasBit4 (stateActiveMask st) v = true :=
        (hasBit4_stateActiveMask st v).mpr ⟨f, hf, hvf⟩
      simp [hv, hv_orig]
    · simp [hv]
  have hvar_not : hasBit4 (stateActiveMask ⟨fs', st.lmask⟩) var = false := by
    cases hb : hasBit4 (stateActiveMask ⟨fs', st.lmask⟩) var with
    | false => rfl
    | true =>
      rcases (hasBit4_stateActiveMask ⟨fs', st.lmask⟩ var).mp hb with ⟨f', hf', hvf'⟩
      exact absurd rfl (hvars' f' hf' var hvf').1
  have hlt_var :
      (if hasBit4 (stateActiveMask ⟨fs', st.lmask⟩) var = true then (h var).length else 0) <
      (if hasBit4 (stateActiveMask st) var = true then (h var).length else 0) := by
    simp only [hvar_not, Bool.false_eq_true, ↓reduceIte, hact]
    exact List.length_pos_of_ne_nil (hne var)
  exact Finset.sum_lt_sum (fun v _ => hle v) ⟨var, Finset.mem_univ var, hlt_var⟩

/-! ### Half-Variable Desubstitution Tree (`DesubTree`) -/

/-- Partial assignment of `s(v) ∈ Fin 11` and `p(v) ∈ Fin 9` for variables `v : Fin 4`. -/
structure HalfAsg where
  s0 : Option ℕ := none
  s1 : Option ℕ := none
  s2 : Option ℕ := none
  s3 : Option ℕ := none
  p0 : Option ℕ := none
  p1 : Option ℕ := none
  p2 : Option ℕ := none
  p3 : Option ℕ := none

def HalfAsg.getS (a : HalfAsg) (v : Fin 4) : Option ℕ :=
  match v.val with | 0 => a.s0 | 1 => a.s1 | 2 => a.s2 | _ => a.s3

def HalfAsg.getP (a : HalfAsg) (v : Fin 4) : Option ℕ :=
  match v.val with | 0 => a.p0 | 1 => a.p1 | 2 => a.p2 | _ => a.p3

def HalfAsg.setS (a : HalfAsg) (v : Fin 4) (si : ℕ) : HalfAsg :=
  match v.val with
  | 0 => { a with s0 := some si }
  | 1 => { a with s1 := some si }
  | 2 => { a with s2 := some si }
  | _ => { a with s3 := some si }

def HalfAsg.setP (a : HalfAsg) (v : Fin 4) (pi : ℕ) : HalfAsg :=
  match v.val with
  | 0 => { a with p0 := some pi }
  | 1 => { a with p1 := some pi }
  | 2 => { a with p2 := some pi }
  | _ => { a with p3 := some pi }

def HalfAsg.matches (a : HalfAsg) (sVal : Fin 4 → Fin 11) (pVal : Fin 4 → Fin 9) : Prop :=
  (∀ v : Fin 4, ∀ si, a.getS v = some si → si = (sVal v).val) ∧
  (∀ v : Fin 4, ∀ pi, a.getP v = some pi → pi = (pVal v).val)

private theorem halfAsg_matches_setS {a : HalfAsg} {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hm : a.matches sVal pVal) (v : Fin 4) :
    (a.setS v (sVal v).val).matches sVal pVal := by
  constructor
  · intro w si hget
    fin_cases v <;> fin_cases w <;> simp [HalfAsg.setS, HalfAsg.getS] at hget ⊢
    all_goals first | exact hget.symm | exact hm.1 _ _ hget
  · intro w pi hget
    fin_cases v <;> fin_cases w <;> simp [HalfAsg.setS, HalfAsg.getP] at hget ⊢
    all_goals exact hm.2 _ _ hget

private theorem halfAsg_matches_setP {a : HalfAsg} {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hm : a.matches sVal pVal) (v : Fin 4) :
    (a.setP v (pVal v).val).matches sVal pVal := by
  constructor
  · intro w si hget
    fin_cases v <;> fin_cases w <;> simp [HalfAsg.setP, HalfAsg.getS] at hget ⊢
    all_goals exact hm.1 _ _ hget
  · intro w pi hget
    fin_cases v <;> fin_cases w <;> simp [HalfAsg.setP, HalfAsg.getP] at hget ⊢
    all_goals first | exact hget.symm | exact hm.2 _ _ hget

/-- Desubstitute a single fragment `f` under full half-variable assignment `a`. -/
def desubSFrag (a : HalfAsg) (f : SFrag) : Option SFrag :=
  let rec goGaps : List (Fin 4) → List (List Bool) → Option (List (List Bool))
    | [_], [] => some []
    | u :: w :: rest, g :: gs =>
      match a.getP u, a.getS w with
      | some pi, some si =>
        match sigmaPP[pi]?, sigmaPS[si]? with
        | some p, some s =>
          match decodeSigma (p ++ g ++ s) with
          | some d => (goGaps (w :: rest) gs).map (d :: ·)
          | none => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  match f.vars.head?, f.vars.getLast? with
  | some v0, some vk =>
    match a.getS v0, a.getP vk with
    | some si, some pi =>
      match sigmaPS[si]?, sigmaPP[pi]? with
      | some s0, some pk =>
        match weakLcovSigma (f.l ++ s0), weakRcovSigma (pk ++ f.r), goGaps f.vars f.gaps with
        | some nl, some nr, some ngaps => some ⟨f.vars, ngaps, nl, nr⟩
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def desubSState (a : HalfAsg) (st : SState) : Option SState :=
  let rec go : List SFrag → Option (List SFrag)
    | [] => some []
    | f :: fs =>
      match desubSFrag a f with
      | none => none
      | some f' => (go fs).map (f' :: ·)
  (go st.frags).map fun fs => ⟨fs, 0⟩

/-- Witnessed half-variable desubstitution decision tree (handles BOTH full desub and early-long-dead!). -/
inductive DesubTree where
  | deadLcov (fi : ℕ) : DesubTree
  | deadRcov (fi : ℕ) : DesubTree
  | deadGap (fi q : ℕ) : DesubTree
  | branchS (v : Fin 4) (children : List DesubTree) : DesubTree
  | branchP (v : Fin 4) (children : List DesubTree) : DesubTree
  | done (sw : SubWit) : DesubTree

mutual
def checkDesubTree (tbl : BinMap SState) (st : SState) : HalfAsg → DesubTree → Bool
  | a, .deadLcov fi =>
    match st.frags[fi]? with
    | none => false
    | some f =>
      match f.vars.head? with
      | none => false
      | some v0 =>
        hasBit4 st.lmask v0 &&
        match a.getS v0 with
        | some si =>
          match sigmaPS[si]? with
          | some s0 => (weakLcovSigma (f.l ++ s0)).isNone
          | none => false
        | none => false
  | a, .deadRcov fi =>
    match st.frags[fi]? with
    | none => false
    | some f =>
      decide (f.gaps.length + 1 == f.vars.length) &&
      match f.vars.getLast? with
      | none => false
      | some vk =>
        hasBit4 st.lmask vk &&
        match a.getP vk with
        | some pi =>
          match sigmaPP[pi]? with
          | some pk => (weakRcovSigma (pk ++ f.r)).isNone
          | none => false
        | none => false
  | a, .deadGap fi q =>
    match st.frags[fi]? with
    | none => false
    | some f =>
      decide (f.gaps.length + 1 == f.vars.length) &&
      match f.vars[q]?, f.vars[q + 1]?, f.gaps[q]? with
      | some u, some w, some g =>
        hasBit4 st.lmask u && hasBit4 st.lmask w &&
        match a.getP u, a.getS w with
        | some pi, some si =>
          match sigmaPP[pi]?, sigmaPS[si]? with
          | some p, some s => (decodeSigma (p ++ g ++ s)).isNone
          | _, _ => false
        | _, _ => false
      | _, _, _ => false
  | a, .branchS v chs =>
    hasBit4 st.lmask v && (chs.length == 11) && checkDesubChildren tbl st a v true 0 chs
  | a, .branchP v chs =>
    hasBit4 st.lmask v && (chs.length == 9) && checkDesubChildren tbl st a v false 0 chs
  | a, .done sw =>
    ((List.finRange 4).any fun v => hasBit4 (stateActiveMask st) v) &&
    ((List.finRange 4).all fun v => !hasBit4 (stateActiveMask st) v || hasBit4 st.lmask v) &&
    match desubSState a st with
    | some st' => checkSub tbl st' sw false
    | none => false

def checkDesubChildren (tbl : BinMap SState) (st : SState) (a : HalfAsg) (v : Fin 4) (isS : Bool) :
    ℕ → List DesubTree → Bool
  | _, [] => true
  | idx, ch :: rest =>
    checkDesubTree tbl st (if isS then a.setS v idx else a.setP v idx) ch &&
    checkDesubChildren tbl st a v isS (idx + 1) rest
end

/-- Core lemma: extract codeword boundaries around the first variable, last variable, and every
adjacent pair `(u, g, w)` in `f.l ++ evalSBody h f.vars f.gaps ++ f.r`. -/
private theorem evalSBody_head_split (h : Fin 4 → List Bool) {v : Fin 4} {vs : List (Fin 4)}
    {gs : List (List Bool)} :
    ∃ suf, evalSBody h (v :: vs) gs = h v ++ suf := by
  cases vs with
  | nil => exact ⟨[], by simp [evalSBody]⟩
  | cons v2 vs' =>
    cases gs with
    | nil => exact ⟨[], by simp [evalSBody]⟩
    | cons g gs' => exact ⟨g ++ evalSBody h (v2 :: vs') gs', by simp [evalSBody, List.append_assoc]⟩

private theorem evalSBody_last_split (h : Fin 4 → List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (vk : Fin 4),
      gs.length + 1 = vs.length → vs.getLast? = some vk →
      ∃ pref, evalSBody h vs gs = pref ++ h vk := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hlast; cases hlast
  | cons v rest ih =>
    intro gs vk hlen hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨[], by simp [evalSBody]⟩
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g gs' =>
        have hlast' : (v2 :: vs').getLast? = some vk := by simpa using hlast
        rcases ih gs' vk (by simp at hlen ⊢; omega) hlast' with ⟨pref, hpref⟩
        exact ⟨h v ++ g ++ pref, by simp [evalSBody, hpref, List.append_assoc]⟩

private theorem evalSBody_gap_split (h : Fin 4 → List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (q : ℕ) (u w : Fin 4) (g : List Bool),
      gs.length + 1 = vs.length →
      vs[q]? = some u → vs[q + 1]? = some w → gs[q]? = some g →
      ∃ pref suf, evalSBody h vs gs = pref ++ h u ++ g ++ h w ++ suf := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ _ _ hu; simp at hu
  | cons v rest ih =>
    intro gs q u w g hlen hu hw hg
    cases rest with
    | nil =>
      cases q with
      | zero => simp at hw
      | succ _ => simp at hu
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g0 gs' =>
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hu hw hg
          subst hu; subst hw; subst hg
          rcases evalSBody_head_split h (v := v2) (vs := vs') (gs := gs') with ⟨suf, hsuf⟩
          exact ⟨[], suf, by simp [evalSBody, hsuf, List.append_assoc]⟩
        | succ q' =>
          simp only [List.getElem?_cons_succ] at hu hw hg
          rcases ih gs' q' u w g (by simp at hlen ⊢; omega) hu hw hg with ⟨pref, suf, hsp⟩
          exact ⟨h v ++ g0 ++ pref, suf, by simp [evalSBody, hsp, List.append_assoc]⟩

/-- Desubstitution soundness for a single fragment `f` whose variables are all Long (`≥ 13`)
with decompositions `h v = sigmaPS[sVal v] ++ applyMorph fSigma (h' v) ++ sigmaPP[pVal v]`
aligned with codeword boundaries in every embedding. -/
private theorem desubSFrag_sound
    {h h' : Fin 4 → List Bool} {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    {a : HalfAsg} {f : SFrag}
    (hm : a.matches sVal pVal)
    (hdecomp : ∀ v ∈ f.vars,
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hsat : SatSFrag h f)
    {f' : SFrag} (hdes : desubSFrag a f = some f') :
    SatSFrag h' f' ∧ f'.vars = f.vars := by
  unfold desubSFrag at hdes
  cases hhd : f.vars.head? with
  | none => simp [hhd] at hdes
  | some v0 =>
    cases hlt : f.vars.getLast? with
    | none => simp [hhd, hlt] at hdes
    | some vk =>
      simp only [hhd, hlt] at hdes
      cases hgs : a.getS v0 with
      | none => simp [hgs] at hdes
      | some si0 =>
        cases hgp : a.getP vk with
        | none => simp [hgs, hgp] at hdes
        | some pik =>
          simp only [hgs, hgp] at hdes
          have hsi0 : si0 = (sVal v0).val := hm.1 v0 si0 hgs
          have hpik : pik = (pVal vk).val := hm.2 vk pik hgp
          subst hsi0; subst hpik
          have hgetPS : sigmaPS[(sVal v0).val]? = some sigmaPS[(sVal v0).val] :=
            List.getElem?_eq_getElem (sVal v0).isLt
          have hgetPP : sigmaPP[(pVal vk).val]? = some sigmaPP[(pVal vk).val] :=
            List.getElem?_eq_getElem (pVal vk).isLt
          simp only [hgetPS, hgetPP] at hdes
          cases hlc : weakLcovSigma (f.l ++ sigmaPS[(sVal v0).val]) with
          | none => simp [hlc] at hdes
          | some nl =>
            cases hrc : weakRcovSigma (sigmaPP[(pVal vk).val] ++ f.r) with
            | none => simp [hlc, hrc] at hdes
            | some nr =>
              cases hgg : desubSFrag.goGaps a f.vars f.gaps with
              | none => simp [hlc, hrc, hgg] at hdes
              | some ngaps =>
                simp only [hlc, hrc, hgg, Option.some.injEq] at hdes
                subst hdes
                refine ⟨?_, rfl⟩
                -- Show `evalSBody h f.vars f.gaps = s0 ++ applyMorph fSigma (evalSBody h' f.vars ngaps) ++ pk`
                have hbody_eq : ∀ (vs : List (Fin 4)) (gs ng : List (List Bool)) (a0 ak : Fin 4),
                    vs.head? = some a0 → vs.getLast? = some ak →
                    (∀ v ∈ vs, h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val]) →
                    desubSFrag.goGaps a vs gs = some ng →
                    evalSBody h vs gs =
                      sigmaPS[(sVal a0).val] ++ applyMorph fSigma (evalSBody h' vs ng) ++ sigmaPP[(pVal ak).val] := by
                  intro vs
                  induction vs with
                  | nil => intro _ _ _ _ h1; cases h1
                  | cons u rest ih =>
                    intro gs ng a0 ak h1 h2 hd hgo
                    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
                    cases rest with
                    | nil =>
                      simp only [List.getLast?_singleton, Option.some.injEq] at h2; subst h2
                      cases gs with
                      | cons _ _ => simp [desubSFrag.goGaps] at hgo
                      | nil =>
                        simp only [desubSFrag.goGaps, Option.some.injEq] at hgo; subst hgo
                        simpa [evalSBody] using hd u List.mem_cons_self
                    | cons w ws =>
                      cases gs with
                      | nil => simp [desubSFrag.goGaps] at hgo
                      | cons g gs' =>
                        unfold desubSFrag.goGaps at hgo
                        cases hpu : a.getP u with
                        | none => simp [hpu] at hgo
                        | some piu =>
                          cases hsw : a.getS w with
                          | none => simp [hpu, hsw] at hgo
                          | some siw =>
                            have hpiu : piu = (pVal u).val := hm.2 u piu hpu
                            have hsiw : siw = (sVal w).val := hm.1 w siw hsw
                            subst hpiu; subst hsiw
                            have hgP : sigmaPP[(pVal u).val]? = some sigmaPP[(pVal u).val] :=
                              List.getElem?_eq_getElem (pVal u).isLt
                            have hgS : sigmaPS[(sVal w).val]? = some sigmaPS[(sVal w).val] :=
                              List.getElem?_eq_getElem (sVal w).isLt
                            simp only [hpu, hsw, hgP, hgS] at hgo
                            cases hdec : decodeSigma (sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal w).val]) with
                            | none => rw [hdec] at hgo; cases hgo
                            | some d =>
                              rw [hdec] at hgo
                              cases hgo' : desubSFrag.goGaps a (w :: ws) gs' with
                              | none => rw [hgo'] at hgo; cases hgo
                              | some ng' =>
                                simp only [hgo', Option.map_some, Option.some.injEq] at hgo
                                subst hgo
                                have hd_parse : applyMorph fSigma d = sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal w).val] := by
                                  unfold decodeSigma at hdec
                                  cases hp : parseSigma (sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal w).val]) with
                                  | none => rw [hp] at hdec; cases hdec
                                  | some d' =>
                                    rw [hp] at hdec
                                    by_cases hin : inSigmaF d' = true
                                    · simp only [hin, ↓reduceIte, Option.some.injEq] at hdec
                                      subst hdec; exact parseSigma_sound hp
                                    · simp [hin] at hdec
                                have hlast' : (w :: ws).getLast? = some ak := by simpa using h2
                                have htail := ih gs' ng' w ak rfl hlast'
                                  (fun v hv => hd v (List.mem_cons_of_mem _ hv)) hgo'
                                have hhead := hd u List.mem_cons_self
                                simp only [evalSBody, applyMorph_append, hhead, htail, hd_parse, List.append_assoc]
                have hbeq := hbody_eq f.vars f.gaps ngaps v0 vk hhd hlt (fun v hv => (hdecomp v hv).1) hgg
                -- Embed `f.l ++ evalSBody h f.vars f.gaps ++ f.r` inside `applyMorph fSigma w`
                rcases exists_iter_sigma_of_isFactorInf hsat with ⟨k, ⟨pref, suf, heq⟩⟩
                let w := iterMorph fSigma k [false]
                have hv0_mem : v0 ∈ f.vars := List.mem_of_head? hhd
                have hvk_mem : vk ∈ f.vars := List.mem_of_getLast? hlt
                -- Boundary at start of `h' v0` (pref.length + f.l.length + s0.length)
                have hb_start : IsBoundary fSigma w (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length) := by
                  cases hvs : f.vars with
                  | nil => rw [hvs] at hhd; cases hhd
                  | cons v0' vs' =>
                    rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
                    rcases evalSBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
                    have heq' : applyMorph fSigma w = (pref ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ suf) := by
                      rw [heq, hvs, hbsuf]; simp [List.append_assoc]
                    have h1 := ((hdecomp v0' hv0_mem).2 w (pref ++ f.l) (bsuf ++ f.r ++ suf) heq').1
                    simpa [List.length_append, Nat.add_assoc] using h1
                -- Boundary at end of `h' vk` (pref.length + f.l.length + s0.length + |fSigma (evalSBody h' f.vars ngaps)|)
                have hb_end : IsBoundary fSigma w
                    (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length +
                      (applyMorph fSigma (evalSBody h' f.vars ngaps)).length) := by
                  have hflen_ok : f.gaps.length + 1 = f.vars.length := by
                    have aux : ∀ (vs : List (Fin 4)) (gs ng : List (List Bool)),
                        desubSFrag.goGaps a vs gs = some ng → gs.length + 1 = vs.length := by
                      intro vs; induction vs with
                      | nil => intro _ _ h; simp [desubSFrag.goGaps] at h
                      | cons u rest ih =>
                        intro gs ng h
                        cases rest with
                        | nil => cases gs <;> simp [desubSFrag.goGaps] at h ⊢
                        | cons w' ws' =>
                          cases gs with
                          | nil => simp [desubSFrag.goGaps] at h
                          | cons g gs' =>
                            unfold desubSFrag.goGaps at h
                            cases hpu : a.getP u with
                            | none => simp [hpu] at h
                            | some piu =>
                              cases hsw : a.getS w' with
                              | none => simp [hpu, hsw] at h
                              | some siw =>
                                simp only [hpu, hsw] at h
                                cases hgP : sigmaPP[piu]? with
                                | none => simp [hgP] at h
                                | some pp =>
                                  cases hgS : sigmaPS[siw]? with
                                  | none => simp [hgP, hgS] at h
                                  | some ps =>
                                    simp only [hgP, hgS] at h
                                    cases hd' : decodeSigma (pp ++ g ++ ps) with
                                    | none => rw [hd'] at h; cases h
                                    | some d =>
                                      rw [hd'] at h
                                      cases hr : desubSFrag.goGaps a (w' :: ws') gs' with
                                      | none => rw [hr] at h; cases h
                                      | some ng' =>
                                        have := ih gs' ng' hr
                                        simp only [List.length_cons] at this ⊢; omega
                    exact aux f.vars f.gaps ngaps hgg
                  rcases evalSBody_last_split h f.vars f.gaps vk hflen_ok hlt with ⟨bpref, hbpref⟩
                  have heq' : applyMorph fSigma w = (pref ++ f.l ++ bpref) ++ h vk ++ (f.r ++ suf) := by
                    rw [heq, hbpref]; simp [List.append_assoc]
                  have h2 := ((hdecomp vk hvk_mem).2 w (pref ++ f.l ++ bpref) (f.r ++ suf) heq').2
                  have hlen_body : (bpref ++ h vk).length =
                      (sigmaPS[(sVal v0).val]).length + (applyMorph fSigma (evalSBody h' f.vars ngaps)).length +
                      (sigmaPP[(pVal vk).val]).length := by
                    rw [← hbpref, hbeq]; simp [Nat.add_assoc]
                  have hvk_len : (h vk).length =
                      (sigmaPS[(sVal vk).val]).length + (applyMorph fSigma (h' vk)).length +
                      (sigmaPP[(pVal vk).val]).length := by
                    rw [(hdecomp vk hvk_mem).1]; simp [Nat.add_assoc]
                  have hpos_eq : (pref ++ f.l ++ bpref).length + (sigmaPS[(sVal vk).val]).length +
                      (applyMorph fSigma (h' vk)).length =
                      pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length +
                      (applyMorph fSigma (evalSBody h' f.vars ngaps)).length := by
                    simp only [List.length_append] at hlen_body ⊢; omega
                  rwa [hpos_eq] at h2
                -- Extract `w = w₁ ++ w_mid ++ w₂`, prove `w_mid = evalSBody h' f.vars ngaps`,
                -- and apply `weakLcovSigma_sound` / `weakRcovSigma_sound` to `w₁` / `w₂`!
                rcases boundary_slice fSigma_nonempty (by omega) hb_start hb_end with
                  ⟨w₁, w_mid, w₂, hw_eq, hl1, hl2, hmid_eq⟩
                have hslice : ((applyMorph fSigma w).drop (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length)).take
                    (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length +
                      (applyMorph fSigma (evalSBody h' f.vars ngaps)).length -
                      (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length)) =
                    applyMorph fSigma (evalSBody h' f.vars ngaps) := by
                  have hsub : pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length +
                      (applyMorph fSigma (evalSBody h' f.vars ngaps)).length -
                      (pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length) =
                      (applyMorph fSigma (evalSBody h' f.vars ngaps)).length := by omega
                  rw [hsub]
                  have heq_f : applyMorph fSigma w =
                      (pref ++ f.l ++ sigmaPS[(sVal v0).val]) ++
                      (applyMorph fSigma (evalSBody h' f.vars ngaps) ++
                       (sigmaPP[(pVal vk).val] ++ f.r ++ suf)) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have hplen : (pref ++ f.l ++ sigmaPS[(sVal v0).val]).length =
                      pref.length + f.l.length + (sigmaPS[(sVal v0).val]).length := by simp [Nat.add_assoc]
                  rw [heq_f, ← hplen, List.drop_left, List.take_left]
                rw [hslice] at hmid_eq
                have hwmid : w_mid = evalSBody h' f.vars ngaps := applyMorph_fSigma_injective hmid_eq
                subst hwmid
                have hw₁_fac : IsFactorInf w₁ W_sigma :=
                  isFactorInf_W_sigma_of_iter (n := k) ⟨[], evalSBody h' f.vars ngaps ++ w₂, by simpa [w, List.append_assoc] using hw_eq⟩
                have hw₂_fac : IsFactorInf w₂ W_sigma :=
                  isFactorInf_W_sigma_of_iter (n := k) ⟨w₁ ++ evalSBody h' f.vars ngaps, [], by simpa [w, List.append_assoc] using hw_eq⟩
                have hl_suf : f.l ++ sigmaPS[(sVal v0).val] <:+ applyMorph fSigma w₁ := by
                  have heq_f : applyMorph fSigma w =
                      (pref ++ (f.l ++ sigmaPS[(sVal v0).val])) ++
                      (applyMorph fSigma (evalSBody h' f.vars ngaps) ++ sigmaPP[(pVal vk).val] ++ f.r ++ suf) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have htake := congrArg (List.take (applyMorph fSigma w₁).length) heq_f
                  have hwt : (applyMorph fSigma w).take (applyMorph fSigma w₁).length = applyMorph fSigma w₁ := by
                    rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, List.take_left]
                  rw [hwt] at htake
                  have hlenL : (pref ++ (f.l ++ sigmaPS[(sVal v0).val])).length = (applyMorph fSigma w₁).length := by
                    rw [hl1]; simp [Nat.add_assoc]
                  rw [← hlenL, List.take_left] at htake
                  exact ⟨pref, htake.symm⟩
                have hr_pref : sigmaPP[(pVal vk).val] ++ f.r <+: applyMorph fSigma w₂ := by
                  have heq_f : applyMorph fSigma w =
                      (pref ++ f.l ++ sigmaPS[(sVal v0).val] ++ applyMorph fSigma (evalSBody h' f.vars ngaps)) ++
                      ((sigmaPP[(pVal vk).val] ++ f.r) ++ suf) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have hdrop := congrArg (List.drop (applyMorph fSigma (w₁ ++ evalSBody h' f.vars ngaps)).length) heq_f
                  have hwd : (applyMorph fSigma w).drop (applyMorph fSigma (w₁ ++ evalSBody h' f.vars ngaps)).length =
                      applyMorph fSigma w₂ := by
                    have hw_app : applyMorph fSigma w =
                        applyMorph fSigma (w₁ ++ evalSBody h' f.vars ngaps) ++ applyMorph fSigma w₂ := by
                      rw [hw_eq, applyMorph_append]
                    rw [hw_app, List.drop_left]
                  rw [hwd] at hdrop
                  have hlenR : (pref ++ f.l ++ sigmaPS[(sVal v0).val] ++ applyMorph fSigma (evalSBody h' f.vars ngaps)).length =
                      (applyMorph fSigma (w₁ ++ evalSBody h' f.vars ngaps)).length := by
                    rw [hl2]; simp [Nat.add_assoc]
                  rw [← hlenR, List.drop_left] at hdrop
                  exact ⟨suf, hdrop.symm⟩
                rcases weakLcovSigma_sound hw₁_fac hl_suf with ⟨nl', hnl'_eq, ⟨w₁p, hw₁p⟩⟩
                rcases weakRcovSigma_sound hw₂_fac hr_pref with ⟨nr', hnr'_eq, ⟨w₂s, hw₂s⟩⟩
                have hnl : nl' = nl := Option.some.inj (hnl'_eq.symm.trans hlc)
                have hnr : nr' = nr := Option.some.inj (hnr'_eq.symm.trans hrc)
                subst hnl; subst hnr
                apply isFactorInf_W_sigma_of_iter (n := k)
                refine ⟨w₁p, w₂s, ?_⟩
                change w = _
                rw [hw_eq, ← hw₁p, ← hw₂s]
                simp [List.append_assoc]

private theorem checkDesubTree_deadLcov_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matches sVal pVal)
    (hchk : checkDesubTree tbl st a (.deadLcov fi) = true) : False := by
  unfold checkDesubTree at hchk
  cases hf : st.frags[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf] at hchk
    cases hhd : f.vars.head? with
    | none => simp [hhd] at hchk
    | some v0 =>
      simp only [hhd, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hlv0, hrest⟩
      cases hgs : a.getS v0 with
      | none => simp [hgs] at hrest
      | some si =>
        have hsi : si = (sVal v0).val := hm.1 v0 si hgs
        subst hsi
        have hgPS : sigmaPS[(sVal v0).val]? = some sigmaPS[(sVal v0).val] :=
          List.getElem?_eq_getElem (sVal v0).isLt
        simp only [hgs, hgPS, Option.isNone_iff_eq_none] at hrest
        have hsat := hfrags f (List.mem_of_getElem? hf)
        rcases exists_iter_sigma_of_isFactorInf hsat with ⟨k, ⟨pref, suf, heq⟩⟩
        let w := iterMorph fSigma k [false]
        cases hvs : f.vars with
        | nil => rw [hvs] at hhd; cases hhd
        | cons v0' vs' =>
          rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
          rcases evalSBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
          have heq' : applyMorph fSigma w = (pref ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ suf) := by
            rw [heq, hvs, hbsuf]; simp [List.append_assoc]
          have hdecomp := hlong v0' hlv0
          have hb := (hdecomp.2.2.2 w (pref ++ f.l) (bsuf ++ f.r ++ suf) heq').1
          rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
          have hw₁_fac : IsFactorInf w₁ W_sigma :=
            isFactorInf_W_sigma_of_iter (n := k) ⟨[], w₂, by simpa [w] using hw_eq⟩
          have hl_suf : f.l ++ sigmaPS[(sVal v0').val] <:+ applyMorph fSigma w₁ := by
            have heq2 : applyMorph fSigma w =
                (pref ++ (f.l ++ sigmaPS[(sVal v0').val])) ++
                (applyMorph fSigma (h' v0') ++ sigmaPP[(pVal v0').val] ++ bsuf ++ f.r ++ suf) := by
              rw [heq', hdecomp.2.2.1]; simp [List.append_assoc]
            have ht := congrArg (List.take (applyMorph fSigma w₁).length) heq2
            have hwt : (applyMorph fSigma w).take (applyMorph fSigma w₁).length = applyMorph fSigma w₁ := by
              rw [hw_eq, applyMorph_append, List.take_left]
            rw [hwt] at ht
            have hlenL : (pref ++ (f.l ++ sigmaPS[(sVal v0').val])).length = (applyMorph fSigma w₁).length := by
              rw [hl1]; simp [Nat.add_assoc]
            rw [← hlenL, List.take_left] at ht
            exact ⟨pref, ht.symm⟩
          rcases weakLcovSigma_sound hw₁_fac hl_suf with ⟨_, hsome, _⟩
          rw [hsome] at hrest; cases hrest

private theorem checkDesubTree_deadRcov_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matches sVal pVal)
    (hchk : checkDesubTree tbl st a (.deadRcov fi) = true) : False := by
  unfold checkDesubTree at hchk
  cases hf : st.frags[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hlen_ok, hchk⟩
    cases hlt : f.vars.getLast? with
    | none => simp [hlt] at hchk
    | some vk =>
      simp only [hlt, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hlvk, hrest⟩
      cases hgp : a.getP vk with
      | none => simp [hgp] at hrest
      | some pi =>
        have hpi : pi = (pVal vk).val := hm.2 vk pi hgp
        subst hpi
        have hgPP : sigmaPP[(pVal vk).val]? = some sigmaPP[(pVal vk).val] :=
          List.getElem?_eq_getElem (pVal vk).isLt
        simp only [hgp, hgPP, Option.isNone_iff_eq_none] at hrest
        have hsat := hfrags f (List.mem_of_getElem? hf)
        rcases exists_iter_sigma_of_isFactorInf hsat with ⟨k, ⟨pref, suf, heq⟩⟩
        let w := iterMorph fSigma k [false]
        rcases evalSBody_last_split h f.vars f.gaps vk hlen_ok hlt with ⟨bpref, hbpref⟩
        have heq' : applyMorph fSigma w = (pref ++ f.l ++ bpref) ++ h vk ++ (f.r ++ suf) := by
          rw [heq, hbpref]; simp [List.append_assoc]
        have hdecomp := hlong vk hlvk
        have hb := (hdecomp.2.2.2 w (pref ++ f.l ++ bpref) (f.r ++ suf) heq').2
        rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
        have hw₂_fac : IsFactorInf w₂ W_sigma :=
          isFactorInf_W_sigma_of_iter (n := k) ⟨w₁, [], by simpa [w] using hw_eq⟩
        have hr_pref : sigmaPP[(pVal vk).val] ++ f.r <+: applyMorph fSigma w₂ := by
          have heq2 : applyMorph fSigma w =
              ((pref ++ f.l ++ bpref) ++ sigmaPS[(sVal vk).val] ++ applyMorph fSigma (h' vk)) ++
              ((sigmaPP[(pVal vk).val] ++ f.r) ++ suf) := by
            rw [heq', hdecomp.2.2.1]; simp [List.append_assoc]
          have hd := congrArg (List.drop (applyMorph fSigma w₁).length) heq2
          have hwd : (applyMorph fSigma w).drop (applyMorph fSigma w₁).length = applyMorph fSigma w₂ := by
            rw [hw_eq, applyMorph_append, List.drop_left]
          rw [hwd] at hd
          have hlenL : ((pref ++ f.l ++ bpref) ++ sigmaPS[(sVal vk).val] ++ applyMorph fSigma (h' vk)).length =
              (applyMorph fSigma w₁).length := by
            rw [hl1]; simp [Nat.add_assoc]
          rw [← hlenL, List.drop_left] at hd
          exact ⟨suf, hd.symm⟩
        rcases weakRcovSigma_sound hw₂_fac hr_pref with ⟨_, hsome, _⟩
        rw [hsome] at hrest; cases hrest

private theorem checkDesubTree_deadGap_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    {fi q : ℕ} {a : HalfAsg} (hm : a.matches sVal pVal)
    (hchk : checkDesubTree tbl st a (.deadGap fi q) = true) : False := by
  unfold checkDesubTree at hchk
  cases hf : st.frags[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hlen_ok, hchk⟩
    cases hu : f.vars[q]? with
    | none => simp [hu] at hchk
    | some u =>
      cases hv : f.vars[q + 1]? with
      | none => simp [hu, hv] at hchk
      | some v =>
        cases hg : f.gaps[q]? with
        | none => simp [hu, hv, hg] at hchk
        | some g =>
          simp only [hu, hv, hg, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hlu, hlv⟩, hrest⟩
          cases hgp : a.getP u with
          | none => simp [hgp] at hrest
          | some pi =>
            cases hgs : a.getS v with
            | none => simp [hgp, hgs] at hrest
            | some si =>
              have hpi : pi = (pVal u).val := hm.2 u pi hgp
              have hsi : si = (sVal v).val := hm.1 v si hgs
              subst hpi; subst hsi
              have hgPP : sigmaPP[(pVal u).val]? = some sigmaPP[(pVal u).val] :=
                List.getElem?_eq_getElem (pVal u).isLt
              have hgPS : sigmaPS[(sVal v).val]? = some sigmaPS[(sVal v).val] :=
                List.getElem?_eq_getElem (sVal v).isLt
              simp only [hgp, hgs, hgPP, hgPS, Option.isNone_iff_eq_none] at hrest
              have hsat := hfrags f (List.mem_of_getElem? hf)
              rcases exists_iter_sigma_of_isFactorInf hsat with ⟨k, ⟨pref, suf, heq⟩⟩
              let w := iterMorph fSigma k [false]
              rcases evalSBody_gap_split h f.vars f.gaps q u v g hlen_ok hu hv hg with ⟨bpref, bsuf, hsp⟩
              have hdu := hlong u hlu
              have hdv := hlong v hlv
              have heq_u : applyMorph fSigma w = (pref ++ f.l ++ bpref) ++ h u ++ (g ++ h v ++ bsuf ++ f.r ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have heq_v : applyMorph fSigma w = (pref ++ f.l ++ bpref ++ h u ++ g) ++ h v ++ (bsuf ++ f.r ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have hb1 := (hdu.2.2.2 w _ _ heq_u).2
              have hb2 := (hdv.2.2.2 w _ _ heq_v).1
              have hlen_u : (h u).length =
                  (sigmaPS[(sVal u).val]).length + (applyMorph fSigma (h' u)).length + (sigmaPP[(pVal u).val]).length := by
                rw [hdu.2.2.1]; simp [Nat.add_assoc]
              have hle_pos : (pref ++ f.l ++ bpref).length + (sigmaPS[(sVal u).val]).length +
                  (applyMorph fSigma (h' u)).length ≤
                  (pref ++ f.l ++ bpref ++ h u ++ g).length + (sigmaPS[(sVal v).val]).length := by
                simp only [List.length_append]; omega
              rcases boundary_slice fSigma_nonempty hle_pos hb1 hb2 with
                ⟨w₁, w_mid, w₂, hw_eq, _, _, hmid_eq⟩
              have hslice_gap : ((applyMorph fSigma w).drop
                  ((pref ++ f.l ++ bpref).length + (sigmaPS[(sVal u).val]).length + (applyMorph fSigma (h' u)).length)).take
                  ((pref ++ f.l ++ bpref ++ h u ++ g).length + (sigmaPS[(sVal v).val]).length -
                    ((pref ++ f.l ++ bpref).length + (sigmaPS[(sVal u).val]).length + (applyMorph fSigma (h' u)).length)) =
                  sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal v).val] := by
                have heq_mid : applyMorph fSigma w =
                    ((pref ++ f.l ++ bpref) ++ sigmaPS[(sVal u).val] ++ applyMorph fSigma (h' u)) ++
                    ((sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal v).val]) ++
                     (applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ++ bsuf ++ f.r ++ suf)) := by
                  rw [heq_u, hdu.2.2.1, hdv.2.2.1]; simp [List.append_assoc]
                have hlp : ((pref ++ f.l ++ bpref) ++ sigmaPS[(sVal u).val] ++ applyMorph fSigma (h' u)).length =
                    (pref ++ f.l ++ bpref).length + (sigmaPS[(sVal u).val]).length + (applyMorph fSigma (h' u)).length := by
                  simp [Nat.add_assoc]
                have hlg : (pref ++ f.l ++ bpref ++ h u ++ g).length + (sigmaPS[(sVal v).val]).length -
                    ((pref ++ f.l ++ bpref).length + (sigmaPS[(sVal u).val]).length + (applyMorph fSigma (h' u)).length) =
                    (sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal v).val]).length := by
                  simp only [List.length_append]; omega
                rw [hlg, heq_mid, ← hlp, List.drop_left, List.take_left]
              rw [hslice_gap] at hmid_eq
              have hwmid_fac : IsFactorInf w_mid W_sigma :=
                isFactorInf_W_sigma_of_iter (n := k) ⟨w₁, w₂, by simpa [w] using hw_eq⟩
              have hdec : decodeSigma (sigmaPP[(pVal u).val] ++ g ++ sigmaPS[(sVal v).val]) = some w_mid := by
                simp only [decodeSigma, ← hmid_eq, parseSigma_applyMorph,
                  isFactorInf_W_sigma_imp_inSigmaF hwmid_fac, ↓reduceIte]
              rw [hdec] at hrest; cases hrest

private theorem checkDesubTree_done_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p')
    {sw : SubWit} {a : HalfAsg} (hm : a.matches sVal pVal)
    (hchk : checkDesubTree tbl st a (.done sw) = true) : False := by
  unfold checkDesubTree at hchk
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨v_act, hv_act⟩, hall_long⟩, hdes_sub⟩
  cases hdes : desubSState a st with
  | none => simp [hdes] at hdes_sub
  | some st' =>
    simp only [hdes] at hdes_sub
    -- Prove every fragment in `st'` is satisfied by `h'`, and `stateActiveMask st' = stateActiveMask st`!
    have hlong_act : ∀ v : Fin 4, hasBit4 (stateActiveMask st) v = true → hasBit4 st.lmask v = true := by
      intro v hv
      rcases hall_long v with hna | hl
      · rw [hv] at hna; cases hna
      · exact hl
    have haux : ∀ (fs fs' : List SFrag),
        (∀ f ∈ fs, SatSFrag h f) →
        (∀ f ∈ fs, ∀ v ∈ f.vars, hasBit4 st.lmask v = true) →
        desubSState.go a fs = some fs' →
        (∀ f' ∈ fs', SatSFrag h' f') ∧
        (∀ v : Fin 4, (∃ f' ∈ fs', v ∈ f'.vars) ↔ (∃ f ∈ fs, v ∈ f.vars)) := by
      intro fs
      induction fs with
      | nil =>
        intro fs' _ _ hgo; simp only [desubSState.go, Option.some.injEq] at hgo; subst hgo
        exact ⟨by simp, by simp⟩
      | cons f fs ih =>
        intro fs' hsat_fs hlm_fs hgo
        unfold desubSState.go at hgo
        cases hdf : desubSFrag a f with
        | none => simp [hdf] at hgo
        | some f0 =>
          cases hgo' : desubSState.go a fs with
          | none => simp [hdf, hgo'] at hgo
          | some fs0 =>
            simp only [hdf, hgo', Option.map_some, Option.some.injEq] at hgo
            subst hgo
            have hf0 := desubSFrag_sound hm
              (fun v hv => let d := hlong v (hlm_fs f List.mem_cons_self v hv); ⟨d.2.2.1, d.2.2.2⟩)
              (hsat_fs f List.mem_cons_self) hdf
            have htail := ih fs0 (fun g hg => hsat_fs g (List.mem_cons_of_mem _ hg))
              (fun g hg => hlm_fs g (List.mem_cons_of_mem _ hg)) hgo'
            refine ⟨?_, ?_⟩
            · intro g hg; simp only [List.mem_cons] at hg
              rcases hg with rfl | hg'
              · exact hf0.1
              · exact htail.1 g hg'
            · intro v
              constructor
              · rintro ⟨g, hg, hv⟩; simp only [List.mem_cons] at hg
                rcases hg with rfl | hg'
                · exact ⟨f, List.mem_cons_self, hf0.2 ▸ hv⟩
                · rcases (htail.2 v).mp ⟨g, hg', hv⟩ with ⟨g', hg'', hv'⟩
                  exact ⟨g', List.mem_cons_of_mem _ hg'', hv'⟩
              · rintro ⟨g, hg, hv⟩; simp only [List.mem_cons] at hg
                rcases hg with rfl | hg'
                · exact ⟨f0, List.mem_cons_self, hf0.2.symm ▸ hv⟩
                · rcases (htail.2 v).mpr ⟨g, hg', hv⟩ with ⟨g', hg'', hv'⟩
                  exact ⟨g', List.mem_cons_of_mem _ hg'', hv'⟩
    unfold desubSState at hdes
    cases hgo : desubSState.go a st.frags with
    | none => simp [hgo] at hdes
    | some fs' =>
      simp only [hgo, Option.map_some, Option.some.injEq] at hdes
      subst hdes
      have hres := haux st.frags fs' hfrags
        (fun f hf v hv => hlong_act v ((hasBit4_stateActiveMask st v).mpr ⟨f, hf, hv⟩)) hgo
      -- Define total nonempty `h''` agreeing with `h'` on active vars
      let h'' : Fin 4 → List Bool := fun v =>
        if hasBit4 (stateActiveMask st) v then h' v else [false]
      have h''_ne : ∀ v, h'' v ≠ [] := by
        intro v; dsimp [h'']; split
        · rename_i hva; exact (hlong v (hlong_act v hva)).1
        · decide
      have h''_sat : ∀ f' ∈ fs', SatSFrag h'' f' := by
        intro f' hf'
        have hagree : ∀ v ∈ f'.vars, h'' v = h' v := by
          intro v hv
          have hva : hasBit4 (stateActiveMask st) v = true :=
            (hasBit4_stateActiveMask st v).mpr ((hres.2 v).mp ⟨f', hf', hv⟩)
          simp [h'', hva]
        have hbeq : ∀ (vs : List (Fin 4)) (gs : List (List Bool)),
            (∀ v ∈ vs, h'' v = h' v) → evalSBody h'' vs gs = evalSBody h' vs gs := by
          intro vs; induction vs with
          | nil => intro _ _; rfl
          | cons v vs ih =>
            intro gs hag; cases vs with
            | nil => exact hag v List.mem_cons_self
            | cons v2 vs' =>
              cases gs with
              | nil => exact hag v List.mem_cons_self
              | cons g gs' =>
                simp only [evalSBody]
                rw [hag v List.mem_cons_self, ih gs' (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
        unfold SatSFrag
        rw [hbeq f'.vars f'.gaps hagree]
        exact hres.1 f' hf'
      have hmeas_lt : stateMeasure ⟨fs', 0⟩ h'' < stateMeasure st h := by
        unfold stateMeasure
        have hact_eq : ∀ v : Fin 4,
            hasBit4 (stateActiveMask ⟨fs', 0⟩) v = hasBit4 (stateActiveMask st) v := by
          intro v
          cases h1 : hasBit4 (stateActiveMask ⟨fs', 0⟩) v with
          | true =>
            exact ((hasBit4_stateActiveMask st v).mpr ((hres.2 v).mp ((hasBit4_stateActiveMask ⟨fs', 0⟩ v).mp h1))).symm
          | false =>
            cases h2 : hasBit4 (stateActiveMask st) v with
            | false => rfl
            | true =>
              have := (hasBit4_stateActiveMask ⟨fs', 0⟩ v).mpr ((hres.2 v).mpr ((hasBit4_stateActiveMask st v).mp h2))
              rw [h1] at this; cases this
        apply Finset.sum_lt_sum
        · intro v _
          rw [hact_eq v]
          by_cases hva : hasBit4 (stateActiveMask st) v = true
          · simp only [hva, ↓reduceIte, h'']
            exact Nat.le_of_lt (hlong v (hlong_act v hva)).2.1
          · simp [hva]
        · refine ⟨v_act, Finset.mem_univ v_act, ?_⟩
          rw [hact_eq v_act]
          simp only [hv_act, ↓reduceIte, h'']
          exact (hlong v_act (hlong_act v_act hv_act)).2.1
      have hl0 : ∀ v : Fin 4, hasBit4 0 v = true → 13 ≤ (h'' v).length := by
        intro v hv; fin_cases v <;> simp [hasBit4] at hv
      exact checkSub_sound hdes_sub h''_ne hl0 h''_sat
        (fun tgt hget p' hp' => htgt_dead sw.target tgt hget p' (Nat.lt_of_le_of_lt hp' hmeas_lt))

mutual
/-- Soundness of `checkDesubTree` under any valid assignment `h` whose Long variables carry
their synchronized decompositions `(sVal, pVal, h')`. -/
theorem checkDesubTree_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p') :
    ∀ (dt : DesubTree) (a : HalfAsg), a.matches sVal pVal → checkDesubTree tbl st a dt = true → False
  | .deadLcov _, _, hm, hchk => checkDesubTree_deadLcov_sound hlong hfrags hm hchk
  | .deadRcov _, _, hm, hchk => checkDesubTree_deadRcov_sound hlong hfrags hm hchk
  | .deadGap _ _, _, hm, hchk => checkDesubTree_deadGap_sound hlong hfrags hm hchk
  | .done _, _, hm, hchk => checkDesubTree_done_sound hlong hfrags htgt_dead hm hchk
  | .branchS v chs, a, hm, hchk => by
    unfold checkDesubTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, hlen⟩, hchs⟩
    exact checkDesubChildren_sound hlong hfrags htgt_dead v true 0 chs a hm hchs (by simp; omega)
  | .branchP v chs, a, hm, hchk => by
    unfold checkDesubTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, hlen⟩, hchs⟩
    exact checkDesubChildren_sound hlong hfrags htgt_dead v false 0 chs a hm hchs (by simp; omega)

private theorem checkDesubChildren_sound
    {tbl : BinMap SState} {st : SState} {h h' : Fin 4 → List Bool}
    {sVal : Fin 4 → Fin 11} {pVal : Fin 4 → Fin 9}
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
      ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
        IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length))
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p') :
    ∀ (v : Fin 4) (isS : Bool) (idx : ℕ) (chs : List DesubTree) (a : HalfAsg),
      a.matches sVal pVal →
      checkDesubChildren tbl st a v isS idx chs = true →
      (if isS then idx ≤ (sVal v).val ∧ (sVal v).val < idx + chs.length
       else idx ≤ (pVal v).val ∧ (pVal v).val < idx + chs.length) → False
  | _, isS, _, [], _, _, _, hb => by cases isS <;> simp at hb <;> omega
  | v, true, idx, ch :: rest, a, hm, hc, hb => by
    simp only [checkDesubChildren, Bool.and_eq_true] at hc
    simp only [↓reduceIte, List.length_cons] at hb
    by_cases heq : idx = (sVal v).val
    · subst heq
      exact checkDesubTree_sound hlong hfrags htgt_dead ch (a.setS v (sVal v).val)
        (halfAsg_matches_setS hm v) hc.1
    · exact checkDesubChildren_sound hlong hfrags htgt_dead v true (idx + 1) rest a hm hc.2
        (by simp; omega)
  | v, false, idx, ch :: rest, a, hm, hc, hb => by
    simp only [checkDesubChildren, Bool.and_eq_true] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hb
    by_cases heq : idx = (pVal v).val
    · subst heq
      exact checkDesubTree_sound hlong hfrags htgt_dead ch (a.setP v (pVal v).val)
        (halfAsg_matches_setP hm v) hc.1
    · exact checkDesubChildren_sound hlong hfrags htgt_dead v false (idx + 1) rest a hm hc.2
        (by simp; omega)
end

/-! ### Prefix/Suffix-Trie Freeze (`ShortTree`) & Full State Checker (`SigmaMove`) -/

/-- Witness for a concrete short value `h v = p` (`1 ≤ |p| ≤ 12`). -/
inductive HereWit where
  | deadFrag (fi : ℕ) : HereWit
  | sub (sw : SubWit) : HereWit
  | deadDesub (dt : DesubTree) : HereWit

/-- Witnessed prefix- or suffix-trie ruling out all short values `1 ≤ |h v| ≤ 12`. -/
inductive ShortTree where
  | pruneF12 : ShortTree
  | pruneL (fi gi : ℕ) : ShortTree
  | pruneR (fi gi : ℕ) : ShortTree
  | leaf (here : HereWit) : ShortTree
  | node (here : Option HereWit) (c0 c1 : ShortTree) : ShortTree

def checkHereWit (tbl : BinMap SState) (st : SState) (v : Fin 4) (p : List Bool) : HereWit → Bool
  | .deadFrag fi =>
    match st.frags[fi]? with
    | some f => (substSFrag f v p).isNone
    | none => false
  | .sub sw =>
    match substSState st v p with
    | some st' => checkSub tbl st' sw false
    | none => false
  | .deadDesub dt =>
    match substSState st v p with
    | some st' => checkDesubTree tbl st' {} dt
    | none => false

/-- Extract left context immediately preceding `v` in fragment `f` at index `gi`:
`gi = 0` checks `f.vars.head? = some v` (context `f.l`);
`gi = q + 1` checks `f.vars[q + 1]? = some v` (context `f.gaps[q]`). -/
def getLeftCtx (f : SFrag) (v : Fin 4) (gi : ℕ) : Option (List Bool) :=
  if gi == 0 then
    match f.vars.head? with
    | some v0 => if v0 == v then some f.l else none
    | none => none
  else
    let q := gi - 1
    if decide (f.gaps.length + 1 == f.vars.length) then
      match f.vars[q + 1]?, f.gaps[q]? with
      | some w, some g => if w == v then some g else none
      | _, _ => none
    else none

/-- Extract right context immediately following `v` in fragment `f` at index `gi`:
`gi = 0` checks `f.vars.getLast? = some v` (context `f.r`);
`gi = q + 1` checks `f.vars[q]? = some v` (context `f.gaps[q]`). -/
def getRightCtx (f : SFrag) (v : Fin 4) (gi : ℕ) : Option (List Bool) :=
  if gi == 0 then
    if decide (f.gaps.length + 1 == f.vars.length) then
      match f.vars.getLast? with
      | some vk => if vk == v then some f.r else none
      | none => none
    else none
  else
    let q := gi - 1
    if decide (f.gaps.length + 1 == f.vars.length) then
      match f.vars[q]?, f.gaps[q]? with
      | some u, some g => if u == v then some g else none
      | _, _ => none
    else none

def checkShortTree (tbl : BinMap SState) (st : SState) (v : Fin 4) (isPref : Bool) :
    List Bool → ShortTree → Bool
  | p, .pruneF12 => decide (p.length ≤ 12) && !sigma12Trie.mem p
  | p, .pruneL fi gi =>
    isPref &&
    match st.frags[fi]? with
    | some f =>
      match getLeftCtx f v gi with
      | some lc => !inSigmaF (lc ++ p)
      | none => false
    | none => false
  | p, .pruneR fi gi =>
    !isPref &&
    match st.frags[fi]? with
    | some f =>
      match getRightCtx f v gi with
      | some rc => !inSigmaF (p ++ rc)
      | none => false
    | none => false
  | p, .leaf here =>
    decide (p.length == 12) && checkHereWit tbl st v p here
  | p, .node here c0 c1 =>
    let okHere := match here with
      | none => p.isEmpty
      | some hw => checkHereWit tbl st v p hw
    let p0 := if isPref then p ++ [false] else false :: p
    let p1 := if isPref then p ++ [true] else true :: p
    okHere && checkShortTree tbl st v isPref p0 c0 && checkShortTree tbl st v isPref p1 c1

private theorem getLeftCtx_factor {h : Fin 4 → List Bool} {f : SFrag} {v : Fin 4} {gi : ℕ}
    {lc p : List Bool} (hsat : SatSFrag h f) (hctx : getLeftCtx f v gi = some lc)
    (hp : p <+: h v) : IsFactorInf (lc ++ p) W_sigma := by
  unfold getLeftCtx at hctx
  by_cases h0 : gi = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hctx
    cases hvs : f.vars with
    | nil => rw [hvs] at hctx; simp at hctx
    | cons v0 vs' =>
      rw [hvs] at hctx; simp only [List.head?_cons] at hctx
      by_cases hv : v0 = v
      · subst hv
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
        rcases evalSBody_head_split h (v := v0) (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
        rcases hp with ⟨pt, hpt⟩
        apply isFactorInf_of_isFactor _ hsat
        refine ⟨[], pt ++ bsuf ++ f.r, ?_⟩
        rw [hvs, hbsuf, ← hpt]; simp [List.append_assoc]
      · simp [beq_false_of_ne hv] at hctx
  · have hb0 : (gi == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hw : f.vars[gi - 1 + 1]? with
      | none => simp [hw] at hctx
      | some w =>
        cases hg : f.gaps[gi - 1]? with
        | none => simp [hw, hg] at hctx
        | some g =>
          simp only [hw, hg] at hctx
          by_cases hwv : w = v
          · subst hwv
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
            have hq_lt : gi - 1 < f.vars.length := by
              have := (List.getElem?_eq_some_iff.mp hg).1
              omega
            have hu : f.vars[gi - 1]? = some f.vars[gi - 1] := List.getElem?_eq_getElem hq_lt
            rcases evalSBody_gap_split h f.vars f.gaps (gi - 1) f.vars[gi - 1] w g hlen hu hw hg with
              ⟨bpref, bsuf, hsp⟩
            rcases hp with ⟨pt, hpt⟩
            apply isFactorInf_of_isFactor _ hsat
            refine ⟨f.l ++ bpref ++ h f.vars[gi - 1], pt ++ bsuf ++ f.r, ?_⟩
            rw [hsp, ← hpt]; simp [List.append_assoc]
          · simp [beq_false_of_ne hwv] at hctx
    · simp [beq_false_of_ne hlen] at hctx

private theorem getRightCtx_factor {h : Fin 4 → List Bool} {f : SFrag} {v : Fin 4} {gi : ℕ}
    {rc p : List Bool} (hsat : SatSFrag h f) (hctx : getRightCtx f v gi = some rc)
    (hp : p <:+ h v) : IsFactorInf (p ++ rc) W_sigma := by
  unfold getRightCtx at hctx
  by_cases h0 : gi = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hlt : f.vars.getLast? with
      | none => simp [hlt] at hctx
      | some vk =>
        simp only [hlt] at hctx
        by_cases hkv : vk = v
        · subst hkv
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
          rcases evalSBody_last_split h f.vars f.gaps vk hlen hlt with ⟨bpref, hbpref⟩
          rcases hp with ⟨pl, hpl⟩
          apply isFactorInf_of_isFactor _ hsat
          refine ⟨f.l ++ bpref ++ pl, [], ?_⟩
          rw [hbpref, ← hpl]; simp [List.append_assoc]
        · simp [beq_false_of_ne hkv] at hctx
    · simp [beq_false_of_ne hlen] at hctx
  · have hb0 : (gi == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hu : f.vars[gi - 1]? with
      | none => simp [hu] at hctx
      | some u =>
        cases hg : f.gaps[gi - 1]? with
        | none => simp [hu, hg] at hctx
        | some g =>
          simp only [hu, hg] at hctx
          by_cases huv : u = v
          · subst huv
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
            have hq_lt : gi - 1 + 1 < f.vars.length := by
              have := (List.getElem?_eq_some_iff.mp hg).1
              omega
            have hw : f.vars[gi - 1 + 1]? = some f.vars[gi - 1 + 1] := List.getElem?_eq_getElem hq_lt
            rcases evalSBody_gap_split h f.vars f.gaps (gi - 1) u f.vars[gi - 1 + 1] g hlen hu hw hg with
              ⟨bpref, bsuf, hsp⟩
            rcases hp with ⟨pl, hpl⟩
            apply isFactorInf_of_isFactor _ hsat
            refine ⟨f.l ++ bpref ++ pl, h f.vars[gi - 1 + 1] ++ bsuf ++ f.r, ?_⟩
            rw [hsp, ← hpl]; simp [List.append_assoc]
          · simp [beq_false_of_ne huv] at hctx
    · simp [beq_false_of_ne hlen] at hctx

private theorem var_isFactorInf_of_active {h : Fin 4 → List Bool} {st : SState} {v : Fin 4}
    (hwf : ∀ f ∈ st.frags, f.gaps.length + 1 = f.vars.length)
    (hact : hasBit4 (stateActiveMask st) v = true)
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f) : IsFactorInf (h v) W_sigma := by
  rcases (hasBit4_stateActiveMask st v).mp hact with ⟨f, hf, hv⟩
  have aux : ∀ (vs : List (Fin 4)) (gs : List (List Bool)),
      gs.length + 1 = vs.length → v ∈ vs → IsFactor (h v) (evalSBody h vs gs) := by
    intro vs
    induction vs with
    | nil => intro _ _ h0; cases h0
    | cons a rest ih =>
      intro gs hlen hmem
      simp only [List.mem_cons] at hmem
      cases rest with
      | nil =>
        rcases hmem with rfl | h0
        · exact ⟨[], [], by simp [evalSBody]⟩
        · cases h0
      | cons b bs =>
        cases gs with
        | nil => simp at hlen
        | cons g gs' =>
          rcases hmem with rfl | hmem'
          · exact ⟨[], g ++ evalSBody h (b :: bs) gs', by simp [evalSBody]⟩
          · rcases ih gs' (by simp at hlen ⊢; omega) hmem' with ⟨p, s, heq⟩
            exact ⟨h a ++ g ++ p, s, by simp [evalSBody, ← heq, List.append_assoc]⟩
  have hfac := aux f.vars f.gaps (hwf f hf) hv
  exact isFactorInf_of_isFactor (isFactor_trans hfac ⟨f.l, f.r, rfl⟩) (hfrags f hf)

private theorem build_long_decomps {h : Fin 4 → List Bool} {st : SState}
    (hwf : ∀ f ∈ st.frags, f.gaps.length + 1 = f.vars.length)
    (hlong : ∀ v : Fin 4, hasBit4 st.lmask v = true → 13 ≤ (h v).length)
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (hact_long : ∀ v : Fin 4, hasBit4 st.lmask v = true → hasBit4 (stateActiveMask st) v = true) :
    ∃ (sVal : Fin 4 → Fin 11) (pVal : Fin 4 → Fin 9) (h' : Fin 4 → List Bool),
      ∀ v : Fin 4, hasBit4 st.lmask v = true →
        h' v ≠ [] ∧ (h' v).length < (h v).length ∧
        h v = sigmaPS[(sVal v).val] ++ applyMorph fSigma (h' v) ++ sigmaPP[(pVal v).val] ∧
        ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
          IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length) ∧
          IsBoundary fSigma w (pref.length + (sigmaPS[(sVal v).val]).length + (applyMorph fSigma (h' v)).length) := by
  have hchoice : ∀ v : Fin 4, ∃ (si : Fin 11) (pi : Fin 9) (x' : List Bool),
      hasBit4 st.lmask v = true →
        x' ≠ [] ∧ x'.length < (h v).length ∧
        h v = sigmaPS[si.val] ++ applyMorph fSigma x' ++ sigmaPP[pi.val] ∧
        ∀ (w pref suf : List Bool), applyMorph fSigma w = pref ++ h v ++ suf →
          IsBoundary fSigma w (pref.length + (sigmaPS[si.val]).length) ∧
          IsBoundary fSigma w (pref.length + (sigmaPS[si.val]).length + (applyMorph fSigma x').length) := by
    intro v
    by_cases hlv : hasBit4 st.lmask v = true
    · have hX := var_isFactorInf_of_active hwf (hact_long v hlv) hfrags
      rcases sigma_long_decomp (hlong v hlv) hX with ⟨si, pi, x', hne, hlt, heq, hbd⟩
      exact ⟨si, pi, x', fun _ => ⟨hne, hlt, heq, hbd⟩⟩
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, [], fun h => absurd h hlv⟩
  choose sVal pVal h' hspec using hchoice
  exact ⟨sVal, pVal, h', hspec⟩

private theorem checkHereWit_sound {tbl : BinMap SState} {st : SState} {v : Fin 4} {p : List Bool}
    {h : Fin 4 → List Bool} {hw : HereWit}
    (hwf : ∀ f ∈ st.frags, f.gaps.length + 1 = f.vars.length)
    (hlmask_act : ∀ u : Fin 4, hasBit4 st.lmask u = true → hasBit4 (stateActiveMask st) u = true)
    (hchk : checkHereWit tbl st v p hw = true)
    (hvar : h v = p)
    (hact : hasBit4 (stateActiveMask st) v = true)
    (hne : ∀ u, h u ≠ [])
    (hlong : ∀ u : Fin 4, hasBit4 st.lmask u = true → 13 ≤ (h u).length)
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p') :
    False := by
  cases hw with
  | deadFrag fi =>
    unfold checkHereWit at hchk
    cases hf : st.frags[fi]? with
    | none => simp [hf] at hchk
    | some f =>
      simp only [hf, Option.isNone_iff_eq_none] at hchk
      have hs := substSFrag_sound hvar (hfrags f (List.mem_of_getElem? hf))
      rw [hchk] at hs; exact hs
  | sub sw =>
    unfold checkHereWit at hchk
    rcases substSState_sound hvar hact hne hfrags with ⟨st', hsub, hlm, hlt, hsat'⟩
    rw [hsub] at hchk
    exact checkSub_sound hchk hne (fun u hu => hlong u (hlm ▸ hu)) hsat'
      (fun tgt hget p' hp' => htgt_dead sw.target tgt hget p' (Nat.lt_of_le_of_lt hp' hlt))
  | deadDesub dt =>
    unfold checkHereWit at hchk
    rcases substSState_sound hvar hact hne hfrags with ⟨st', hsub, hlm, hlt, hsat'⟩
    rw [hsub] at hchk
    rcases build_long_decomps hwf hlong hfrags hlmask_act with ⟨sVal, pVal, h', hspec⟩
    have hm0 : ({} : HalfAsg).matches sVal pVal := by
      refine ⟨?_, ?_⟩
      · intro v _ h; fin_cases v <;> cases h
      · intro v _ h; fin_cases v <;> cases h
    exact checkDesubTree_sound
      (fun u hu => hspec u (hlm ▸ hu)) hsat'
      (fun idx tgt hget p' hp' => htgt_dead idx tgt hget p' (Nat.lt_trans hp' hlt))
      dt {} hm0 hchk

private theorem halfAsg_empty_matches (sVal : Fin 4 → Fin 11) (pVal : Fin 4 → Fin 9) :
    ({} : HalfAsg).matches sVal pVal := by
  refine ⟨?_, ?_⟩
  · intro v _ h; fin_cases v <;> cases h
  · intro v _ h; fin_cases v <;> cases h

theorem checkShortTree_sound {tbl : BinMap SState} {st : SState} {v : Fin 4} {isPref : Bool}
    {h : Fin 4 → List Bool}
    (hwf : ∀ f ∈ st.frags, f.gaps.length + 1 = f.vars.length)
    (hlmask_act : ∀ u : Fin 4, hasBit4 st.lmask u = true → hasBit4 (stateActiveMask st) u = true)
    (hact : hasBit4 (stateActiveMask st) v = true)
    (hne : ∀ u, h u ≠ [])
    (hshort : (h v).length ≤ 12)
    (hlong : ∀ u : Fin 4, hasBit4 st.lmask u = true → 13 ≤ (h u).length)
    (hfrags : ∀ f ∈ st.frags, SatSFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p')
    (t : ShortTree) :
    ∀ p : List Bool,
      (if isPref then p <+: h v else p <:+ h v) →
      checkShortTree tbl st v isPref p t = true → False := by
  induction t with
  | pruneF12 =>
    intro p hp hchk
    simp only [checkShortTree, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    have hv_fac : IsFactorInf (h v) W_sigma := var_isFactorInf_of_active hwf hact hfrags
    have hp_fac : IsFactorInf p W_sigma := by
      cases isPref with
      | true =>
        simp only [↓reduceIte] at hp; rcases hp with ⟨s, hs⟩
        exact isFactorInf_of_isFactor ⟨[], s, by simpa using hs.symm⟩ hv_fac
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨pr, hpr⟩
        exact isFactorInf_of_isFactor ⟨pr, [], by simpa using hpr.symm⟩ hv_fac
    have hmem := isFactorInf_W_sigma_le12 hchk.1 hp_fac
    rw [hmem] at hchk; cases hchk.2
  | pruneL fi gi =>
    intro p hp hchk
    unfold checkShortTree at hchk
    cases isPref with
    | false => simp at hchk
    | true =>
      simp only [Bool.true_and] at hchk
      simp only [↓reduceIte] at hp
      cases hf : st.frags[fi]? with
      | none => simp [hf] at hchk
      | some f =>
        simp only [hf] at hchk
        cases hctx : getLeftCtx f v gi with
        | none => simp [hctx] at hchk
        | some lc =>
          simp only [hctx, Bool.not_eq_true'] at hchk
          have hfac := getLeftCtx_factor (hfrags f (List.mem_of_getElem? hf)) hctx hp
          have hin := isFactorInf_W_sigma_imp_inSigmaF hfac
          rw [hin] at hchk; cases hchk
  | pruneR fi gi =>
    intro p hp hchk
    unfold checkShortTree at hchk
    cases isPref with
    | true => simp at hchk
    | false =>
      simp only [Bool.not_false, Bool.true_and] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      cases hf : st.frags[fi]? with
      | none => simp [hf] at hchk
      | some f =>
        simp only [hf] at hchk
        cases hctx : getRightCtx f v gi with
        | none => simp [hctx] at hchk
        | some rc =>
          simp only [hctx, Bool.not_eq_true'] at hchk
          have hfac := getRightCtx_factor (hfrags f (List.mem_of_getElem? hf)) hctx hp
          have hin := isFactorInf_W_sigma_imp_inSigmaF hfac
          rw [hin] at hchk; cases hchk
  | leaf here =>
    intro p hp hchk
    simp only [checkShortTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hpeq : h v = p := by
      cases isPref with
      | true =>
        simp only [↓reduceIte] at hp; rcases hp with ⟨s, hs⟩
        have hs0 : s.length = 0 := by
          have := congrArg List.length hs; simp at this; omega
        have hsn : s = [] := List.eq_nil_of_length_eq_zero hs0
        subst hsn; simpa using hs.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨pr, hpr⟩
        have hp0 : pr.length = 0 := by
          have := congrArg List.length hpr; simp at this; omega
        have hpn : pr = [] := List.eq_nil_of_length_eq_zero hp0
        subst hpn; simpa using hpr.symm
    exact checkHereWit_sound hwf hlmask_act hchk.2 hpeq hact hne hlong hfrags htgt_dead
  | node here c0 c1 ih0 ih1 =>
    intro p hp hchk
    simp only [checkShortTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hokHere, hc0⟩, hc1⟩
    by_cases hpeq : h v = p
    · cases here with
      | none =>
        have hnil : p = [] := List.isEmpty_iff.mp hokHere
        rw [hnil] at hpeq
        exact hne v hpeq
      | some hw =>
        exact checkHereWit_sound hwf hlmask_act hokHere hpeq hact hne hlong hfrags htgt_dead
    · cases isPref with
      | true =>
        simp only [↓reduceIte] at hp
        rcases hp with ⟨s, hs⟩
        cases s with
        | nil => exact hpeq (by simpa using hs.symm)
        | cons b bs =>
          cases b with
          | false =>
            exact ih0 (p ++ [false]) ⟨bs, by simpa [List.append_assoc] using hs⟩ hc0
          | true =>
            exact ih1 (p ++ [true]) ⟨bs, by simpa [List.append_assoc] using hs⟩ hc1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        rcases hp with ⟨pr, hpr⟩
        cases pr with
        | nil => exact hpeq (by simpa using hpr.symm)
        | cons x xs =>
          have hne_pr : (x :: xs) ≠ [] := List.cons_ne_nil x xs
          let init := (x :: xs).dropLast
          have hsp : x :: xs = init ++ [(x :: xs).getLast hne_pr] := (List.dropLast_append_getLast hne_pr).symm
          rw [hsp] at hpr
          cases hb : (x :: xs).getLast hne_pr with
          | false =>
            rw [hb] at hpr
            exact ih0 (false :: p) ⟨init, by simpa [List.append_assoc] using hpr⟩ hc0
          | true =>
            rw [hb] at hpr
            exact ih1 (true :: p) ⟨init, by simpa [List.append_assoc] using hpr⟩ hc1

/-- Witness for the Long branch (`13 ≤ (h v).length`) of a Freeze move. -/
inductive LongWit where
  | sub (sw : SubWit) : LongWit
  | deadDesub (dt : DesubTree) : LongWit

/-- Top-level refutation move for a single state `st` in the verified table `tbl`. -/
inductive SigmaMove where
  | freeze (v : Fin 4) (isPref : Bool) (longW : LongWit) (shortT : ShortTree) : SigmaMove
  | desub (dt : DesubTree) : SigmaMove

def checkSigmaMove (tbl : BinMap SState) (st : SState) (mv : SigmaMove) : Bool :=
  st.frags.all SFrag.wf &&
  ((List.finRange 4).all fun u => !hasBit4 st.lmask u || hasBit4 (stateActiveMask st) u) &&
  match mv with
  | .freeze v isPref longW shortT =>
    hasBit4 (stateActiveMask st) v && !hasBit4 st.lmask v &&
    let stLong : SState := ⟨st.frags, setBit4 st.lmask v⟩
    let okLong := match longW with
      | .sub sw => checkSub tbl stLong sw true
      | .deadDesub dt => checkDesubTree tbl stLong {} dt
    okLong && checkShortTree tbl st v isPref [] shortT
  | .desub dt =>
    checkDesubTree tbl st {} dt

private theorem freeCount_setBit4_lt {st : SState} {v : Fin 4}
    (hact : hasBit4 (stateActiveMask st) v = true) (hfree : hasBit4 st.lmask v = false) :
    freeCount ⟨st.frags, setBit4 st.lmask v⟩ < freeCount st := by
  have h1 : ∀ u : Fin 4,
      (hasBit4 (stateActiveMask ⟨st.frags, setBit4 st.lmask v⟩) u &&
        !hasBit4 (setBit4 st.lmask v) u) =
      (hasBit4 (stateActiveMask st) u && !hasBit4 st.lmask u && !decide (u = v)) := by
    intro u
    have hact_eq : stateActiveMask ⟨st.frags, setBit4 st.lmask v⟩ = stateActiveMask st := rfl
    rw [hact_eq, hasBit4_setBit4]
    cases hasBit4 (stateActiveMask st) u <;> cases hasBit4 st.lmask u <;> cases decide (u = v) <;> rfl
  unfold freeCount
  -- Count over Fin 4 directly
  have hcard : ∀ (p q : Fin 4 → Bool),
      (∀ u, p u = true → q u = true) → (∃ u, p u = false ∧ q u = true) →
      ((List.finRange 4).filter p).length < ((List.finRange 4).filter q).length := by
    intro p q hle ⟨u0, hp0, hq0⟩
    have hsub : ∀ l : List (Fin 4),
        (∀ x ∈ l, p x = true → q x = true) →
        (l.filter p).length ≤ (l.filter q).length ∧
        (u0 ∈ l → (l.filter p).length < (l.filter q).length) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨Nat.le_refl 0, fun h => by cases h⟩
      | cons a t ih =>
        intro hall
        have htail := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        have ha := hall a List.mem_cons_self
        constructor
        · by_cases hpa : p a = true
          · simp [hpa, ha hpa]; exact htail.1
          · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
            cases hqa : q a <;> simp [hpaf, hqa] <;> omega
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | ht
          · simp [hp0, hq0]; omega
          · have hlt := htail.2 ht
            by_cases hpa : p a = true
            · simp [hpa, ha hpa]; exact hlt
            · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
              cases hqa : q a <;> simp [hpaf, hqa] <;> omega
    exact (hsub (List.finRange 4) (fun x _ => hle x)).2 (List.mem_finRange u0)
  apply hcard
  · intro u hu; rw [h1] at hu
    simp only [Bool.and_eq_true] at hu ⊢; exact hu.1
  · refine ⟨v, ?_, ?_⟩
    · rw [h1]; simp
    · simp [hact, hfree]

/-- Soundness of one verified state move in the lexicographic induction on `(stateMeasure, freeCount)`. -/
theorem checkSigmaMove_sound {tbl : BinMap SState} {st : SState} {mv : SigmaMove} {p : ℕ × ℕ}
    (hchk : checkSigmaMove tbl st mv = true)
    (hsat : SatSState st p)
    (hprev : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, Prod.Lex (· < ·) (· < ·) p' p → ¬ SatSState tgt p') :
    False := by
  unfold checkSigmaMove at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨hwf_all, hlm_all⟩, hmv⟩
  have hwf : ∀ f ∈ st.frags, f.gaps.length + 1 = f.vars.length := by
    intro f hf
    have h1 := hwf_all f hf
    simp only [SFrag.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact h1.2
  have hlmask_act : ∀ u : Fin 4, hasBit4 st.lmask u = true → hasBit4 (stateActiveMask st) u = true := by
    intro u hu
    rcases hlm_all u with hnl | ha
    · rw [hu] at hnl; cases hnl
    · exact ha
  rcases hsat with ⟨h, hne, hlong, hmeas, hfc, hfrags⟩
  have hlt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ p' : ℕ × ℕ, p'.1 < stateMeasure st h → ¬ SatSState tgt p' := by
    intro idx tgt hget p' hp'
    apply hprev idx tgt hget p'
    cases p with | mk p1 p2 =>
    cases p' with | mk p1' p2' =>
    simp only at hmeas hp'
    exact Prod.Lex.left _ _ (hmeas ▸ hp')
  cases mv with
  | desub dt =>
    rcases build_long_decomps hwf hlong hfrags hlmask_act with ⟨sVal, pVal, h', hspec⟩
    have hm0 : ({} : HalfAsg).matches sVal pVal := by
      refine ⟨?_, ?_⟩
      · intro v _ h; fin_cases v <;> cases h
      · intro v _ h; fin_cases v <;> cases h
    exact checkDesubTree_sound hspec hfrags hlt_dead dt {} hm0 hmv
  | freeze v isPref longW shortT =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmv
    rcases hmv with ⟨⟨hv_act, hv_free⟩, hokLong, hshortT⟩
    by_cases hlen : (h v).length ≤ 12
    · have hp_nil : (if isPref then [] <+: h v else [] <:+ h v) := by
        cases isPref <;> simp
      exact checkShortTree_sound hwf hlmask_act hv_act hne hlen hlong hfrags hlt_dead shortT [] hp_nil hshortT
    · have hv13 : 13 ≤ (h v).length := by omega
      let stLong : SState := ⟨st.frags, setBit4 st.lmask v⟩
      have hlong' : ∀ u : Fin 4, hasBit4 stLong.lmask u = true → 13 ≤ (h u).length := by
        intro u hu
        simp only [stLong, hasBit4_setBit4, Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with hl | rfl
        · exact hlong u hl
        · exact hv13
      have hlmask_act' : ∀ u : Fin 4, hasBit4 stLong.lmask u = true →
          hasBit4 (stateActiveMask stLong) u = true := by
        intro u hu
        simp only [stLong, hasBit4_setBit4, Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with hl | rfl
        · exact hlmask_act u hl
        · exact hv_act
      have hmeas_eq : stateMeasure stLong h = stateMeasure st h := rfl
      have hfc_lt : freeCount stLong < freeCount st := freeCount_setBit4_lt hv_act hv_free
      cases longW with
      | sub sw =>
        exact checkSub_sound hokLong hne hlong' hfrags (fun tgt hget p' hcond => by
          apply hprev sw.target tgt hget p'
          rcases hcond with hlt | ⟨heq, hle⟩
          · rw [hmeas_eq, hmeas] at hlt
            exact Prod.Lex.left _ _ hlt
          · cases p with | mk p1 p2 =>
            cases p' with | mk p1' p2' =>
            simp only at hmeas hfc heq hle
            rw [hmeas_eq, hmeas] at heq
            subst heq
            exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hle (hfc ▸ hfc_lt)))
      | deadDesub dt =>
        rcases build_long_decomps (st := stLong) hwf hlong' hfrags hlmask_act' with ⟨sVal, pVal, h', hspec⟩
        have hm0 : ({} : HalfAsg).matches sVal pVal := halfAsg_empty_matches sVal pVal
        exact checkDesubTree_sound hspec hfrags
          (fun idx tgt hget p' hp' => hlt_dead idx tgt hget p' (hmeas_eq ▸ hp')) dt {} hm0 hokLong

/-- Check a contiguous slice `start .. start + chunk.length - 1` of verified `(state, move)` pairs. -/
def checkSigmaSlice (tbl : BinMap SState) (start : ℕ) (chunk : List (SState × SigmaMove)) : Bool :=
  (List.range chunk.length).all fun k =>
    match chunk[k]? with
    | some (st, mv) =>
      let i := start + k
      decide (tbl.get i = some st) && checkSigmaMove tbl st mv
    | none => false

theorem sigma_step_of_checkSlice {tbl : BinMap SState} {start : ℕ}
    {chunk : List (SState × SigmaMove)} (h : checkSigmaSlice tbl start chunk = true) :
    ∀ i, start ≤ i → i < start + chunk.length →
      ∃ st mv, tbl.get i = some st ∧ checkSigmaMove tbl st mv = true := by
  intro i hlo hhi
  have hk : i - start < chunk.length := by omega
  have hall := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hk)
  have hget : chunk[i - start]? = some chunk[i - start] := List.getElem?_eq_getElem hk
  rw [hget] at hall
  rcases hci : chunk[i - start] with ⟨st, mv⟩
  rw [hci] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hi : start + (i - start) = i := by omega
  rw [hi] at hall
  exact ⟨st, mv, hall.1, hall.2⟩

/-- **Master Pure-Kernel Closure Theorem for `W_sigma`**:
If `tbl` stores `n` states (`0 .. n-1`), each verified by `checkSigmaMove`, and `tbl.get 0`
is the initial `xyx`-fragment state of `maskToDigraph m`, then `AvoidsDigraphInf (maskToDigraph m) W_sigma`! -/
theorem avoids_W_sigma_of_cert (m : Mask4) (tbl : BinMap SState) (n : ℕ)
    (hstep : ∀ i < n, ∃ st mv, tbl.get i = some st ∧ checkSigmaMove tbl st mv = true)
    (htbl_bound : ∀ i st, tbl.get i = some st → i < n)
    (s0 : SState) (hs0 : tbl.get 0 = some s0)
    (hinit : s0.lmask = 0 ∧
      ∀ f ∈ s0.frags, ∃ u v : Fin 4, (maskToDigraph m).adj u v ∧
        f = ⟨[u, v, u], [[], []], [], []⟩) :
    AvoidsDigraphInf (maskToDigraph m) W_sigma := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  have hno : ∀ p : ℕ × ℕ, ∀ idx st, tbl.get idx = some st → ¬ SatSState st p := by
    intro p
    induction p using hwf.induction with
    | h p ih =>
      intro idx st hget hsat
      have hlt : idx < n := htbl_bound idx st hget
      rcases hstep idx hlt with ⟨st', mv, hget', hchk⟩
      have heq : st = st' := Option.some.inj (hget.symm.trans hget')
      subst heq
      exact checkSigmaMove_sound hchk hsat (fun j tgt hj p' hp' => ih p' hp' j tgt hj)
  rintro ⟨h, hne, hadj⟩
  apply hno (stateMeasure s0 h, freeCount s0) 0 s0 hs0
  refine ⟨h, hne, ?_, rfl, rfl, ?_⟩
  · intro v hv
    rw [hinit.1] at hv
    fin_cases v <;> simp [hasBit4] at hv
  · intro f hf
    rcases hinit.2 f hf with ⟨u, v, huv, rfl⟩
    simp only [SatSFrag, evalSBody, List.nil_append, List.append_nil]
    simpa [List.append_assoc] using hadj u v huv

/-- Decidable check that every stored key in a `BinMap` is `< n`. -/
def checkBinMapKeysLt {α : Type} (n : ℕ) (m : BinMap α) : Bool :=
  let rec go : ℕ → ℕ → BinMap α → Bool
    | _, _, .empty => true
    | cur, bit, .node v l r =>
      (match v with | none => true | some _ => decide (cur < n)) &&
      go (cur + bit) (2 * bit) l &&
      go cur (2 * bit) r
  go 0 1 m

private theorem checkBinMapKeysLt_go_sound {α : Type} {n : ℕ} :
    ∀ (m : BinMap α) (cur bit k : ℕ) (x : α),
      checkBinMapKeysLt.go n cur bit m = true →
      m.get k = some x → cur + bit * k < n := by
  intro m
  induction m with
  | empty => intro _ _ _ _ _ hg; cases hg
  | node v l r ihl ihr =>
    intro cur bit k x hchk hget
    simp only [checkBinMapKeysLt.go, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hv, hl⟩, hr⟩
    unfold BinMap.get at hget
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte] at hget
      rw [hget] at hv
      simp only [decide_eq_true_eq] at hv
      omega
    · have hb0 : (k == 0) = false := beq_false_of_ne hk0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hodd : k % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hget
        let q := k / 2
        have h1 : cur + bit + 2 * bit * q < n := ihl (cur + bit) (2 * bit) q x hl hget
        have hdiv : k = 2 * q + 1 := by omega
        have heq : cur + bit * k = cur + bit + 2 * bit * q := by
          calc
            cur + bit * k = cur + bit * (2 * q + 1) := by rw [hdiv]
            _ = cur + (bit * (2 * q) + bit) := by rw [Nat.mul_add, Nat.mul_one]
            _ = cur + bit + (2 * bit) * q := by
              rw [← Nat.mul_assoc, Nat.mul_comm bit 2]; omega
        omega
      · have hbe : (k % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hget
        let q := k / 2
        have h1 : cur + 2 * bit * q < n := ihr cur (2 * bit) q x hr hget
        have hdiv : k = 2 * q := by omega
        have heq : cur + bit * k = cur + 2 * bit * q := by
          calc
            cur + bit * k = cur + bit * (2 * q) := by rw [hdiv]
            _ = cur + (2 * bit) * q := by rw [← Nat.mul_assoc, Nat.mul_comm bit 2]
        omega

theorem binMap_keys_lt_of_check {α : Type} {n : ℕ} {m : BinMap α}
    (hchk : checkBinMapKeysLt n m = true) :
    ∀ k x, m.get k = some x → k < n := by
  intro k x hget
  have h1 := checkBinMapKeysLt_go_sound m 0 1 k x hchk hget
  omega

end WitnessedSigmaChecker

end XYXAvoid




