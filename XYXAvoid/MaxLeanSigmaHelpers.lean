/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaBase

import Mathlib.Tactic

/-!
# Fast Move-Slice and Hierarchical-Split Combinators for `W_sigma` Certificates

Provides:
- `checkSigmaMoveSlice` / `sigma_step_of_checkMoveSlice`: verifies a contiguous slice of
  `SigmaMove`s directly against `tbl.get (start + k)` without repeating `SState` literals.
- `checkDesubChildren_cons_of`, `checkDesubTree_branchS_of`, `checkDesubTree_branchP_of`,
  `checkShortTree_node_of`, `checkSigmaMove_desub_of`, `checkSigmaMove_freeze_of`:
  O(1)-heartbeat structural combinators for splitting any large single-state `DesubTree`
  or `ShortTree` into small pure-kernel `rfl` sub-lemmas under default limits.
-/

@[expose] public section

namespace XYXAvoid

section SigmaCertHelpers

/-- Check a contiguous slice `start .. start + chunk.length - 1` of moves directly against `tbl`. -/
def checkSigmaMoveSlice (tbl : BinMap SState) (start : ℕ) (chunk : List SigmaMove) : Bool :=
  (List.range chunk.length).all fun k =>
    match tbl.get (start + k), chunk[k]? with
    | some st, some mv => checkSigmaMove tbl st mv
    | _, _ => false

theorem sigma_step_of_checkMoveSlice {tbl : BinMap SState} {start : ℕ}
    {chunk : List SigmaMove} (h : checkSigmaMoveSlice tbl start chunk = true) :
    ∀ i, start ≤ i → i < start + chunk.length →
      ∃ st mv, tbl.get i = some st ∧ checkSigmaMove tbl st mv = true := by
  intro i hlo hhi
  have hk : i - start < chunk.length := by omega
  have hall := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hk)
  have hi : start + (i - start) = i := by omega
  rw [hi] at hall
  have hget : chunk[i - start]? = some chunk[i - start] := List.getElem?_eq_getElem hk
  rw [hget] at hall
  cases htbl : tbl.get i with
  | none => simp [htbl] at hall
  | some st =>
    simp only [htbl] at hall
    exact ⟨st, chunk[i - start], rfl, hall⟩

theorem checkDesubChildren_cons_of {tbl : BinMap SState} {st : SState} {a : HalfAsg}
    {v : Fin 4} {isS : Bool} {idx : ℕ} {ch : DesubTree} {rest : List DesubTree}
    (h1 : checkDesubTree tbl st (if isS then a.setS v idx else a.setP v idx) ch = true)
    (h2 : checkDesubChildren tbl st a v isS (idx + 1) rest = true) :
    checkDesubChildren tbl st a v isS idx (ch :: rest) = true := by
  simp only [checkDesubChildren, h1, h2, Bool.and_self]

theorem checkDesubTree_branchS_of {tbl : BinMap SState} {st : SState} {a : HalfAsg}
    {v : Fin 4} {chs : List DesubTree}
    (h0 : (hasBit4 st.lmask v && (chs.length == 11)) = true)
    (h1 : checkDesubChildren tbl st a v true 0 chs = true) :
    checkDesubTree tbl st a (.branchS v chs) = true := by
  simp only [checkDesubTree, Bool.and_eq_true] at h0 ⊢
  exact ⟨h0, h1⟩

theorem checkDesubTree_branchP_of {tbl : BinMap SState} {st : SState} {a : HalfAsg}
    {v : Fin 4} {chs : List DesubTree}
    (h0 : (hasBit4 st.lmask v && (chs.length == 9)) = true)
    (h1 : checkDesubChildren tbl st a v false 0 chs = true) :
    checkDesubTree tbl st a (.branchP v chs) = true := by
  simp only [checkDesubTree, Bool.and_eq_true] at h0 ⊢
  exact ⟨h0, h1⟩

theorem checkHereWit_deadDesub_of {tbl : BinMap SState} {st st' : SState} {v : Fin 4}
    {p : List Bool} {dt : DesubTree}
    (hsub : substSState st v p = some st')
    (hdt : checkDesubTree tbl st' {} dt = true) :
    checkHereWit tbl st v p (.deadDesub dt) = true := by
  simp only [checkHereWit, hsub, hdt]

theorem checkShortTree_leaf_of {tbl : BinMap SState} {st : SState} {v : Fin 4}
    {isPref : Bool} {p : List Bool} {here : HereWit}
    (hlen : decide (p.length == 12) = true)
    (hh : checkHereWit tbl st v p here = true) :
    checkShortTree tbl st v isPref p (.leaf here) = true := by
  simp only [checkShortTree, hlen, hh, Bool.and_self]

theorem checkShortTree_node_of {tbl : BinMap SState} {st : SState} {v : Fin 4}
    {isPref : Bool} {p : List Bool} {here : Option HereWit} {c0 c1 : ShortTree}
    (hh : (match here with | none => p.isEmpty | some hw => checkHereWit tbl st v p hw) = true)
    (h0 : checkShortTree tbl st v isPref (if isPref then p ++ [false] else false :: p) c0 = true)
    (h1 : checkShortTree tbl st v isPref (if isPref then p ++ [true] else true :: p) c1 = true) :
    checkShortTree tbl st v isPref p (.node here c0 c1) = true := by
  cases here <;> unfold checkShortTree <;> dsimp only at hh ⊢ <;> rw [hh, h0, h1] <;> rfl

theorem checkSigmaMove_desub_of {tbl : BinMap SState} {st : SState} {dt : DesubTree}
    (hwf : (st.frags.all SFrag.wf &&
      ((List.finRange 4).all fun u => !hasBit4 st.lmask u || hasBit4 (stateActiveMask st) u)) = true)
    (hdt : checkDesubTree tbl st {} dt = true) :
    checkSigmaMove tbl st (.desub dt) = true := by
  unfold checkSigmaMove
  dsimp only
  rw [hwf, hdt]
  rfl

theorem checkSigmaMove_freeze_of {tbl : BinMap SState} {st : SState} {v : Fin 4}
    {isPref : Bool} {longW : LongWit} {shortT : ShortTree}
    (hwf : (st.frags.all SFrag.wf &&
      ((List.finRange 4).all fun u => !hasBit4 st.lmask u || hasBit4 (stateActiveMask st) u) &&
      hasBit4 (stateActiveMask st) v && !hasBit4 st.lmask v) = true)
    (hlong : (match longW with
      | .sub sw => checkSub tbl ⟨st.frags, setBit4 st.lmask v⟩ sw true
      | .deadDesub dt => checkDesubTree tbl ⟨st.frags, setBit4 st.lmask v⟩ {} dt) = true)
    (hshort : checkShortTree tbl st v isPref [] shortT = true) :
    checkSigmaMove tbl st (.freeze v isPref longW shortT) = true := by
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  cases longW <;> unfold checkSigmaMove <;> dsimp only at hlong ⊢ <;> rw [h1, h2, h3, h4, hlong, hshort] <;> rfl

theorem sigma_state_of_get_move {tbl : BinMap SState} {i : ℕ} {st : SState} {mv : SigmaMove}
    (hget : tbl.get i = some st) (hmv : checkSigmaMove tbl st mv = true) :
    ∃ st' mv', tbl.get i = some st' ∧ checkSigmaMove tbl st' mv' = true :=
  ⟨st, mv, hget, hmv⟩

end SigmaCertHelpers

end XYXAvoid
