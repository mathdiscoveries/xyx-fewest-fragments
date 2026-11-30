/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaHelpers
public import XYXAvoid.MaxLeanSigmaS1Tbl

import Mathlib.Tactic

/-!
# Pure-Kernel `W_sigma` Verification Part 4 for `S1` (states 488..502)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P4

private abbrev F := false
private abbrev T := true
private abbrev A0 : HalfAsg := {}
private abbrev SF := SFrag.mk
private abbrev SS := SState.mk
private abbrev SW := SubWit.mk
private abbrev DL := DesubTree.deadLcov
private abbrev DR := DesubTree.deadRcov
private abbrev DG := DesubTree.deadGap
private abbrev BS := DesubTree.branchS
private abbrev BP := DesubTree.branchP
private abbrev DN := DesubTree.done
private abbrev DF := HereWit.deadFrag
private abbrev HS := HereWit.sub
private abbrev HD := HereWit.deadDesub
private abbrev PF := ShortTree.pruneF12
private abbrev PL := ShortTree.pruneL
private abbrev PR := ShortTree.pruneR
private abbrev SL := ShortTree.leaf
private abbrev SN := ShortTree.node
private abbrev LS := LongWit.sub
private abbrev LD := LongWit.deadDesub
private abbrev MF := SigmaMove.freeze
private abbrev MD := SigmaMove.desub

private def st_488 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F])] 1)
private def t0 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_488 1 T [] t0 = true := rfl
private theorem st_488_ok : ∃ st mv, certSigmaS1Tbl.get 488 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_488) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_489 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T])] 1)
private def t1 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_489 1 T [] t1 = true := rfl
private theorem st_489_ok : ∃ st mv, certSigmaS1Tbl.get 489 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_489) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def st_490 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T])] 1)
private def t2 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HS (SW 454 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_490 1 T [] t2 = true := rfl
private theorem st_490_ok : ∃ st mv, certSigmaS1Tbl.get 490 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_490) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t2) rfl (checkSigmaMove_freeze_of rfl rfl t2_ok)

private def st_491 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T])] 1)
private def t3 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 284 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_491 1 F [] t3 = true := rfl
private theorem st_491_ok : ∃ st mv, certSigmaS1Tbl.get 491 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_491) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t3) rfl (checkSigmaMove_freeze_of rfl rfl t3_ok)

private def st_492 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F])] 1)
private def t4 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 372 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_492 1 F [] t4 = true := rfl
private theorem st_492_ok : ∃ st mv, certSigmaS1Tbl.get 492 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_492) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t4) rfl (checkSigmaMove_freeze_of rfl rfl t4_ok)

private def st_493 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F])] 1)
private def t5 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 482 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_493 1 F [] t5 = true := rfl
private theorem st_493_ok : ∃ st mv, certSigmaS1Tbl.get 493 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_493) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t5) rfl (checkSigmaMove_freeze_of rfl rfl t5_ok)

private def st_494 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t6 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 417 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_494 1 F [] t6 = true := rfl
private theorem st_494_ok : ∃ st mv, certSigmaS1Tbl.get 494 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_494) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t6) rfl (checkSigmaMove_freeze_of rfl rfl t6_ok)

private def st_495 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t7 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 220 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_495 1 F [] t7 = true := rfl
private theorem st_495_ok : ∃ st mv, certSigmaS1Tbl.get 495 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_495) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t7) rfl (checkSigmaMove_freeze_of rfl rfl t7_ok)

private def st_496 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T,T])] 1)
private def h10 : HereWit := (DF 4)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_496 1 [F] h10 = true := rfl
private def h12 : HereWit := (DF 4)
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_496 1 [F,F] h12 = true := rfl
private def t13 : ShortTree := PF
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_496 1 T [F,F,F] t13 = true := rfl
private def t14 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_496 1 T [F,F,T] t14 = true := rfl
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_496 1 T [F,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t15 : ShortTree := (PL 4 0)
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_496 1 T [F,T] t15 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t15
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_496 1 T [F] t9 = true := checkShortTree_node_of h10_ok t11_ok t15_ok
private def t16 : ShortTree := (PL 4 0)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_496 1 T [T] t16 = true := rfl
private def t8 : ShortTree := SN none t9 t16
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_496 1 T [] t8 = true := checkShortTree_node_of rfl t9_ok t16_ok
private theorem st_496_ok : ∃ st mv, certSigmaS1Tbl.get 496 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_496) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t8) rfl (checkSigmaMove_freeze_of rfl rfl t8_ok)

private def st_497 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F])] 1)
private def h19 : HereWit := (DF 4)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_497 1 [F] h19 = true := rfl
private def t20 : ShortTree := (PL 4 0)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,F] t20 = true := rfl
private def h22 : HereWit := (DF 4)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_497 1 [F,T] h22 = true := rfl
private def h24 : HereWit := (DF 4)
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_497 1 [F,T,F] h24 = true := rfl
private def h26 : HereWit := (DF 4)
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_497 1 [F,T,F,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,F,F] t27 = true := rfl
private def h29 : HereWit := (DF 4)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_497 1 [F,T,F,F,T] h29 = true := rfl
private def t30 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HS (SW 318 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)))) PF) PF)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,F,T,F] t30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,F,T,T] t31 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t32 : ShortTree := (PL 4 0)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F,T] t32 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t32
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t32_ok
private def t33 : ShortTree := (PL 4 0)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T,T] t33 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t33
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t33_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_497 1 T [F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t34 : ShortTree := (PL 4 0)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_497 1 T [T] t34 = true := rfl
private def t17 : ShortTree := SN none t18 t34
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_497 1 T [] t17 = true := checkShortTree_node_of rfl t18_ok t34_ok
private theorem st_497_ok : ∃ st mv, certSigmaS1Tbl.get 497 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_497) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t17) rfl (checkSigmaMove_freeze_of rfl rfl t17_ok)

private def st_498 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 1)
private def h37 : HereWit := (DF 4)
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_498 1 [F] h37 = true := rfl
private def t38 : ShortTree := (PR 4 0)
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F,F] t38 = true := rfl
private def h40 : HereWit := (DF 4)
private theorem h40_ok : checkHereWit certSigmaS1Tbl st_498 1 [T,F] h40 = true := rfl
private def h42 : HereWit := (DF 4)
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_498 1 [F,T,F] h42 = true := rfl
private def h44 : HereWit := (DF 4)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_498 1 [F,F,T,F] h44 = true := rfl
private def t45 : ShortTree := PF
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F,F,F,T,F] t45 = true := rfl
private def h47 : HereWit := (HS (SW 412 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_498 1 [T,F,F,T,F] h47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F,T,F,F,T,F] t48 = true := rfl
private def t49 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 439 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) PF)) PF) PF)) PF)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T,T,F,F,T,F] t49 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T,F,F,T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F,F,T,F] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T,F,T,F] t50 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t50
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F,T,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t50_ok
private def t51 : ShortTree := (PR 4 0)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T,T,F] t51 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t51
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t51_ok
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_498 1 F [F] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t52 : ShortTree := (PR 4 0)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_498 1 F [T] t52 = true := rfl
private def t35 : ShortTree := SN none t36 t52
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_498 1 F [] t35 = true := checkShortTree_node_of rfl t36_ok t52_ok
private theorem st_498_ok : ∃ st mv, certSigmaS1Tbl.get 498 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_498) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t35) rfl (checkSigmaMove_freeze_of rfl rfl t35_ok)

private def st_499 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T])] 1)
private def h55 : HereWit := (DF 4)
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_499 1 [F] h55 = true := rfl
private def t56 : ShortTree := (PR 4 0)
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_499 1 F [F,F] t56 = true := rfl
private def h58 : HereWit := (DF 4)
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_499 1 [T,F] h58 = true := rfl
private def h60 : HereWit := (DF 4)
private theorem h60_ok : checkHereWit certSigmaS1Tbl st_499 1 [F,T,F] h60 = true := rfl
private def h62 : HereWit := (HS (SW 209 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_499 1 [F,F,T,F] h62 = true := rfl
private def t63 : ShortTree := PF
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_499 1 F [F,F,F,T,F] t63 = true := rfl
private def t64 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 255 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_499 1 F [T,F,F,T,F] t64 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t64
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_499 1 F [F,F,T,F] t61 = true := checkShortTree_node_of h62_ok t63_ok t64_ok
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_499 1 F [T,F,T,F] t65 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t65
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_499 1 F [F,T,F] t59 = true := checkShortTree_node_of h60_ok t61_ok t65_ok
private def t66 : ShortTree := (PR 4 0)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_499 1 F [T,T,F] t66 = true := rfl
private def t57 : ShortTree := SN (some h58) t59 t66
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_499 1 F [T,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t66_ok
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_499 1 F [F] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t67 : ShortTree := (PR 4 0)
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_499 1 F [T] t67 = true := rfl
private def t53 : ShortTree := SN none t54 t67
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_499 1 F [] t53 = true := checkShortTree_node_of rfl t54_ok t67_ok
private theorem st_499_ok : ∃ st mv, certSigmaS1Tbl.get 499 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_499) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t53) rfl (checkSigmaMove_freeze_of rfl rfl t53_ok)

private def st_500 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F])] 1)
private def h70 : HereWit := (DF 4)
private theorem h70_ok : checkHereWit certSigmaS1Tbl st_500 1 [F] h70 = true := rfl
private def t71 : ShortTree := (PR 4 0)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_500 1 F [F,F] t71 = true := rfl
private def h73 : HereWit := (DF 4)
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_500 1 [T,F] h73 = true := rfl
private def h75 : HereWit := (HS (SW 297 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_500 1 [F,T,F] h75 = true := rfl
private def h77 : HereWit := (DF 4)
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_500 1 [F,F,T,F] h77 = true := rfl
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_500 1 F [F,F,F,T,F] t78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 342 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_500 1 F [T,F,F,T,F] t79 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_500 1 F [F,F,T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_500 1 F [T,F,T,F] t80 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t80
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_500 1 F [F,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t80_ok
private def t81 : ShortTree := (PR 4 0)
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_500 1 F [T,T,F] t81 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t81
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_500 1 F [T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t81_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_500 1 F [F] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t82 : ShortTree := (PR 4 0)
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_500 1 F [T] t82 = true := rfl
private def t68 : ShortTree := SN none t69 t82
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_500 1 F [] t68 = true := checkShortTree_node_of rfl t69_ok t82_ok
private theorem st_500_ok : ∃ st mv, certSigmaS1Tbl.get 500 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_500) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t68) rfl (checkSigmaMove_freeze_of rfl rfl t68_ok)

private def st_501 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h85 : HereWit := (DF 4)
private theorem h85_ok : checkHereWit certSigmaS1Tbl st_501 1 [F] h85 = true := rfl
private def t86 : ShortTree := (PR 4 0)
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_501 1 F [F,F] t86 = true := rfl
private def h88 : HereWit := (HS (SW 403 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_501 1 [T,F] h88 = true := rfl
private def h90 : HereWit := (DF 4)
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_501 1 [F,T,F] h90 = true := rfl
private def h92 : HereWit := (DF 4)
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_501 1 [F,F,T,F] h92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_501 1 F [F,F,F,T,F] t93 = true := rfl
private def t94 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 463 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_501 1 F [T,F,F,T,F] t94 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_501 1 F [F,F,T,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_501 1 F [T,F,T,F] t95 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t95
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_501 1 F [F,T,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t95_ok
private def t96 : ShortTree := (PR 4 0)
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_501 1 F [T,T,F] t96 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t96
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_501 1 F [T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t96_ok
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_501 1 F [F] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def t97 : ShortTree := (PR 4 0)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_501 1 F [T] t97 = true := rfl
private def t83 : ShortTree := SN none t84 t97
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_501 1 F [] t83 = true := checkShortTree_node_of rfl t84_ok t97_ok
private theorem st_501_ok : ∃ st mv, certSigmaS1Tbl.get 501 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_501) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t83) rfl (checkSigmaMove_freeze_of rfl rfl t83_ok)

private def st_502 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h100 : HereWit := (HS (SW 187 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_502 1 [F] h100 = true := rfl
private def t101 : ShortTree := (PR 4 0)
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_502 1 F [F,F] t101 = true := rfl
private def h103 : HereWit := (DF 4)
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_502 1 [T,F] h103 = true := rfl
private def h105 : HereWit := (DF 4)
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_502 1 [F,T,F] h105 = true := rfl
private def h107 : HereWit := (DF 4)
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_502 1 [F,F,T,F] h107 = true := rfl
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_502 1 F [F,F,F,T,F] t108 = true := rfl
private def t109 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 365 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_502 1 F [T,F,F,T,F] t109 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_502 1 F [F,F,T,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_502 1 F [T,F,T,F] t110 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t110
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_502 1 F [F,T,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t110_ok
private def t111 : ShortTree := (PR 4 0)
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_502 1 F [T,T,F] t111 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t111
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_502 1 F [T,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t111_ok
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_502 1 F [F] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def t112 : ShortTree := (PR 4 0)
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_502 1 F [T] t112 = true := rfl
private def t98 : ShortTree := SN none t99 t112
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_502 1 F [] t98 = true := checkShortTree_node_of rfl t99_ok t112_ok
private theorem st_502_ok : ∃ st mv, certSigmaS1Tbl.get 502 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_502) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t98) rfl (checkSigmaMove_freeze_of rfl rfl t98_ok)

theorem sigmaS1P4_ok :
    ∀ i, 488 ≤ i → i < 503 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 495
  · 
    by_cases h1 : i < 491
    · 
      by_cases h2 : i < 489
      · exact (by omega : 488 = i) ▸ st_488_ok
      · 
        by_cases h3 : i < 490
        · exact (by omega : 489 = i) ▸ st_489_ok
        · exact (by omega : 490 = i) ▸ st_490_ok
    · 
      by_cases h4 : i < 493
      · 
        by_cases h5 : i < 492
        · exact (by omega : 491 = i) ▸ st_491_ok
        · exact (by omega : 492 = i) ▸ st_492_ok
      · 
        by_cases h6 : i < 494
        · exact (by omega : 493 = i) ▸ st_493_ok
        · exact (by omega : 494 = i) ▸ st_494_ok
  · 
    by_cases h7 : i < 499
    · 
      by_cases h8 : i < 497
      · 
        by_cases h9 : i < 496
        · exact (by omega : 495 = i) ▸ st_495_ok
        · exact (by omega : 496 = i) ▸ st_496_ok
      · 
        by_cases h10 : i < 498
        · exact (by omega : 497 = i) ▸ st_497_ok
        · exact (by omega : 498 = i) ▸ st_498_ok
    · 
      by_cases h11 : i < 501
      · 
        by_cases h12 : i < 500
        · exact (by omega : 499 = i) ▸ st_499_ok
        · exact (by omega : 500 = i) ▸ st_500_ok
      · 
        by_cases h13 : i < 502
        · exact (by omega : 501 = i) ▸ st_501_ok
        · exact (by omega : 502 = i) ▸ st_502_ok

end SigmaS1P4

end XYXAvoid
