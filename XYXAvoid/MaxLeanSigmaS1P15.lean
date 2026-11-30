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
# Pure-Kernel `W_sigma` Verification Part 15 for `S1` (states 1483..1602)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P15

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

private def st_1483 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t1 : ShortTree := (PL 2 1)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [F] t1 = true := rfl
private def h3 : HereWit := (HS (SW 1988 1 0 0 0 [0,1,2,3,4]))
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_1483 0 [T] h3 = true := rfl
private def t4 : ShortTree := (PL 0 0)
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,F] t4 = true := rfl
private def h6 : HereWit := (DF 0)
private theorem h6_ok : checkHereWit certSigmaS1Tbl st_1483 0 [T,T] h6 = true := rfl
private def h8 : HereWit := (DF 0)
private theorem h8_ok : checkHereWit certSigmaS1Tbl st_1483 0 [T,T,F] h8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF)))
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,T,F,F] t9 = true := rfl
private def t10 : ShortTree := PF
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,T,F,T] t10 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t10
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,T,F] t7 = true := checkShortTree_node_of h8_ok t9_ok t10_ok
private def t11 : ShortTree := PF
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,T,T] t11 = true := rfl
private def t5 : ShortTree := SN (some h6) t7 t11
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T,T] t5 = true := checkShortTree_node_of h6_ok t7_ok t11_ok
private def t2 : ShortTree := SN (some h3) t4 t5
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t5_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1483 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1483_ok : ∃ st mv, certSigmaS1Tbl.get 1483 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1483) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1484 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t12 : ShortTree := (SN none (PL 2 1) (SN (some (HS (SW 1989 1 0 0 0 [0,1,2,3,4]))) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF)))
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1484 0 T [] t12 = true := rfl
private theorem st_1484_ok : ∃ st mv, certSigmaS1Tbl.get 1484 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1484) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0)])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_1485 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T])] 1)
private def t13 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (PR 6 1))) PF) (PR 4 0))) (PR 4 0))
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_1485 1 F [] t13 = true := rfl
private theorem st_1485_ok : ∃ st mv, certSigmaS1Tbl.get 1485 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1485) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t13) rfl (checkSigmaMove_freeze_of rfl rfl t13_ok)

private def st_1486 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t15 : ShortTree := (PL 1 0)
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [F] t15 = true := rfl
private def h17 : HereWit := (DF 1)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_1486 1 [T] h17 = true := rfl
private def t18 : ShortTree := (PL 1 0)
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,F] t18 = true := rfl
private def h20 : HereWit := (DF 1)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_1486 1 [T,T] h20 = true := rfl
private def h22 : HereWit := (DF 1)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_1486 1 [T,T,F] h22 = true := rfl
private def h24 : HereWit := (DF 1)
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_1486 1 [T,T,F,F] h24 = true := rfl
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,F,F,F] t25 = true := rfl
private def t26 : ShortTree := (SN (some (HS (SW 1991 0 2 0 0 [1,0,2,3,4,5,6]))) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 4)) PF (SL (DF 1)))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 3))) PF) PF)) PF) PF))
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,F,F,T] t26 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,F,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,F,T] t27 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t27
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t27_ok
private def t28 : ShortTree := PF
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [T] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t14 : ShortTree := SN none t15 t16
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1486 1 T [] t14 = true := checkShortTree_node_of rfl t15_ok t16_ok
private theorem st_1486_ok : ∃ st mv, certSigmaS1Tbl.get 1486 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1486) (mv := MF 1 T (LS (SW 1990 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t14) rfl (checkSigmaMove_freeze_of rfl rfl t14_ok)

private def sl0 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1487 sl0 = true := rfl

private def st_1488 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t29 : ShortTree := (SN none (SN (some (DF 1)) (PR 4 1) (PR 1 0)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]))) (SN (some (DF 1)) (PR 1 0) (PR 4 1)) (PR 1 0)))
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1488 1 F [] t29 = true := rfl
private theorem st_1488_ok : ∃ st mv, certSigmaS1Tbl.get 1488 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1488) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DR 1),(DR 1),(DR 1),(DR 1),(DR 1),(DG 2 0),(DR 1),(DR 1),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t29) rfl (checkSigmaMove_freeze_of rfl rfl t29_ok)

private def st_1489 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t30 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 3 1) (SN (some (HD (BS 0 [(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 0) (PR 4 1)) PF))) PF) (PR 1 0))) (PR 1 0))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1489 1 F [] t30 = true := rfl
private theorem st_1489_ok : ∃ st mv, certSigmaS1Tbl.get 1489 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1489) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DR 1),(DR 1),(DR 1),(DR 1),(DG 2 0),(DR 1),(DR 1),(DR 1),(DR 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def sl1 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 6 1)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1490 sl1 = true := rfl

private def st_1492 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t31 : ShortTree := (SN none (PL 1 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (HS (SW 1993 0 2 0 0 [1,0,2,3,4,5,6]))) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (HS (SW 1994 0 2 0 0 [1,0,2,3,4,5,6])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1492 1 T [] t31 = true := rfl
private theorem st_1492_ok : ∃ st mv, certSigmaS1Tbl.get 1492 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1492) (mv := MF 1 T (LS (SW 1992 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t31) rfl (checkSigmaMove_freeze_of rfl rfl t31_ok)

private def st_1493 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t32 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1996 1 0 0 0 [0,1,2,3,4]))) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF)))
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1493 0 T [] t32 = true := rfl
private theorem st_1493_ok : ∃ st mv, certSigmaS1Tbl.get 1493 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1493) (mv := MF 0 T (LS (SW 1995 0 1 0 0 [0,1,2,3,4,5,6,7])) t32) rfl (checkSigmaMove_freeze_of rfl rfl t32_ok)

private def st_1494 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 3)
private def h35 : HereWit := (HS (SW 2671 2 0 1 0 [8,6,7,1,2,0,4,3,5]))
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F] h35 = true := rfl
private def t36 : ShortTree := (PR 8 2)
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F] t36 = true := rfl
private def h38 : HereWit := (DF 2)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,F] h38 = true := rfl
private def h40 : HereWit := (DF 2)
private theorem h40_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T,F] h40 = true := rfl
private def h42_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 3)
private def d43_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 6 d43_tl = true := rfl
private def d44 : DesubTree := (DL 0)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 5) d44 = true := rfl
private def d43_l5 : List DesubTree := d44 :: d43_tl
private theorem d43_l5_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 5 d43_l5 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d45 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 4) d45 = true := rfl
private def d43_l4 : List DesubTree := d45 :: d43_l5
private theorem d43_l4_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 4 d43_l4 = true := checkDesubChildren_cons_of d45_ok d43_l5_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 3) d46 = true := rfl
private def d43_l3 : List DesubTree := d46 :: d43_l4
private theorem d43_l3_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 3 d43_l3 = true := checkDesubChildren_cons_of d46_ok d43_l4_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 2) d47 = true := rfl
private def d43_l2 : List DesubTree := d47 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 2 d43_l2 = true := checkDesubChildren_cons_of d47_ok d43_l3_ok
private def d48 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d48_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 1) d48 = true := rfl
private def d43_l1 : List DesubTree := d48 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 1 d43_l1 = true := checkDesubChildren_cons_of d48_ok d43_l2_ok
private def d49_tl : List DesubTree := [(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DL 3),(DL 3),(DL 3)])]
private theorem d49_tl_ok : checkDesubChildren certSigmaS1Tbl h42_st (A0.setS 0 0) 1 F 4 d49_tl = true := rfl
private def d50 : DesubTree := (DG 0 1)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h42_st ((A0.setS 0 0).setP 1 3) d50 = true := rfl
private def d49_l3 : List DesubTree := d50 :: d49_tl
private theorem d49_l3_ok : checkDesubChildren certSigmaS1Tbl h42_st (A0.setS 0 0) 1 F 3 d49_l3 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 0 1)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl h42_st ((A0.setS 0 0).setP 1 2) d51 = true := rfl
private def d49_l2 : List DesubTree := d51 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS1Tbl h42_st (A0.setS 0 0) 1 F 2 d49_l2 = true := checkDesubChildren_cons_of d51_ok d49_l3_ok
private def d52 : DesubTree := (DG 0 1)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl h42_st ((A0.setS 0 0).setP 1 1) d52 = true := rfl
private def d49_l1 : List DesubTree := d52 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS1Tbl h42_st (A0.setS 0 0) 1 F 1 d49_l1 = true := checkDesubChildren_cons_of d52_ok d49_l2_ok
private def d53 : DesubTree := (DG 0 1)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl h42_st ((A0.setS 0 0).setP 1 0) d53 = true := rfl
private def d49_l0 : List DesubTree := d53 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS1Tbl h42_st (A0.setS 0 0) 1 F 0 d49_l0 = true := checkDesubChildren_cons_of d53_ok d49_l1_ok
private def d49 : DesubTree := BP 1 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS1Tbl h42_st (A0.setS 0 0) d49 = true := checkDesubTree_branchP_of rfl d49_l0_ok
private def d43_l0 : List DesubTree := d49 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS1Tbl h42_st A0 0 T 0 d43_l0 = true := checkDesubChildren_cons_of d49_ok d43_l1_ok
private def d43 : DesubTree := BS 0 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h42_st A0 d43 = true := checkDesubTree_branchS_of rfl d43_l0_ok
private def h42 : HereWit := HD d43
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,F,T,F] h42 = true := checkHereWit_deadDesub_of (st' := h42_st) rfl d43_ok
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,F,T,F] t54 = true := rfl
private def t55 : ShortTree := (SN (some (HS (SW 1998 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PR 8 2) (SN (some (DF 2)) (SN (some (DF 8)) (PR 2 2) (PR 8 2)) PF))
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,F,T,F] t55 = true := rfl
private def t41 : ShortTree := SN (some h42) t54 t55
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T,F] t41 = true := checkShortTree_node_of h42_ok t54_ok t55_ok
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T,F] t56 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t56
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t56_ok
private def t57 : ShortTree := (PR 2 2)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,F] t57 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t57
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F] t37 = true := checkShortTree_node_of h38_ok t39_ok t57_ok
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def h59 : HereWit := (DF 2)
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T] h59 = true := rfl
private def h61 : HereWit := (DF 8)
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T] h61 = true := rfl
private def h63_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 3)
private def d64_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d64_tl_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 6 d64_tl = true := rfl
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 5) d65 = true := rfl
private def d64_l5 : List DesubTree := d65 :: d64_tl
private theorem d64_l5_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 5 d64_l5 = true := checkDesubChildren_cons_of d65_ok d64_tl_ok
private def d66 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 4) d66 = true := rfl
private def d64_l4 : List DesubTree := d66 :: d64_l5
private theorem d64_l4_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 4 d64_l4 = true := checkDesubChildren_cons_of d66_ok d64_l5_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 3) d67 = true := rfl
private def d64_l3 : List DesubTree := d67 :: d64_l4
private theorem d64_l3_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 3 d64_l3 = true := checkDesubChildren_cons_of d67_ok d64_l4_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 2) d68 = true := rfl
private def d64_l2 : List DesubTree := d68 :: d64_l3
private theorem d64_l2_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 2 d64_l2 = true := checkDesubChildren_cons_of d68_ok d64_l3_ok
private def d69 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 1) d69 = true := rfl
private def d64_l1 : List DesubTree := d69 :: d64_l2
private theorem d64_l1_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 1 d64_l1 = true := checkDesubChildren_cons_of d69_ok d64_l2_ok
private def d70_tl : List DesubTree := [(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])]
private theorem d70_tl_ok : checkDesubChildren certSigmaS1Tbl h63_st (A0.setS 0 0) 1 F 4 d70_tl = true := rfl
private def d71 : DesubTree := (DG 0 1)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h63_st ((A0.setS 0 0).setP 1 3) d71 = true := rfl
private def d70_l3 : List DesubTree := d71 :: d70_tl
private theorem d70_l3_ok : checkDesubChildren certSigmaS1Tbl h63_st (A0.setS 0 0) 1 F 3 d70_l3 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d72 : DesubTree := (DG 0 1)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl h63_st ((A0.setS 0 0).setP 1 2) d72 = true := rfl
private def d70_l2 : List DesubTree := d72 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS1Tbl h63_st (A0.setS 0 0) 1 F 2 d70_l2 = true := checkDesubChildren_cons_of d72_ok d70_l3_ok
private def d73 : DesubTree := (DG 0 1)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h63_st ((A0.setS 0 0).setP 1 1) d73 = true := rfl
private def d70_l1 : List DesubTree := d73 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS1Tbl h63_st (A0.setS 0 0) 1 F 1 d70_l1 = true := checkDesubChildren_cons_of d73_ok d70_l2_ok
private def d74 : DesubTree := (DG 0 1)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h63_st ((A0.setS 0 0).setP 1 0) d74 = true := rfl
private def d70_l0 : List DesubTree := d74 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS1Tbl h63_st (A0.setS 0 0) 1 F 0 d70_l0 = true := checkDesubChildren_cons_of d74_ok d70_l1_ok
private def d70 : DesubTree := BP 1 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h63_st (A0.setS 0 0) d70 = true := checkDesubTree_branchP_of rfl d70_l0_ok
private def d64_l0 : List DesubTree := d70 :: d64_l1
private theorem d64_l0_ok : checkDesubChildren certSigmaS1Tbl h63_st A0 0 T 0 d64_l0 = true := checkDesubChildren_cons_of d70_ok d64_l1_ok
private def d64 : DesubTree := BS 0 d64_l0
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h63_st A0 d64 = true := checkDesubTree_branchS_of rfl d64_l0_ok
private def h63 : HereWit := HD d64
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,F,T] h63 = true := checkHereWit_deadDesub_of (st' := h63_st) rfl d64_ok
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,F,T] t75 = true := rfl
private def h77_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F]] [F] [])] 3)
private def d78_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 7 d78_tl = true := rfl
private def d79 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 6) d79 = true := rfl
private def d78_l6 : List DesubTree := d79 :: d78_tl
private theorem d78_l6_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 6 d78_l6 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 5) d80 = true := rfl
private def d78_l5 : List DesubTree := d80 :: d78_l6
private theorem d78_l5_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 5 d78_l5 = true := checkDesubChildren_cons_of d80_ok d78_l6_ok
private def d81 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 4) d81 = true := rfl
private def d78_l4 : List DesubTree := d81 :: d78_l5
private theorem d78_l4_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 4 d78_l4 = true := checkDesubChildren_cons_of d81_ok d78_l5_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 3) d82 = true := rfl
private def d78_l3 : List DesubTree := d82 :: d78_l4
private theorem d78_l3_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 3 d78_l3 = true := checkDesubChildren_cons_of d82_ok d78_l4_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 2) d83 = true := rfl
private def d78_l2 : List DesubTree := d83 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 2 d78_l2 = true := checkDesubChildren_cons_of d83_ok d78_l3_ok
private def d84 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 1) d84 = true := rfl
private def d78_l1 : List DesubTree := d84 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 1 d78_l1 = true := checkDesubChildren_cons_of d84_ok d78_l2_ok
private def d85 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])])
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h77_st (A0.setS 0 0) d85 = true := rfl
private def d78_l0 : List DesubTree := d85 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS1Tbl h77_st A0 0 T 0 d78_l0 = true := checkDesubChildren_cons_of d85_ok d78_l1_ok
private def d78 : DesubTree := BS 0 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h77_st A0 d78 = true := checkDesubTree_branchS_of rfl d78_l0_ok
private def h77 : HereWit := HD d78
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,F,F,T] h77 = true := checkHereWit_deadDesub_of (st' := h77_st) rfl d78_ok
private def h87 : HereWit := (DF 2)
private theorem h87_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T,F,F,T] h87 = true := rfl
private def h89 : HereWit := (HS (SW 1999 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h89_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,F,T,F,F,T] h89 = true := rfl
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,F,T,F,F,T] t90 = true := rfl
private def h92_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d93_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d93_tl_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 7 d93_tl = true := rfl
private def d94 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 6) d94 = true := rfl
private def d93_l6 : List DesubTree := d94 :: d93_tl
private theorem d93_l6_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 6 d93_l6 = true := checkDesubChildren_cons_of d94_ok d93_tl_ok
private def d95 : DesubTree := (DL 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 5) d95 = true := rfl
private def d93_l5 : List DesubTree := d95 :: d93_l6
private theorem d93_l5_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 5 d93_l5 = true := checkDesubChildren_cons_of d95_ok d93_l6_ok
private def d96 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 4) d96 = true := rfl
private def d93_l4 : List DesubTree := d96 :: d93_l5
private theorem d93_l4_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 4 d93_l4 = true := checkDesubChildren_cons_of d96_ok d93_l5_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 3) d97 = true := rfl
private def d93_l3 : List DesubTree := d97 :: d93_l4
private theorem d93_l3_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 3 d93_l3 = true := checkDesubChildren_cons_of d97_ok d93_l4_ok
private def d98 : DesubTree := (DL 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 2) d98 = true := rfl
private def d93_l2 : List DesubTree := d98 :: d93_l3
private theorem d93_l2_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 2 d93_l2 = true := checkDesubChildren_cons_of d98_ok d93_l3_ok
private def d99 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 1) d99 = true := rfl
private def d93_l1 : List DesubTree := d99 :: d93_l2
private theorem d93_l1_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 1 d93_l1 = true := checkDesubChildren_cons_of d99_ok d93_l2_ok
private def d100 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])])
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setS 0 0) d100 = true := rfl
private def d93_l0 : List DesubTree := d100 :: d93_l1
private theorem d93_l0_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 T 0 d93_l0 = true := checkDesubChildren_cons_of d100_ok d93_l1_ok
private def d93 : DesubTree := BS 0 d93_l0
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h92_st A0 d93 = true := checkDesubTree_branchS_of rfl d93_l0_ok
private def h92 : HereWit := HD d93
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,F,F,T,F,F,T] h92 = true := checkHereWit_deadDesub_of (st' := h92_st) rfl d93_ok
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,F,F,T,F,F,T] t101 = true := rfl
private def h103 : HereWit := (DF 2)
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,T,F,F,T,F,F,T] h103 = true := rfl
private def h105 : HereWit := (DF 2)
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T,T,F,F,T,F,F,T] h105 = true := rfl
private def h107_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d108_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d108_tl_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 6 d108_tl = true := rfl
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 5) d109 = true := rfl
private def d108_l5 : List DesubTree := d109 :: d108_tl
private theorem d108_l5_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 5 d108_l5 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d110 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 4) d110 = true := rfl
private def d108_l4 : List DesubTree := d110 :: d108_l5
private theorem d108_l4_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 4 d108_l4 = true := checkDesubChildren_cons_of d110_ok d108_l5_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 3) d111 = true := rfl
private def d108_l3 : List DesubTree := d111 :: d108_l4
private theorem d108_l3_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 3 d108_l3 = true := checkDesubChildren_cons_of d111_ok d108_l4_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 2) d112 = true := rfl
private def d108_l2 : List DesubTree := d112 :: d108_l3
private theorem d108_l2_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 2 d108_l2 = true := checkDesubChildren_cons_of d112_ok d108_l3_ok
private def d113 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 1) d113 = true := rfl
private def d108_l1 : List DesubTree := d113 :: d108_l2
private theorem d108_l1_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 1 d108_l1 = true := checkDesubChildren_cons_of d113_ok d108_l2_ok
private def d114 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])])
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h107_st (A0.setS 0 0) d114 = true := rfl
private def d108_l0 : List DesubTree := d114 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS1Tbl h107_st A0 0 T 0 d108_l0 = true := checkDesubChildren_cons_of d114_ok d108_l1_ok
private def d108 : DesubTree := BS 0 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h107_st A0 d108 = true := checkDesubTree_branchS_of rfl d108_l0_ok
private def h107 : HereWit := HD d108
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,F,T,T,F,F,T,F,F,T] h107 = true := checkHereWit_deadDesub_of (st' := h107_st) rfl d108_ok
private def t115 : ShortTree := PF
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,F,T,T,F,F,T,F,F,T] t115 = true := rfl
private def h117_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d118_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d118_tl_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 7 d118_tl = true := rfl
private def d119 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 6) d119 = true := rfl
private def d118_l6 : List DesubTree := d119 :: d118_tl
private theorem d118_l6_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 6 d118_l6 = true := checkDesubChildren_cons_of d119_ok d118_tl_ok
private def d120 : DesubTree := (DL 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 5) d120 = true := rfl
private def d118_l5 : List DesubTree := d120 :: d118_l6
private theorem d118_l5_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 5 d118_l5 = true := checkDesubChildren_cons_of d120_ok d118_l6_ok
private def d121 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 4) d121 = true := rfl
private def d118_l4 : List DesubTree := d121 :: d118_l5
private theorem d118_l4_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 4 d118_l4 = true := checkDesubChildren_cons_of d121_ok d118_l5_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 3) d122 = true := rfl
private def d118_l3 : List DesubTree := d122 :: d118_l4
private theorem d118_l3_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 3 d118_l3 = true := checkDesubChildren_cons_of d122_ok d118_l4_ok
private def d123 : DesubTree := (DL 0)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 2) d123 = true := rfl
private def d118_l2 : List DesubTree := d123 :: d118_l3
private theorem d118_l2_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 2 d118_l2 = true := checkDesubChildren_cons_of d123_ok d118_l3_ok
private def d124 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 1) d124 = true := rfl
private def d118_l1 : List DesubTree := d124 :: d118_l2
private theorem d118_l1_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 1 d118_l1 = true := checkDesubChildren_cons_of d124_ok d118_l2_ok
private def d125 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h117_st (A0.setS 0 0) d125 = true := rfl
private def d118_l0 : List DesubTree := d125 :: d118_l1
private theorem d118_l0_ok : checkDesubChildren certSigmaS1Tbl h117_st A0 0 T 0 d118_l0 = true := checkDesubChildren_cons_of d125_ok d118_l1_ok
private def d118 : DesubTree := BS 0 d118_l0
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h117_st A0 d118 = true := checkDesubTree_branchS_of rfl d118_l0_ok
private def h117 : HereWit := HD d118
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,F,F,T,T,F,F,T,F,F,T] h117 = true := checkHereWit_deadDesub_of (st' := h117_st) rfl d118_ok
private def t126 : ShortTree := (PR 2 2)
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t126 = true := rfl
private def t127 : ShortTree := (SL (DF 2))
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t127 = true := rfl
private def t116 : ShortTree := SN (some h117) t126 t127
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,F,T,T,F,F,T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t126_ok t127_ok
private def t106 : ShortTree := SN (some h107) t115 t116
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T,T,F,F,T,F,F,T] t106 = true := checkShortTree_node_of h107_ok t115_ok t116_ok
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T,T,F,F,T,F,F,T] t128 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t128
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,T,F,F,T,F,F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t128_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,T,F,F,T,F,F,T] t129 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t129
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,F,F,T,F,F,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t129_ok
private def t91 : ShortTree := SN (some h92) t101 t102
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,F,T,F,F,T] t91 = true := checkShortTree_node_of h92_ok t101_ok t102_ok
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T,F,F,T] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T,F,F,T] t130 = true := rfl
private def t86 : ShortTree := SN (some h87) t88 t130
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,F,F,T] t86 = true := checkShortTree_node_of h87_ok t88_ok t130_ok
private def h132 : HereWit := (DF 2)
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,T,F,F,T] h132 = true := rfl
private def h134_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d135_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d135_tl_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 7 d135_tl = true := rfl
private def d136 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 6) d136 = true := rfl
private def d135_l6 : List DesubTree := d136 :: d135_tl
private theorem d135_l6_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 6 d135_l6 = true := checkDesubChildren_cons_of d136_ok d135_tl_ok
private def d137 : DesubTree := (DL 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 5) d137 = true := rfl
private def d135_l5 : List DesubTree := d137 :: d135_l6
private theorem d135_l5_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 5 d135_l5 = true := checkDesubChildren_cons_of d137_ok d135_l6_ok
private def d138 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 4) d138 = true := rfl
private def d135_l4 : List DesubTree := d138 :: d135_l5
private theorem d135_l4_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 4 d135_l4 = true := checkDesubChildren_cons_of d138_ok d135_l5_ok
private def d139 : DesubTree := (DL 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 3) d139 = true := rfl
private def d135_l3 : List DesubTree := d139 :: d135_l4
private theorem d135_l3_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 3 d135_l3 = true := checkDesubChildren_cons_of d139_ok d135_l4_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 2) d140 = true := rfl
private def d135_l2 : List DesubTree := d140 :: d135_l3
private theorem d135_l2_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 2 d135_l2 = true := checkDesubChildren_cons_of d140_ok d135_l3_ok
private def d141 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 1) d141 = true := rfl
private def d135_l1 : List DesubTree := d141 :: d135_l2
private theorem d135_l1_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 1 d135_l1 = true := checkDesubChildren_cons_of d141_ok d135_l2_ok
private def d142 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h134_st (A0.setS 0 0) d142 = true := rfl
private def d135_l0 : List DesubTree := d142 :: d135_l1
private theorem d135_l0_ok : checkDesubChildren certSigmaS1Tbl h134_st A0 0 T 0 d135_l0 = true := checkDesubChildren_cons_of d142_ok d135_l1_ok
private def d135 : DesubTree := BS 0 d135_l0
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h134_st A0 d135 = true := checkDesubTree_branchS_of rfl d135_l0_ok
private def h134 : HereWit := HD d135
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T,T,F,F,T] h134 = true := checkHereWit_deadDesub_of (st' := h134_st) rfl d135_ok
private def t143 : ShortTree := (PR 2 2)
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T,T,F,F,T] t143 = true := rfl
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_1494 3 [T,F,T,T,F,F,T] h145 = true := rfl
private def h147 : HereWit := (DF 2)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,T,F,T,T,F,F,T] h147 = true := rfl
private def h149_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d150_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d150_tl_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 6 d150_tl = true := rfl
private def d151 : DesubTree := (DL 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 5) d151 = true := rfl
private def d150_l5 : List DesubTree := d151 :: d150_tl
private theorem d150_l5_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 5 d150_l5 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d152 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 4) d152 = true := rfl
private def d150_l4 : List DesubTree := d152 :: d150_l5
private theorem d150_l4_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 4 d150_l4 = true := checkDesubChildren_cons_of d152_ok d150_l5_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 3) d153 = true := rfl
private def d150_l3 : List DesubTree := d153 :: d150_l4
private theorem d150_l3_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 3 d150_l3 = true := checkDesubChildren_cons_of d153_ok d150_l4_ok
private def d154 : DesubTree := (DL 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 2) d154 = true := rfl
private def d150_l2 : List DesubTree := d154 :: d150_l3
private theorem d150_l2_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 2 d150_l2 = true := checkDesubChildren_cons_of d154_ok d150_l3_ok
private def d155 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 1) d155 = true := rfl
private def d150_l1 : List DesubTree := d155 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 1 d150_l1 = true := checkDesubChildren_cons_of d155_ok d150_l2_ok
private def d156_tl : List DesubTree := [(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)])]
private theorem d156_tl_ok : checkDesubChildren certSigmaS1Tbl h149_st (A0.setS 0 0) 1 F 4 d156_tl = true := rfl
private def d157 : DesubTree := (DG 0 1)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h149_st ((A0.setS 0 0).setP 1 3) d157 = true := rfl
private def d156_l3 : List DesubTree := d157 :: d156_tl
private theorem d156_l3_ok : checkDesubChildren certSigmaS1Tbl h149_st (A0.setS 0 0) 1 F 3 d156_l3 = true := checkDesubChildren_cons_of d157_ok d156_tl_ok
private def d158 : DesubTree := (DG 0 1)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h149_st ((A0.setS 0 0).setP 1 2) d158 = true := rfl
private def d156_l2 : List DesubTree := d158 :: d156_l3
private theorem d156_l2_ok : checkDesubChildren certSigmaS1Tbl h149_st (A0.setS 0 0) 1 F 2 d156_l2 = true := checkDesubChildren_cons_of d158_ok d156_l3_ok
private def d159 : DesubTree := (DG 0 1)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h149_st ((A0.setS 0 0).setP 1 1) d159 = true := rfl
private def d156_l1 : List DesubTree := d159 :: d156_l2
private theorem d156_l1_ok : checkDesubChildren certSigmaS1Tbl h149_st (A0.setS 0 0) 1 F 1 d156_l1 = true := checkDesubChildren_cons_of d159_ok d156_l2_ok
private def d160 : DesubTree := (DG 0 1)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h149_st ((A0.setS 0 0).setP 1 0) d160 = true := rfl
private def d156_l0 : List DesubTree := d160 :: d156_l1
private theorem d156_l0_ok : checkDesubChildren certSigmaS1Tbl h149_st (A0.setS 0 0) 1 F 0 d156_l0 = true := checkDesubChildren_cons_of d160_ok d156_l1_ok
private def d156 : DesubTree := BP 1 d156_l0
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 0) d156 = true := checkDesubTree_branchP_of rfl d156_l0_ok
private def d150_l0 : List DesubTree := d156 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 0 d150_l0 = true := checkDesubChildren_cons_of d156_ok d150_l1_ok
private def d150 : DesubTree := BS 0 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h149_st A0 d150 = true := checkDesubTree_branchS_of rfl d150_l0_ok
private def h149 : HereWit := HD d150
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_1494 3 [F,F,T,F,T,T,F,F,T] h149 = true := checkHereWit_deadDesub_of (st' := h149_st) rfl d150_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,F,T,F,T,T,F,F,T] t161 = true := rfl
private def t162 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) (SL (HS (SW 2000 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) (PR 8 2))
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,F,T,F,T,T,F,F,T] t162 = true := rfl
private def t148 : ShortTree := SN (some h149) t161 t162
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T,F,T,T,F,F,T] t148 = true := checkShortTree_node_of h149_ok t161_ok t162_ok
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T,F,T,T,F,F,T] t163 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t163
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,F,T,T,F,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t163_ok
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,F,T,T,F,F,T] t164 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t164
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T,T,F,F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t164_ok
private def t133 : ShortTree := SN (some h134) t143 t144
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T,T,F,F,T] t133 = true := checkShortTree_node_of h134_ok t143_ok t144_ok
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,T,F,F,T] t165 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t165
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T,F,F,T] t131 = true := checkShortTree_node_of h132_ok t133_ok t165_ok
private def t76 : ShortTree := SN (some h77) t86 t131
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,F,T] t76 = true := checkShortTree_node_of h77_ok t86_ok t131_ok
private def t62 : ShortTree := SN (some h63) t75 t76
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,F,T] t62 = true := checkShortTree_node_of h63_ok t75_ok t76_ok
private def t166 : ShortTree := (PR 8 2)
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,F,T] t166 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t166
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t166_ok
private def t167 : ShortTree := (PR 2 2)
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T,T] t167 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t167
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [T] t58 = true := checkShortTree_node_of h59_ok t60_ok t167_ok
private def t33 : ShortTree := SN none t34 t58
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1494 3 F [] t33 = true := checkShortTree_node_of rfl t34_ok t58_ok
private theorem st_1494_ok : ∃ st mv, certSigmaS1Tbl.get 1494 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1494) (mv := MF 3 F (LS (SW 1997 0 1 3 2 [0,2,1,3,5,4,6,7,8])) t33) rfl (checkSigmaMove_freeze_of rfl rfl t33_ok)

private def st_1495 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T] [T,F])] 1)
private def t169 : ShortTree := (PL 8 0)
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [F] t169 = true := rfl
private def h171 : HereWit := (DF 3)
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_1495 2 [T] h171 = true := rfl
private def h173 : HereWit := (DF 3)
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_1495 2 [T,F] h173 = true := rfl
private def h175 : HereWit := (DF 7)
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_1495 2 [T,F,F] h175 = true := rfl
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,F] t176 = true := rfl
private def h178 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1495 2 [T,F,F,T] h178 = true := rfl
private def t179 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,T,F] t179 = true := rfl
private def h181 : HereWit := (DF 3)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1495 2 [T,F,F,T,T] h181 = true := rfl
private def t182 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 7)) (SL (DF 3)))) PF) PF)) PF)
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,T,T,F] t182 = true := rfl
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,T,T,T] t183 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,T,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,F] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t184 : ShortTree := (PL 3 1)
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F,T] t184 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t184
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t184_ok
private def t185 : ShortTree := (PL 3 1)
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T,T] t185 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t185
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [T] t170 = true := checkShortTree_node_of h171_ok t172_ok t185_ok
private def t168 : ShortTree := SN none t169 t170
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1495 2 T [] t168 = true := checkShortTree_node_of rfl t169_ok t170_ok
private theorem st_1495_ok : ∃ st mv, certSigmaS1Tbl.get 1495 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1495) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t168) rfl (checkSigmaMove_freeze_of rfl rfl t168_ok)

private def st_1496 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F])] 1)
private def t187 : ShortTree := (PL 8 0)
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [F] t187 = true := rfl
private def h189 : HereWit := (DF 3)
private theorem h189_ok : checkHereWit certSigmaS1Tbl st_1496 2 [T] h189 = true := rfl
private def h191 : HereWit := (DF 3)
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_1496 2 [T,F] h191 = true := rfl
private def h193 : HereWit := (DF 7)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1496 2 [T,F,F] h193 = true := rfl
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,F] t194 = true := rfl
private def h196 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_1496 2 [T,F,F,T] h196 = true := rfl
private def t197 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,T,F] t197 = true := rfl
private def h199 : HereWit := (DF 3)
private theorem h199_ok : checkHereWit certSigmaS1Tbl st_1496 2 [T,F,F,T,T] h199 = true := rfl
private def t200 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 7)) (SL (DF 3)))) PF) PF)) PF)
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,T,T,F] t200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,T,T,T] t201 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,T,T] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t195 : ShortTree := SN (some h196) t197 t198
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t198_ok
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t202 : ShortTree := (PL 3 1)
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F,T] t202 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t202
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,F] t190 = true := checkShortTree_node_of h191_ok t192_ok t202_ok
private def t203 : ShortTree := (PL 3 1)
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T,T] t203 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t203
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [T] t188 = true := checkShortTree_node_of h189_ok t190_ok t203_ok
private def t186 : ShortTree := SN none t187 t188
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1496 2 T [] t186 = true := checkShortTree_node_of rfl t187_ok t188_ok
private theorem st_1496_ok : ∃ st mv, certSigmaS1Tbl.get 1496 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1496) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t186) rfl (checkSigmaMove_freeze_of rfl rfl t186_ok)

private def sl2 : List SigmaMove := [
  (MF 2 F (LS (SW 2001 0 2 1 0 [0,1,3,2,8,4,5,7,6])) (SN none (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 7 2) (PR 8 0))) PF) (PR 3 2))) (PR 8 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1497 sl2 = true := rfl

private def st_1498 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T])] 1)
private def h206 : HereWit := (DF 8)
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F] h206 = true := rfl
private def h208 : HereWit := (DF 7)
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F,F] h208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,F] t209 = true := rfl
private def h211 : HereWit := (DF 8)
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F,F,T] h211 = true := rfl
private def h213 : HereWit := (DF 8)
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F,F,T,F] h213 = true := rfl
private def h215 : HereWit := (DF 7)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F,F,T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,F,F] t216 = true := rfl
private def h218 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_1498 2 [F,F,T,F,F,T] h218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF)))
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,F,T,F] t219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,F,T,T] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,F,T] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t221 : ShortTree := (PL 8 0)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F,T] t221 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t221
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t221_ok
private def t222 : ShortTree := (PL 8 0)
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T,T] t222 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t222
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F,T] t210 = true := checkShortTree_node_of h211_ok t212_ok t222_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t223 : ShortTree := (PL 8 0)
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F,T] t223 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t223
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [F] t205 = true := checkShortTree_node_of h206_ok t207_ok t223_ok
private def t224 : ShortTree := (PL 8 0)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [T] t224 = true := rfl
private def t204 : ShortTree := SN none t205 t224
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1498 2 T [] t204 = true := checkShortTree_node_of rfl t205_ok t224_ok
private theorem st_1498_ok : ∃ st mv, certSigmaS1Tbl.get 1498 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1498) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t204) rfl (checkSigmaMove_freeze_of rfl rfl t204_ok)

private def st_1499 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T])] 1)
private def t225 : ShortTree := (SN none (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (PR 7 2)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1499 2 F [] t225 = true := rfl
private theorem st_1499_ok : ∃ st mv, certSigmaS1Tbl.get 1499 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1499) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t225) rfl (checkSigmaMove_freeze_of rfl rfl t225_ok)

private def sl3 : List SigmaMove := [
  (MF 2 T (LS (SW 2002 0 2 1 0 [0,1,3,2,8,4,5,7,6])) (SN none (SN (some (DF 8)) (SN (some (DF 7)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 7)) PF (SN (some (DF 8)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 8))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1500 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PR 7 2) (PR 8 0)) (PR 8 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1501 sl4 = true := rfl

private def st_1502 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t226 : ShortTree := (SN none (SN (some (DF 8)) (PR 7 2) (PR 8 0)) (SN (some (DF 3)) (SN (some (DF 7)) (PR 8 0) (PR 7 2)) (PR 3 2)))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1502 2 F [] t226 = true := rfl
private theorem st_1502_ok : ∃ st mv, certSigmaS1Tbl.get 1502 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1502) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t226) rfl (checkSigmaMove_freeze_of rfl rfl t226_ok)

private def st_1503 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t227 : ShortTree := (SN none (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (PR 7 2)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1503 2 F [] t227 = true := rfl
private theorem st_1503_ok : ∃ st mv, certSigmaS1Tbl.get 1503 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1503) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t227) rfl (checkSigmaMove_freeze_of rfl rfl t227_ok)

private def sl5 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PR 7 2) (PR 8 0)) (PR 8 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1504 sl5 = true := rfl

private def st_1505 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T])] 1)
private def t228 : ShortTree := (SN none (SN (some (DF 8)) (PR 7 2) (PR 8 0)) (SN (some (DF 3)) (SN (some (DF 7)) (PR 8 0) (PR 7 2)) (PR 3 2)))
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1505 2 F [] t228 = true := rfl
private theorem st_1505_ok : ∃ st mv, certSigmaS1Tbl.get 1505 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1505) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t228) rfl (checkSigmaMove_freeze_of rfl rfl t228_ok)

private def st_1506 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t229 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 7)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 7)) PF (SN (some (HS (SW 2004 0 1 0 0 [0,1,3,2,4,5,7,6]))) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1506 2 T [] t229 = true := rfl
private theorem st_1506_ok : ∃ st mv, certSigmaS1Tbl.get 1506 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1506) (mv := MF 2 T (LS (SW 2003 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t229) rfl (checkSigmaMove_freeze_of rfl rfl t229_ok)

private def st_1507 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def t231 : ShortTree := (SN (some (HS (SW 836 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 837 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (HS (SW 838 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PR 8 1) (SN (some (DF 2)) (SN (some (DF 8)) (PR 2 2) (PR 8 1)) PF))) PF) (PR 2 2)))
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [F] t231 = true := rfl
private def h233 : HereWit := (DF 2)
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_1507 3 [T] h233 = true := rfl
private def h235 : HereWit := (DF 8)
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_1507 3 [F,T] h235 = true := rfl
private def h237 : HereWit := (HS (SW 839 2 0 1 0 [8,6,1,2,0,7,4,3,5]))
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_1507 3 [F,F,T] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [F,F,F,T] t238 = true := rfl
private def h240 : HereWit := (HS (SW 840 2 0 1 0 [8,6,1,2,0,7,4,3,5]))
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_1507 3 [T,F,F,T] h240 = true := rfl
private def t241 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 841 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (HS (SW 842 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 843 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (HS (SW 844 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [F,T,F,F,T] t241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 845 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 846 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 8)) (SN (some (DF 2)) (SL (HS (SW 847 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF) (PR 8 1))) PF) PF)) PF)
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [T,T,F,F,T] t242 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [T,F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [F,F,T] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t243 : ShortTree := (PR 8 1)
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [T,F,T] t243 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t243
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [F,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t243_ok
private def t244 : ShortTree := (PR 2 2)
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [T,T] t244 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t244
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [T] t232 = true := checkShortTree_node_of h233_ok t234_ok t244_ok
private def t230 : ShortTree := SN none t231 t232
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1507 3 F [] t230 = true := checkShortTree_node_of rfl t231_ok t232_ok
private theorem st_1507_ok : ∃ st mv, certSigmaS1Tbl.get 1507 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1507) (mv := MF 3 F (LS (SW 2005 0 1 3 2 [0,2,1,3,5,4,6,7,8])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def sl6 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (PR 8 1))),
  (MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (SN (some (DF 3)) (SN (some (DF 5)) (PR 8 1) (PR 7 1)) (PR 3 2))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1508 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 2 F (LS (SW 2006 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (SN none (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 7 1) (PR 5 0))) PF) (PR 3 2))) (PR 5 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1510 sl7 = true := rfl

private def st_1511 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 1)
private def t245 : ShortTree := (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (SN (some (DF 3)) (SN (some (DF 5)) (PR 8 1) (PR 7 1)) (PR 3 2)))
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1511 2 F [] t245 = true := rfl
private theorem st_1511_ok : ∃ st mv, certSigmaS1Tbl.get 1511 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1511) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DL 5),(DG 8 0),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

private def st_1512 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t246 : ShortTree := (SN none (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (PR 7 1)) PF))) PF) (PR 3 2))) (PR 5 0))
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1512 2 F [] t246 = true := rfl
private theorem st_1512_ok : ∃ st mv, certSigmaS1Tbl.get 1512 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1512) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t246) rfl (checkSigmaMove_freeze_of rfl rfl t246_ok)

private def sl8 : List SigmaMove := [
  (MF 2 T (LS (SW 2007 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF))) (PL 5 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1513 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (PR 5 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 8 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 5 0) (PR 7 1)) (PR 3 2))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1514 sl9 = true := rfl

private def st_1516 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t247 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (PR 7 1)) PF))) PF) (PR 3 2))) (PR 5 0))
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1516 2 F [] t247 = true := rfl
private theorem st_1516_ok : ∃ st mv, certSigmaS1Tbl.get 1516 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1516) (mv := MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t247) rfl (checkSigmaMove_freeze_of rfl rfl t247_ok)

private def sl10 : List SigmaMove := [
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (PR 5 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PR 7 1) (PR 5 0)) (SN (some (DF 3)) (SN (some (DF 5)) (PR 5 0) (PR 7 1)) (PR 3 2))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1517 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 2 F (LS (SW 2008 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (SN none (PR 5 0) (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 8 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (PR 7 1))) PF) PF)) PF))) (PR 5 0)) (PR 3 2))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1519 sl11 = true := rfl

private def st_1520 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 3)
private def h250 : HereWit := (HS (SW 849 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F] h250 = true := rfl
private def h252 : HereWit := (HS (SW 850 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h252_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F] h252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,F] t253 = true := rfl
private def h255 : HereWit := (HS (SW 851 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F,T] h255 = true := rfl
private def h257 : HereWit := (HS (SW 852 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F,T,F] h257 = true := rfl
private def h259 : HereWit := (HS (SW 853 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h259_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F,T,F,F] h259 = true := rfl
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,F,F] t260 = true := rfl
private def h262 : HereWit := (HS (SW 854 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h262_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F,T,F,F,T] h262 = true := rfl
private def t263 : ShortTree := (SN (some (HS (SW 855 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 856 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 857 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 858 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)))
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,F,T,F] t263 = true := rfl
private def t264 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 859 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 860 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,F,T,T] t264 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def h266 : HereWit := (HS (SW 861 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,F,T,F,T] h266 = true := rfl
private def t267 : ShortTree := PF
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,T,F] t267 = true := rfl
private def t268 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 862 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 863 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 864 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 865 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (DF 1)))) (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 866 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF))) PF) PF)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,T,T] t268 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t268
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t268_ok
private def t256 : ShortTree := SN (some h257) t258 t265
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t265_ok
private def t269 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 867 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 868 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 869 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 870 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 871 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)) PF) PF)
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T,T] t269 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t269
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t269_ok
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,F] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def h271 : HereWit := (HS (SW 872 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,T] h271 = true := rfl
private def t272 : ShortTree := (PL 1 1)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,F] t272 = true := rfl
private def h274 : HereWit := (DF 1)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,T,T] h274 = true := rfl
private def h276 : HereWit := (DF 1)
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,T,T,F] h276 = true := rfl
private def h278 : HereWit := (HS (SW 873 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,T,T,F,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,F,F] t279 = true := rfl
private def h281 : HereWit := (HS (SW 874 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_1520 2 [F,T,T,F,F,T] h281 = true := rfl
private def t282 : ShortTree := (SN (some (HS (SW 875 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (HS (SW 876 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 877 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 878 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)))
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,F,T,F] t282 = true := rfl
private def t283 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 879 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 880 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,F,T,T] t283 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t283
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t283_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F,T] t284 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t284
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t284_ok
private def t285 : ShortTree := PF
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T,T] t285 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t285
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t285_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t249 : ShortTree := SN (some h250) t251 t270
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [F] t249 = true := checkShortTree_node_of h250_ok t251_ok t270_ok
private def h287 : HereWit := (DF 1)
private theorem h287_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T] h287 = true := rfl
private def h289 : HereWit := (DF 1)
private theorem h289_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T,F] h289 = true := rfl
private def h291 : HereWit := (HS (SW 881 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T,F,F] h291 = true := rfl
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,F] t292 = true := rfl
private def h294 : HereWit := (HS (SW 882 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h294_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T,F,F,T] h294 = true := rfl
private def h296 : HereWit := (HS (SW 883 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T,F,F,T,F] h296 = true := rfl
private def h298 : HereWit := (HS (SW 884 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_1520 2 [T,F,F,T,F,F] h298 = true := rfl
private def t299 : ShortTree := PF
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,F,F,F] t299 = true := rfl
private def t300 : ShortTree := (SN (some (HS (SW 885 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 886 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 887 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 888 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 889 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SL (DF 1)) PF)) PF) PF))
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,F,F,T] t300 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,F,F] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t301 : ShortTree := (SN (some (HS (SW 890 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 891 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 892 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,F,T] t301 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t301
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t301_ok
private def t302 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 893 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 894 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 895 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 896 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)))) PF) PF)) PF) PF)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T,T] t302 = true := rfl
private def t293 : ShortTree := SN (some h294) t295 t302
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F,T] t293 = true := checkShortTree_node_of h294_ok t295_ok t302_ok
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,F] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t303 : ShortTree := (PL 1 1)
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F,T] t303 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t303
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,F] t288 = true := checkShortTree_node_of h289_ok t290_ok t303_ok
private def t304 : ShortTree := (PL 1 1)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T,T] t304 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t304
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [T] t286 = true := checkShortTree_node_of h287_ok t288_ok t304_ok
private def t248 : ShortTree := SN none t249 t286
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1520 2 T [] t248 = true := checkShortTree_node_of rfl t249_ok t286_ok
private theorem st_1520_ok : ∃ st mv, certSigmaS1Tbl.get 1520 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1520) (mv := MF 2 T (LS (SW 2009 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t248) rfl (checkSigmaMove_freeze_of rfl rfl t248_ok)

private def st_1521 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T] [T,F])] 1)
private def t306 : ShortTree := (PL 4 0)
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [F] t306 = true := rfl
private def h308 : HereWit := (DF 2)
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_1521 1 [T] h308 = true := rfl
private def h310 : HereWit := (DF 2)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_1521 1 [T,F] h310 = true := rfl
private def h312 : HereWit := (HS (SW 1522 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_1521 1 [T,F,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,F,F] t313 = true := rfl
private def h315 : HereWit := (DF 6)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_1521 1 [T,F,F,T] h315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,F,T,F] t316 = true := rfl
private def t317 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1523 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 6)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,F,T,T] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t318 : ShortTree := (PL 2 1)
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F,T] t318 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t318
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t318_ok
private def t319 : ShortTree := (PL 2 1)
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T,T] t319 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t319
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [T] t307 = true := checkShortTree_node_of h308_ok t309_ok t319_ok
private def t305 : ShortTree := SN none t306 t307
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1521 1 T [] t305 = true := checkShortTree_node_of rfl t306_ok t307_ok
private theorem st_1521_ok : ∃ st mv, certSigmaS1Tbl.get 1521 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1521) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t305) rfl (checkSigmaMove_freeze_of rfl rfl t305_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1522 sl12 = true := rfl

private def st_1524 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F]),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T] [T,F,F])] 1)
private def lst_1524 : SState := ⟨st_1524.frags, setBit4 st_1524.lmask 1⟩
private def d320_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d320_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1524 A0 0 T 1 d320_tl = true := rfl
private def d321_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4)])]
private theorem d321_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 6 d321_tl = true := rfl
private def d322 : DesubTree := (BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 5) d322 = true := rfl
private def d321_l5 : List DesubTree := d322 :: d321_tl
private theorem d321_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 5 d321_l5 = true := checkDesubChildren_cons_of d322_ok d321_tl_ok
private def d323 : DesubTree := (DG 2 1)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 4) d323 = true := rfl
private def d321_l4 : List DesubTree := d323 :: d321_l5
private theorem d321_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 4 d321_l4 = true := checkDesubChildren_cons_of d323_ok d321_l5_ok
private def d324 : DesubTree := (DG 2 1)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 3) d324 = true := rfl
private def d321_l3 : List DesubTree := d324 :: d321_l4
private theorem d321_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 3 d321_l3 = true := checkDesubChildren_cons_of d324_ok d321_l4_ok
private def d325 : DesubTree := (DG 2 1)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 2) d325 = true := rfl
private def d321_l2 : List DesubTree := d325 :: d321_l3
private theorem d321_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 2 d321_l2 = true := checkDesubChildren_cons_of d325_ok d321_l3_ok
private def d326 : DesubTree := (DG 2 1)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 1) d326 = true := rfl
private def d321_l1 : List DesubTree := d326 :: d321_l2
private theorem d321_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 1 d321_l1 = true := checkDesubChildren_cons_of d326_ok d321_l2_ok
private def d327 : DesubTree := (DG 2 1)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl lst_1524 ((A0.setS 0 0).setP 1 0) d327 = true := rfl
private def d321_l0 : List DesubTree := d327 :: d321_l1
private theorem d321_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1524 (A0.setS 0 0) 1 F 0 d321_l0 = true := checkDesubChildren_cons_of d327_ok d321_l1_ok
private def d321 : DesubTree := BP 1 d321_l0
private theorem d321_ok : checkDesubTree certSigmaS1Tbl lst_1524 (A0.setS 0 0) d321 = true := checkDesubTree_branchP_of rfl d321_l0_ok
private def d320_l0 : List DesubTree := d321 :: d320_tl
private theorem d320_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1524 A0 0 T 0 d320_l0 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d320 : DesubTree := BS 0 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS1Tbl lst_1524 A0 d320 = true := checkDesubTree_branchS_of rfl d320_l0_ok
private def h330 : HereWit := (DF 4)
private theorem h330_ok : checkHereWit certSigmaS1Tbl st_1524 1 [F] h330 = true := rfl
private def h332 : HereWit := (DF 4)
private theorem h332_ok : checkHereWit certSigmaS1Tbl st_1524 1 [F,F] h332 = true := rfl
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,F,F] t333 = true := rfl
private def h335 : HereWit := (HS (SW 1525 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_1524 1 [T,F,F] h335 = true := rfl
private def t336 : ShortTree := (PR 4 0)
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,T,F,F] t336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1526 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF)) PF))) (PR 4 0)) PF)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,T,F,F] t337 = true := rfl
private def t334 : ShortTree := SN (some h335) t336 t337
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,F,F] t334 = true := checkShortTree_node_of h335_ok t336_ok t337_ok
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t338 : ShortTree := (PR 4 0)
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,F] t338 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t338
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F] t329 = true := checkShortTree_node_of h330_ok t331_ok t338_ok
private def h340 : HereWit := (DF 2)
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_1524 1 [T] h340 = true := rfl
private def h342 : HereWit := (HS (SW 1527 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h342_ok : checkHereWit certSigmaS1Tbl st_1524 1 [F,T] h342 = true := rfl
private def h344 : HereWit := (HS (SW 1528 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h344_ok : checkHereWit certSigmaS1Tbl st_1524 1 [F,F,T] h344 = true := rfl
private def t345 : ShortTree := PF
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,F,F,T] t345 = true := rfl
private def h347 : HereWit := (DF 4)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1524 1 [T,F,F,T] h347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,T,F,F,T] t348 = true := rfl
private def t349 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1529 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF)) PF)
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,T,F,F,T] t349 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,F,F,T] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,F,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t350 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 2))) PF) PF)) PF))) PF) PF)
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,F,T] t350 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t350
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [F,T] t341 = true := checkShortTree_node_of h342_ok t343_ok t350_ok
private def t351 : ShortTree := (PR 2 2)
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T,T] t351 = true := rfl
private def t339 : ShortTree := SN (some h340) t341 t351
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [T] t339 = true := checkShortTree_node_of h340_ok t341_ok t351_ok
private def t328 : ShortTree := SN none t329 t339
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1524 1 F [] t328 = true := checkShortTree_node_of rfl t329_ok t339_ok
private theorem st_1524_ok : ∃ st mv, certSigmaS1Tbl.get 1524 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1524) (mv := MF 1 F (LD d320) t328) rfl (checkSigmaMove_freeze_of rfl d320_ok t328_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1525 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1527 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1529 sl15 = true := rfl

private def st_1530 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T])] 1)
private def h354 : HereWit := (DF 4)
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_1530 1 [F] h354 = true := rfl
private def h356 : HereWit := (HS (SW 1528 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_1530 1 [F,F] h356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [F,F,F] t357 = true := rfl
private def t358 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [F,F,T] t358 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [F,F] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def t359 : ShortTree := (PL 4 0)
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [F,T] t359 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t359
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [F] t353 = true := checkShortTree_node_of h354_ok t355_ok t359_ok
private def t360 : ShortTree := (PL 4 0)
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [T] t360 = true := rfl
private def t352 : ShortTree := SN none t353 t360
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_1530 1 T [] t352 = true := checkShortTree_node_of rfl t353_ok t360_ok
private theorem st_1530_ok : ∃ st mv, certSigmaS1Tbl.get 1530 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1530) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t352) rfl (checkSigmaMove_freeze_of rfl rfl t352_ok)

private def st_1531 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F])] 1)
private def t362 : ShortTree := (PL 4 0)
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [F] t362 = true := rfl
private def h364 : HereWit := (DF 2)
private theorem h364_ok : checkHereWit certSigmaS1Tbl st_1531 1 [T] h364 = true := rfl
private def h366 : HereWit := (DF 2)
private theorem h366_ok : checkHereWit certSigmaS1Tbl st_1531 1 [T,F] h366 = true := rfl
private def h368 : HereWit := (DF 4)
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_1531 1 [T,F,F] h368 = true := rfl
private def t369 : ShortTree := PF
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,F,F] t369 = true := rfl
private def h371 : HereWit := (DF 6)
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_1531 1 [T,F,F,T] h371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,F,T,F] t372 = true := rfl
private def t373 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1532 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,F,T,T] t373 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t373
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,F,T] t370 = true := checkShortTree_node_of h371_ok t372_ok t373_ok
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,F] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t374 : ShortTree := (PL 2 1)
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F,T] t374 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t374
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,F] t365 = true := checkShortTree_node_of h366_ok t367_ok t374_ok
private def t375 : ShortTree := (PL 2 1)
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T,T] t375 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t375
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [T] t363 = true := checkShortTree_node_of h364_ok t365_ok t375_ok
private def t361 : ShortTree := SN none t362 t363
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1531 1 T [] t361 = true := checkShortTree_node_of rfl t362_ok t363_ok
private theorem st_1531_ok : ∃ st mv, certSigmaS1Tbl.get 1531 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1531) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t361) rfl (checkSigmaMove_freeze_of rfl rfl t361_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1532 sl16 = true := rfl

private def st_1533 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F])] 1)
private def t377 : ShortTree := (PR 4 0)
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [F] t377 = true := rfl
private def h379 : HereWit := (DF 2)
private theorem h379_ok : checkHereWit certSigmaS1Tbl st_1533 1 [T] h379 = true := rfl
private def h381 : HereWit := (DF 4)
private theorem h381_ok : checkHereWit certSigmaS1Tbl st_1533 1 [F,T] h381 = true := rfl
private def h383 : HereWit := (DF 4)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_1533 1 [F,F,T] h383 = true := rfl
private def t384 : ShortTree := PF
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [F,F,F,T] t384 = true := rfl
private def h386 : HereWit := (DF 4)
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_1533 1 [T,F,F,T] h386 = true := rfl
private def t387 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [F,T,F,F,T] t387 = true := rfl
private def t388 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1534 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HS (SW 1535 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) PF)) PF)
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [T,T,F,F,T] t388 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [T,F,F,T] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [F,F,T] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t389 : ShortTree := (PR 4 0)
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [T,F,T] t389 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t389
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [F,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t389_ok
private def t390 : ShortTree := (PR 2 2)
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [T,T] t390 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t390
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [T] t378 = true := checkShortTree_node_of h379_ok t380_ok t390_ok
private def t376 : ShortTree := SN none t377 t378
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1533 1 F [] t376 = true := checkShortTree_node_of rfl t377_ok t378_ok
private theorem st_1533_ok : ∃ st mv, certSigmaS1Tbl.get 1533 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1533) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t376) rfl (checkSigmaMove_freeze_of rfl rfl t376_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1534 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 1 T (LS (SW 2010 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1536 sl18 = true := rfl

private def st_1537 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F])] 1)
private def t392 : ShortTree := (PL 4 0)
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [F] t392 = true := rfl
private def h394 : HereWit := (DF 2)
private theorem h394_ok : checkHereWit certSigmaS1Tbl st_1537 1 [T] h394 = true := rfl
private def h396 : HereWit := (DF 2)
private theorem h396_ok : checkHereWit certSigmaS1Tbl st_1537 1 [T,F] h396 = true := rfl
private def h398 : HereWit := (DF 4)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_1537 1 [T,F,F] h398 = true := rfl
private def t399 : ShortTree := PF
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,F,F] t399 = true := rfl
private def h401 : HereWit := (DF 4)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_1537 1 [T,F,F,T] h401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1538 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,F,T,F] t402 = true := rfl
private def t403 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,F,T,T] t403 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,F,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,F] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t404 : ShortTree := (PL 2 1)
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F,T] t404 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t404
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,F] t395 = true := checkShortTree_node_of h396_ok t397_ok t404_ok
private def t405 : ShortTree := (PL 2 1)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T,T] t405 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t405
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [T] t393 = true := checkShortTree_node_of h394_ok t395_ok t405_ok
private def t391 : ShortTree := SN none t392 t393
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1537 1 T [] t391 = true := checkShortTree_node_of rfl t392_ok t393_ok
private theorem st_1537_ok : ∃ st mv, certSigmaS1Tbl.get 1537 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1537) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t391) rfl (checkSigmaMove_freeze_of rfl rfl t391_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1538 sl19 = true := rfl

private def st_1539 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T])] 1)
private def t407 : ShortTree := (PR 4 0)
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [F] t407 = true := rfl
private def h409 : HereWit := (DF 2)
private theorem h409_ok : checkHereWit certSigmaS1Tbl st_1539 1 [T] h409 = true := rfl
private def h411 : HereWit := (DF 4)
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_1539 1 [F,T] h411 = true := rfl
private def h413 : HereWit := (DF 4)
private theorem h413_ok : checkHereWit certSigmaS1Tbl st_1539 1 [F,F,T] h413 = true := rfl
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [F,F,F,T] t414 = true := rfl
private def h416 : HereWit := (DF 4)
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_1539 1 [T,F,F,T] h416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [F,T,F,F,T] t417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1540 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [T,T,F,F,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [T,F,F,T] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [F,F,T] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t419 : ShortTree := (PR 4 0)
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [T,F,T] t419 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t419
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [F,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t419_ok
private def t420 : ShortTree := (PR 2 2)
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [T,T] t420 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t420
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [T] t408 = true := checkShortTree_node_of h409_ok t410_ok t420_ok
private def t406 : ShortTree := SN none t407 t408
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1539 1 F [] t406 = true := checkShortTree_node_of rfl t407_ok t408_ok
private theorem st_1539_ok : ∃ st mv, certSigmaS1Tbl.get 1539 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1539) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t406) rfl (checkSigmaMove_freeze_of rfl rfl t406_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1540 sl20 = true := rfl

private def st_1541 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def t422 : ShortTree := (PR 4 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [F] t422 = true := rfl
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_1541 1 [T] h424 = true := rfl
private def h426 : HereWit := (DF 4)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_1541 1 [F,T] h426 = true := rfl
private def h428 : HereWit := (DF 4)
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_1541 1 [F,F,T] h428 = true := rfl
private def t429 : ShortTree := PF
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [F,F,F,T] t429 = true := rfl
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS1Tbl st_1541 1 [T,F,F,T] h431 = true := rfl
private def t432 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [F,T,F,F,T] t432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1542 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [T,T,F,F,T] t433 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [T,F,F,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [F,F,T] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t434 : ShortTree := (PR 4 0)
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [T,F,T] t434 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t434
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t434_ok
private def t435 : ShortTree := (PR 2 2)
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [T,T] t435 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t435
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [T] t423 = true := checkShortTree_node_of h424_ok t425_ok t435_ok
private def t421 : ShortTree := SN none t422 t423
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1541 1 F [] t421 = true := checkShortTree_node_of rfl t422_ok t423_ok
private theorem st_1541_ok : ∃ st mv, certSigmaS1Tbl.get 1541 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1541) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LS (SW 2011 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1542 sl21 = true := rfl

private def st_1544 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F])] 1)
private def t436 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1544 1 T [] t436 = true := rfl
private theorem st_1544_ok : ∃ st mv, certSigmaS1Tbl.get 1544 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1544) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t436) rfl (checkSigmaMove_freeze_of rfl rfl t436_ok)

private def st_1545 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F])] 1)
private def t437 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1546 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0))
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1545 1 T [] t437 = true := rfl
private theorem st_1545_ok : ∃ st mv, certSigmaS1Tbl.get 1545 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1545) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t437) rfl (checkSigmaMove_freeze_of rfl rfl t437_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1546 sl22 = true := rfl

private def st_1547 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T])] 1)
private def h440 : HereWit := (DF 4)
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_1547 1 [F] h440 = true := rfl
private def h442 : HereWit := (DF 4)
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_1547 1 [F,F] h442 = true := rfl
private def t443 : ShortTree := PF
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,F,F] t443 = true := rfl
private def h445 : HereWit := (DF 4)
private theorem h445_ok : checkHereWit certSigmaS1Tbl st_1547 1 [F,F,T] h445 = true := rfl
private def t446 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 1548 0 2 0 0 [0,4,1,2,3,6,5]))) PF) PF))) PF) PF)))
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,F,T,F] t446 = true := rfl
private def t447 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1549 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1550 0 2 0 0 [0,4,1,2,3,6,5])))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,F,T,T] t447 = true := rfl
private def t444 : ShortTree := SN (some h445) t446 t447
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,F,T] t444 = true := checkShortTree_node_of h445_ok t446_ok t447_ok
private def t441 : ShortTree := SN (some h442) t443 t444
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,F] t441 = true := checkShortTree_node_of h442_ok t443_ok t444_ok
private def t448 : ShortTree := (PL 4 0)
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F,T] t448 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t448
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [F] t439 = true := checkShortTree_node_of h440_ok t441_ok t448_ok
private def t449 : ShortTree := (PL 4 0)
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [T] t449 = true := rfl
private def t438 : ShortTree := SN none t439 t449
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1547 1 T [] t438 = true := checkShortTree_node_of rfl t439_ok t449_ok
private theorem st_1547_ok : ∃ st mv, certSigmaS1Tbl.get 1547 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1547) (mv := MF 1 T (LS (SW 2012 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t438) rfl (checkSigmaMove_freeze_of rfl rfl t438_ok)

private def st_1548 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 0)
private def h452 : HereWit := (DF 0)
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_1548 0 [F] h452 = true := rfl
private def h454 : HereWit := (DF 0)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_1548 0 [F,F] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,F,F] t455 = true := rfl
private def h457 : HereWit := (DF 0)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_1548 0 [F,F,T] h457 = true := rfl
private def t458 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,F,T,F] t458 = true := rfl
private def t459 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2014 1 0 0 0 [1,2,0])))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,F,T,T] t459 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,F,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t460 : ShortTree := (PL 0 0)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F,T] t460 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t460
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [F] t451 = true := checkShortTree_node_of h452_ok t453_ok t460_ok
private def t461 : ShortTree := (PL 0 0)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [T] t461 = true := rfl
private def t450 : ShortTree := SN none t451 t461
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1548 0 T [] t450 = true := checkShortTree_node_of rfl t451_ok t461_ok
private theorem st_1548_ok : ∃ st mv, certSigmaS1Tbl.get 1548 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1548) (mv := MF 0 T (LS (SW 2013 0 1 0 0 [0,1,2,3,4,5,6])) t450) rfl (checkSigmaMove_freeze_of rfl rfl t450_ok)

private def st_1549 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 0)
private def h464 : HereWit := (DF 0)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_1549 0 [F] h464 = true := rfl
private def h466 : HereWit := (DF 0)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_1549 0 [F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 0)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_1549 0 [F,F,T] h469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 3)) PF) PF))) PF) PF)))
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,F,T,F] t470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,F,T,T] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t472 : ShortTree := (PL 0 0)
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F,T] t472 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t472
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [F] t463 = true := checkShortTree_node_of h464_ok t465_ok t472_ok
private def t473 : ShortTree := (PL 0 0)
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [T] t473 = true := rfl
private def t462 : ShortTree := SN none t463 t473
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1549 0 T [] t462 = true := checkShortTree_node_of rfl t463_ok t473_ok
private theorem st_1549_ok : ∃ st mv, certSigmaS1Tbl.get 1549 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1549) (mv := MF 0 T (LS (SW 2015 0 1 0 0 [0,1,2,3,4,5,6])) t462) rfl (checkSigmaMove_freeze_of rfl rfl t462_ok)

private def st_1550 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t475 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 2014 1 0 0 0 [1,0,2]))) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1550 0 F [F] t475 = true := rfl
private def t476 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_1550 0 F [T] t476 = true := rfl
private def t474 : ShortTree := SN none t475 t476
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1550 0 F [] t474 = true := checkShortTree_node_of rfl t475_ok t476_ok
private theorem st_1550_ok : ∃ st mv, certSigmaS1Tbl.get 1550 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1550) (mv := MF 0 F (LS (SW 2016 0 1 0 0 [0,1,2,3,4,5,6])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_1551 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F])] 1)
private def t478 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1552 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) PF) PF)))
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [F] t478 = true := rfl
private def h480 : HereWit := (DF 2)
private theorem h480_ok : checkHereWit certSigmaS1Tbl st_1551 1 [T] h480 = true := rfl
private def h482 : HereWit := (DF 2)
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_1551 1 [T,F] h482 = true := rfl
private def h484 : HereWit := (HS (SW 1553 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_1551 1 [T,F,F] h484 = true := rfl
private def t485 : ShortTree := PF
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,F,F,F] t485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1554 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,F,F,T] t486 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,F,F] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def t487 : ShortTree := (PL 2 1)
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,F,T] t487 = true := rfl
private def t481 : ShortTree := SN (some h482) t483 t487
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,F] t481 = true := checkShortTree_node_of h482_ok t483_ok t487_ok
private def t488 : ShortTree := (PL 2 1)
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T,T] t488 = true := rfl
private def t479 : ShortTree := SN (some h480) t481 t488
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [T] t479 = true := checkShortTree_node_of h480_ok t481_ok t488_ok
private def t477 : ShortTree := SN none t478 t479
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1551 1 T [] t477 = true := checkShortTree_node_of rfl t478_ok t479_ok
private theorem st_1551_ok : ∃ st mv, certSigmaS1Tbl.get 1551 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1551) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1552 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1554 sl24 = true := rfl

private def st_1555 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T])] 1)
private def h491 : HereWit := (DF 4)
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_1555 1 [F] h491 = true := rfl
private def h493 : HereWit := (HS (SW 1529 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_1555 1 [F,F] h493 = true := rfl
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,F,F] t494 = true := rfl
private def h496 : HereWit := (DF 4)
private theorem h496_ok : checkHereWit certSigmaS1Tbl st_1555 1 [F,F,T] h496 = true := rfl
private def t497 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1540 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0))
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,F,T,F] t497 = true := rfl
private def t498 : ShortTree := (PL 4 0)
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,F,T,T] t498 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,F,T] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,F] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t499 : ShortTree := (PL 4 0)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F,T] t499 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t499
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [F] t490 = true := checkShortTree_node_of h491_ok t492_ok t499_ok
private def t500 : ShortTree := (PL 4 0)
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [T] t500 = true := rfl
private def t489 : ShortTree := SN none t490 t500
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1555 1 T [] t489 = true := checkShortTree_node_of rfl t490_ok t500_ok
private theorem st_1555_ok : ∃ st mv, certSigmaS1Tbl.get 1555 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1555) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def st_1556 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F])] 1)
private def t501 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1557 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1556 1 T [] t501 = true := rfl
private theorem st_1556_ok : ∃ st mv, certSigmaS1Tbl.get 1556 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1556) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t501) rfl (checkSigmaMove_freeze_of rfl rfl t501_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1557 sl25 = true := rfl

private def st_1558 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 1)
private def t502 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1559 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1558 1 T [] t502 = true := rfl
private theorem st_1558_ok : ∃ st mv, certSigmaS1Tbl.get 1558 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1558) (mv := MF 1 T (LS (SW 2017 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t502) rfl (checkSigmaMove_freeze_of rfl rfl t502_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LS (SW 2018 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1559 sl26 = true := rfl

private def st_1560 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 1)
private def h505 : HereWit := (DF 4)
private theorem h505_ok : checkHereWit certSigmaS1Tbl st_1560 1 [F] h505 = true := rfl
private def h507 : HereWit := (DF 4)
private theorem h507_ok : checkHereWit certSigmaS1Tbl st_1560 1 [F,F] h507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,F,F] t508 = true := rfl
private def h510 : HereWit := (DF 4)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_1560 1 [F,F,T] h510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1548 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,F,T,F] t511 = true := rfl
private def t512 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1561 0 2 0 0 [0,4,1,2,3,6,5])))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,F,T,T] t512 = true := rfl
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,F] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def t513 : ShortTree := (PL 4 0)
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F,T] t513 = true := rfl
private def t504 : ShortTree := SN (some h505) t506 t513
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [F] t504 = true := checkShortTree_node_of h505_ok t506_ok t513_ok
private def t514 : ShortTree := (PL 4 0)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [T] t514 = true := rfl
private def t503 : ShortTree := SN none t504 t514
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1560 1 T [] t503 = true := checkShortTree_node_of rfl t504_ok t514_ok
private theorem st_1560_ok : ∃ st mv, certSigmaS1Tbl.get 1560 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1560) (mv := MF 1 T (LS (SW 2019 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t503) rfl (checkSigmaMove_freeze_of rfl rfl t503_ok)

private def st_1561 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t516 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1561 0 F [F] t516 = true := rfl
private def t517 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2014 1 0 0 0 [0,1,2]))) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_1561 0 F [T] t517 = true := rfl
private def t515 : ShortTree := SN none t516 t517
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1561 0 F [] t515 = true := checkShortTree_node_of rfl t516_ok t517_ok
private theorem st_1561_ok : ∃ st mv, certSigmaS1Tbl.get 1561 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1561) (mv := MF 0 F (LS (SW 2020 0 1 0 0 [0,1,2,3,4,5,6])) t515) rfl (checkSigmaMove_freeze_of rfl rfl t515_ok)

private def st_1562 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 1)
private def h520 : HereWit := (DF 4)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_1562 1 [F] h520 = true := rfl
private def h522 : HereWit := (DF 4)
private theorem h522_ok : checkHereWit certSigmaS1Tbl st_1562 1 [F,F] h522 = true := rfl
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,F,F] t523 = true := rfl
private def h525 : HereWit := (DF 4)
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_1562 1 [F,F,T] h525 = true := rfl
private def t526 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1549 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1559 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,F,T,F] t526 = true := rfl
private def t527 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,F,T,T] t527 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,F,T] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t528 : ShortTree := (PL 4 0)
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F,T] t528 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t528
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [F] t519 = true := checkShortTree_node_of h520_ok t521_ok t528_ok
private def t529 : ShortTree := (PL 4 0)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [T] t529 = true := rfl
private def t518 : ShortTree := SN none t519 t529
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1562 1 T [] t518 = true := checkShortTree_node_of rfl t519_ok t529_ok
private theorem st_1562_ok : ∃ st mv, certSigmaS1Tbl.get 1562 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1562) (mv := MF 1 T (LS (SW 2021 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_1563 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F])] 1)
private def h532 : HereWit := (DF 4)
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_1563 1 [F] h532 = true := rfl
private def t533 : ShortTree := (PL 4 0)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,F] t533 = true := rfl
private def h535 : HereWit := (HS (SW 1564 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_1563 1 [F,T] h535 = true := rfl
private def t536 : ShortTree := (PL 2 1)
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,T,F] t536 = true := rfl
private def h538 : HereWit := (DF 2)
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_1563 1 [F,T,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (HS (SW 1565 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) PF)
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,T,T,F] t539 = true := rfl
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,T,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,T,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t541 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [T] t541 = true := rfl
private def t530 : ShortTree := SN none t531 t541
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1563 1 T [] t530 = true := checkShortTree_node_of rfl t531_ok t541_ok
private theorem st_1563_ok : ∃ st mv, certSigmaS1Tbl.get 1563 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1563) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1564 sl27 = true := rfl

private def st_1566 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t542 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1566 1 T [] t542 = true := rfl
private theorem st_1566_ok : ∃ st mv, certSigmaS1Tbl.get 1566 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1566) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t542) rfl (checkSigmaMove_freeze_of rfl rfl t542_ok)

private def st_1567 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t544 : ShortTree := (PL 4 0)
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [F] t544 = true := rfl
private def h546 : HereWit := (DF 2)
private theorem h546_ok : checkHereWit certSigmaS1Tbl st_1567 1 [T] h546 = true := rfl
private def h548 : HereWit := (DF 2)
private theorem h548_ok : checkHereWit certSigmaS1Tbl st_1567 1 [T,F] h548 = true := rfl
private def h550 : HereWit := (DF 4)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_1567 1 [T,F,F] h550 = true := rfl
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,F,F] t551 = true := rfl
private def h553 : HereWit := (DF 4)
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_1567 1 [T,F,F,T] h553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1568 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,F,T,F] t554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,F,T,T] t555 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t556 : ShortTree := (PL 2 1)
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F,T] t556 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t556
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,F] t547 = true := checkShortTree_node_of h548_ok t549_ok t556_ok
private def t557 : ShortTree := (PL 2 1)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T,T] t557 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t557
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [T] t545 = true := checkShortTree_node_of h546_ok t547_ok t557_ok
private def t543 : ShortTree := SN none t544 t545
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1567 1 T [] t543 = true := checkShortTree_node_of rfl t544_ok t545_ok
private theorem st_1567_ok : ∃ st mv, certSigmaS1Tbl.get 1567 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1567) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1568 sl28 = true := rfl

private def st_1569 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def h560 : HereWit := (DF 4)
private theorem h560_ok : checkHereWit certSigmaS1Tbl st_1569 1 [F] h560 = true := rfl
private def h562 : HereWit := (DF 4)
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_1569 1 [F,F] h562 = true := rfl
private def t563 : ShortTree := PF
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,F,F] t563 = true := rfl
private def h565 : HereWit := (DF 4)
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_1569 1 [F,F,T] h565 = true := rfl
private def t566 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1550 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 1561 0 2 0 0 [4,0,2,1,3,5,6]))) PF) PF))) PF) PF)))
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,F,T,F] t566 = true := rfl
private def t567 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,F,T,T] t567 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,F,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t568 : ShortTree := (PL 4 0)
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F,T] t568 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t568
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [F] t559 = true := checkShortTree_node_of h560_ok t561_ok t568_ok
private def t569 : ShortTree := (PL 4 0)
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [T] t569 = true := rfl
private def t558 : ShortTree := SN none t559 t569
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1569 1 T [] t558 = true := checkShortTree_node_of rfl t559_ok t569_ok
private theorem st_1569_ok : ∃ st mv, certSigmaS1Tbl.get 1569 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1569) (mv := MF 1 T (LS (SW 2022 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def st_1570 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T]),(SF [0,0] [[T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T] [T,F,T])] 1)
private def h572 : HereWit := (DF 4)
private theorem h572_ok : checkHereWit certSigmaS1Tbl st_1570 1 [F] h572 = true := rfl
private def h574 : HereWit := (HS (SW 1527 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h574_ok : checkHereWit certSigmaS1Tbl st_1570 1 [F,F] h574 = true := rfl
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,F,F] t575 = true := rfl
private def h577 : HereWit := (DF 4)
private theorem h577_ok : checkHereWit certSigmaS1Tbl st_1570 1 [F,F,T] h577 = true := rfl
private def t578 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,F,T,F] t578 = true := rfl
private def t579 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1564 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,F,T,T] t579 = true := rfl
private def t576 : ShortTree := SN (some h577) t578 t579
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,F,T] t576 = true := checkShortTree_node_of h577_ok t578_ok t579_ok
private def t573 : ShortTree := SN (some h574) t575 t576
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t576_ok
private def t580 : ShortTree := (PL 4 0)
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F,T] t580 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t580
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [F] t571 = true := checkShortTree_node_of h572_ok t573_ok t580_ok
private def t581 : ShortTree := (PL 4 0)
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [T] t581 = true := rfl
private def t570 : ShortTree := SN none t571 t581
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1570 1 T [] t570 = true := checkShortTree_node_of rfl t571_ok t581_ok
private theorem st_1570_ok : ∃ st mv, certSigmaS1Tbl.get 1570 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1570) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t570) rfl (checkSigmaMove_freeze_of rfl rfl t570_ok)

private def st_1571 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F])] 1)
private def h584 : HereWit := (DF 4)
private theorem h584_ok : checkHereWit certSigmaS1Tbl st_1571 1 [F] h584 = true := rfl
private def h586 : HereWit := (DF 4)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1571 1 [F,F] h586 = true := rfl
private def t587 : ShortTree := PF
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [F,F,F] t587 = true := rfl
private def h589 : HereWit := (DF 4)
private theorem h589_ok : checkHereWit certSigmaS1Tbl st_1571 1 [T,F,F] h589 = true := rfl
private def t590 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1572 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HS (SW 1573 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) PF))) PF)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [F,T,F,F] t590 = true := rfl
private def t591 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1574 0 2 0 0 [0,4,1,2,3,6,5])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [T,T,F,F] t591 = true := rfl
private def t588 : ShortTree := SN (some h589) t590 t591
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [T,F,F] t588 = true := checkShortTree_node_of h589_ok t590_ok t591_ok
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [F,F] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t592 : ShortTree := (PR 4 0)
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [T,F] t592 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t592
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [F] t583 = true := checkShortTree_node_of h584_ok t585_ok t592_ok
private def t593 : ShortTree := (PR 4 0)
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [T] t593 = true := rfl
private def t582 : ShortTree := SN none t583 t593
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1571 1 F [] t582 = true := checkShortTree_node_of rfl t583_ok t593_ok
private theorem st_1571_ok : ∃ st mv, certSigmaS1Tbl.get 1571 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1571) (mv := MF 1 F (LS (SW 2023 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t582) rfl (checkSigmaMove_freeze_of rfl rfl t582_ok)

private def st_1572 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 0)
private def h596 : HereWit := (DF 0)
private theorem h596_ok : checkHereWit certSigmaS1Tbl st_1572 0 [F] h596 = true := rfl
private def h598 : HereWit := (DF 0)
private theorem h598_ok : checkHereWit certSigmaS1Tbl st_1572 0 [F,F] h598 = true := rfl
private def t599 : ShortTree := PF
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [F,F,F] t599 = true := rfl
private def h601 : HereWit := (DF 0)
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_1572 0 [T,F,F] h601 = true := rfl
private def t602 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [F,T,F,F] t602 = true := rfl
private def t603 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [T,T,F,F] t603 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [T,F,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [F,F] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t604 : ShortTree := (PR 0 0)
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [T,F] t604 = true := rfl
private def t595 : ShortTree := SN (some h596) t597 t604
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [F] t595 = true := checkShortTree_node_of h596_ok t597_ok t604_ok
private def t605 : ShortTree := (PR 0 0)
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [T] t605 = true := rfl
private def t594 : ShortTree := SN none t595 t605
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1572 0 F [] t594 = true := checkShortTree_node_of rfl t595_ok t605_ok
private theorem st_1572_ok : ∃ st mv, certSigmaS1Tbl.get 1572 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1572) (mv := MF 0 F (LS (SW 2024 0 1 0 0 [0,1,2,3,4,5,6])) t594) rfl (checkSigmaMove_freeze_of rfl rfl t594_ok)

private def st_1573 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h608 : HereWit := (DF 0)
private theorem h608_ok : checkHereWit certSigmaS1Tbl st_1573 0 [F] h608 = true := rfl
private def h610 : HereWit := (DF 0)
private theorem h610_ok : checkHereWit certSigmaS1Tbl st_1573 0 [F,F] h610 = true := rfl
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [F,F,F] t611 = true := rfl
private def h613 : HereWit := (DF 0)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_1573 0 [T,F,F] h613 = true := rfl
private def t614 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [F,T,F,F] t614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2026 1 0 0 0 [1,2,0])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [T,T,F,F] t615 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [T,F,F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [F,F] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t616 : ShortTree := (PR 0 0)
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [T,F] t616 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t616
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [F] t607 = true := checkShortTree_node_of h608_ok t609_ok t616_ok
private def t617 : ShortTree := (PR 0 0)
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [T] t617 = true := rfl
private def t606 : ShortTree := SN none t607 t617
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1573 0 F [] t606 = true := checkShortTree_node_of rfl t607_ok t617_ok
private theorem st_1573_ok : ∃ st mv, certSigmaS1Tbl.get 1573 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1573) (mv := MF 0 F (LS (SW 2025 0 1 0 0 [0,1,2,3,4,5,6])) t606) rfl (checkSigmaMove_freeze_of rfl rfl t606_ok)

private def st_1574 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h620 : HereWit := (DF 0)
private theorem h620_ok : checkHereWit certSigmaS1Tbl st_1574 0 [F] h620 = true := rfl
private def h622 : HereWit := (DF 0)
private theorem h622_ok : checkHereWit certSigmaS1Tbl st_1574 0 [F,F] h622 = true := rfl
private def t623 : ShortTree := PF
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [F,F,F] t623 = true := rfl
private def h625 : HereWit := (DF 0)
private theorem h625_ok : checkHereWit certSigmaS1Tbl st_1574 0 [T,F,F] h625 = true := rfl
private def t626 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 3)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (HS (SW 2026 1 0 0 0 [1,0,2]))) PF))) PF) PF))) PF)
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [F,T,F,F] t626 = true := rfl
private def t627 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [T,T,F,F] t627 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [T,F,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t621 : ShortTree := SN (some h622) t623 t624
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [F,F] t621 = true := checkShortTree_node_of h622_ok t623_ok t624_ok
private def t628 : ShortTree := (PR 0 0)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [T,F] t628 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t628
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [F] t619 = true := checkShortTree_node_of h620_ok t621_ok t628_ok
private def t629 : ShortTree := (PR 0 0)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [T] t629 = true := rfl
private def t618 : ShortTree := SN none t619 t629
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1574 0 F [] t618 = true := checkShortTree_node_of rfl t619_ok t629_ok
private theorem st_1574_ok : ∃ st mv, certSigmaS1Tbl.get 1574 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1574) (mv := MF 0 F (LS (SW 2027 0 1 0 0 [0,1,2,3,4,5,6])) t618) rfl (checkSigmaMove_freeze_of rfl rfl t618_ok)

private def st_1575 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T])] 1)
private def h632 : HereWit := (DF 4)
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_1575 1 [F] h632 = true := rfl
private def h634 : HereWit := (DF 4)
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_1575 1 [F,F] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,F] t635 = true := rfl
private def h637 : HereWit := (DF 4)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_1575 1 [F,F,T] h637 = true := rfl
private def h639 : HereWit := (DF 4)
private theorem h639_ok : checkHereWit certSigmaS1Tbl st_1575 1 [F,F,T,F] h639 = true := rfl
private def t640 : ShortTree := (SN (some (HS (SW 1534 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1542 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF)) PF) PF)))
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,T,F,F] t640 = true := rfl
private def t641 : ShortTree := (PL 4 0)
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,T,F,T] t641 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,T,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t642 : ShortTree := (PL 4 0)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,T,T] t642 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t642
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t642_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t643 : ShortTree := (PL 4 0)
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F,T] t643 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t643
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [F] t631 = true := checkShortTree_node_of h632_ok t633_ok t643_ok
private def t644 : ShortTree := (PL 4 0)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [T] t644 = true := rfl
private def t630 : ShortTree := SN none t631 t644
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1575 1 T [] t630 = true := checkShortTree_node_of rfl t631_ok t644_ok
private theorem st_1575_ok : ∃ st mv, certSigmaS1Tbl.get 1575 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1575) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def st_1576 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F])] 1)
private def t645 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1577 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1576 1 T [] t645 = true := rfl
private theorem st_1576_ok : ∃ st mv, certSigmaS1Tbl.get 1576 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1576) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t645) rfl (checkSigmaMove_freeze_of rfl rfl t645_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1577 sl29 = true := rfl

private def st_1578 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T])] 1)
private def t646 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1565 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_1578 1 T [] t646 = true := rfl
private theorem st_1578_ok : ∃ st mv, certSigmaS1Tbl.get 1578 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1578) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t646) rfl (checkSigmaMove_freeze_of rfl rfl t646_ok)

private def st_1579 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t647 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1580 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1579 1 F [] t647 = true := rfl
private theorem st_1579_ok : ∃ st mv, certSigmaS1Tbl.get 1579 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1579) (mv := MF 1 F (LS (SW 2028 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t647) rfl (checkSigmaMove_freeze_of rfl rfl t647_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LS (SW 2029 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1580 sl30 = true := rfl

private def st_1581 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t649 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1535 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (HS (SW 1546 0 2 0 0 [4,0,2,1,3,5,6]))) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0))
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1581 1 F [F] t649 = true := rfl
private def t650 : ShortTree := (PR 4 0)
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1581 1 F [T] t650 = true := rfl
private def t648 : ShortTree := SN none t649 t650
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_1581 1 F [] t648 = true := checkShortTree_node_of rfl t649_ok t650_ok
private theorem st_1581_ok : ∃ st mv, certSigmaS1Tbl.get 1581 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1581) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t648) rfl (checkSigmaMove_freeze_of rfl rfl t648_ok)

private def st_1582 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F])] 1)
private def h653 : HereWit := (DF 4)
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_1582 1 [F] h653 = true := rfl
private def h655 : HereWit := (HS (SW 1526 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h655_ok : checkHereWit certSigmaS1Tbl st_1582 1 [F,F] h655 = true := rfl
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [F,F,F] t656 = true := rfl
private def h658 : HereWit := (DF 4)
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_1582 1 [T,F,F] h658 = true := rfl
private def t659 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [F,T,F,F] t659 = true := rfl
private def t660 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1552 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [T,T,F,F] t660 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [T,F,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t654 : ShortTree := SN (some h655) t656 t657
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [F,F] t654 = true := checkShortTree_node_of h655_ok t656_ok t657_ok
private def t661 : ShortTree := (PR 4 0)
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [T,F] t661 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t661
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [F] t652 = true := checkShortTree_node_of h653_ok t654_ok t661_ok
private def t662 : ShortTree := (PR 4 0)
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [T] t662 = true := rfl
private def t651 : ShortTree := SN none t652 t662
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_1582 1 F [] t651 = true := checkShortTree_node_of rfl t652_ok t662_ok
private theorem st_1582_ok : ∃ st mv, certSigmaS1Tbl.get 1582 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1582) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t651) rfl (checkSigmaMove_freeze_of rfl rfl t651_ok)

private def st_1583 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h665 : HereWit := (DF 4)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_1583 1 [F] h665 = true := rfl
private def h667 : HereWit := (DF 4)
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_1583 1 [F,F] h667 = true := rfl
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [F,F,F] t668 = true := rfl
private def h670 : HereWit := (DF 4)
private theorem h670_ok : checkHereWit certSigmaS1Tbl st_1583 1 [T,F,F] h670 = true := rfl
private def t671 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [F,T,F,F] t671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1573 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1584 0 2 0 0 [0,4,1,2,3,6,5])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [T,T,F,F] t672 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t672
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [T,F,F] t669 = true := checkShortTree_node_of h670_ok t671_ok t672_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [F,F] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t673 : ShortTree := (PR 4 0)
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [T,F] t673 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t673
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [F] t664 = true := checkShortTree_node_of h665_ok t666_ok t673_ok
private def t674 : ShortTree := (PR 4 0)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [T] t674 = true := rfl
private def t663 : ShortTree := SN none t664 t674
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_1583 1 F [] t663 = true := checkShortTree_node_of rfl t664_ok t674_ok
private theorem st_1583_ok : ∃ st mv, certSigmaS1Tbl.get 1583 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1583) (mv := MF 1 F (LS (SW 2030 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def st_1584 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h677 : HereWit := (DF 0)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_1584 0 [F] h677 = true := rfl
private def h679 : HereWit := (DF 0)
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_1584 0 [F,F] h679 = true := rfl
private def t680 : ShortTree := PF
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [F,F,F] t680 = true := rfl
private def h682 : HereWit := (DF 0)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_1584 0 [T,F,F] h682 = true := rfl
private def t683 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [F,T,F,F] t683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2026 1 0 0 0 [0,1,2]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [T,T,F,F] t684 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [T,F,F] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [F,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t685 : ShortTree := (PR 0 0)
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [T,F] t685 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t685
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [F] t676 = true := checkShortTree_node_of h677_ok t678_ok t685_ok
private def t686 : ShortTree := (PR 0 0)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [T] t686 = true := rfl
private def t675 : ShortTree := SN none t676 t686
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_1584 0 F [] t675 = true := checkShortTree_node_of rfl t676_ok t686_ok
private theorem st_1584_ok : ∃ st mv, certSigmaS1Tbl.get 1584 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1584) (mv := MF 0 F (LS (SW 2031 0 1 0 0 [0,1,2,3,4,5,6])) t675) rfl (checkSigmaMove_freeze_of rfl rfl t675_ok)

private def st_1585 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F])] 1)
private def lst_1585 : SState := ⟨st_1585.frags, setBit4 st_1585.lmask 1⟩
private def d687_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1585 A0 0 F 3 d687_tl = true := rfl
private def d688_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d688_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 5 d688_tl = true := rfl
private def d689 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d689_ok : checkDesubTree certSigmaS1Tbl lst_1585 ((A0.setP 0 2).setS 1 4) d689 = true := rfl
private def d688_l4 : List DesubTree := d689 :: d688_tl
private theorem d688_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 4 d688_l4 = true := checkDesubChildren_cons_of d689_ok d688_tl_ok
private def d690 : DesubTree := (DG 2 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl lst_1585 ((A0.setP 0 2).setS 1 3) d690 = true := rfl
private def d688_l3 : List DesubTree := d690 :: d688_l4
private theorem d688_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 3 d688_l3 = true := checkDesubChildren_cons_of d690_ok d688_l4_ok
private def d691 : DesubTree := (DG 2 0)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl lst_1585 ((A0.setP 0 2).setS 1 2) d691 = true := rfl
private def d688_l2 : List DesubTree := d691 :: d688_l3
private theorem d688_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 2 d688_l2 = true := checkDesubChildren_cons_of d691_ok d688_l3_ok
private def d692 : DesubTree := (DG 2 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl lst_1585 ((A0.setP 0 2).setS 1 1) d692 = true := rfl
private def d688_l1 : List DesubTree := d692 :: d688_l2
private theorem d688_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 1 d688_l1 = true := checkDesubChildren_cons_of d692_ok d688_l2_ok
private def d693 : DesubTree := (DG 2 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl lst_1585 ((A0.setP 0 2).setS 1 0) d693 = true := rfl
private def d688_l0 : List DesubTree := d693 :: d688_l1
private theorem d688_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1585 (A0.setP 0 2) 1 T 0 d688_l0 = true := checkDesubChildren_cons_of d693_ok d688_l1_ok
private def d688 : DesubTree := BS 1 d688_l0
private theorem d688_ok : checkDesubTree certSigmaS1Tbl lst_1585 (A0.setP 0 2) d688 = true := checkDesubTree_branchS_of rfl d688_l0_ok
private def d687_l2 : List DesubTree := d688 :: d687_tl
private theorem d687_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1585 A0 0 F 2 d687_l2 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d694 : DesubTree := (DR 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl lst_1585 (A0.setP 0 1) d694 = true := rfl
private def d687_l1 : List DesubTree := d694 :: d687_l2
private theorem d687_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1585 A0 0 F 1 d687_l1 = true := checkDesubChildren_cons_of d694_ok d687_l2_ok
private def d695 : DesubTree := (DR 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl lst_1585 (A0.setP 0 0) d695 = true := rfl
private def d687_l0 : List DesubTree := d695 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1585 A0 0 F 0 d687_l0 = true := checkDesubChildren_cons_of d695_ok d687_l1_ok
private def d687 : DesubTree := BP 0 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS1Tbl lst_1585 A0 d687 = true := checkDesubTree_branchP_of rfl d687_l0_ok
private def h698 : HereWit := (HS (SW 1522 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h698_ok : checkHereWit certSigmaS1Tbl st_1585 1 [F] h698 = true := rfl
private def h700 : HereWit := (HS (SW 1525 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h700_ok : checkHereWit certSigmaS1Tbl st_1585 1 [F,F] h700 = true := rfl
private def t701 : ShortTree := PF
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F,F,F] t701 = true := rfl
private def h703 : HereWit := (DF 4)
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_1585 1 [T,F,F] h703 = true := rfl
private def t704 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F,T,F,F] t704 = true := rfl
private def t705 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1553 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 6))) PF) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T,T,F,F] t705 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T,F,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t699 : ShortTree := SN (some h700) t701 t702
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F,F] t699 = true := checkShortTree_node_of h700_ok t701_ok t702_ok
private def h707 : HereWit := (DF 2)
private theorem h707_ok : checkHereWit certSigmaS1Tbl st_1585 1 [T,F] h707 = true := rfl
private def h709 : HereWit := (DF 2)
private theorem h709_ok : checkHereWit certSigmaS1Tbl st_1585 1 [F,T,F] h709 = true := rfl
private def t710 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)))
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F,F,T,F] t710 = true := rfl
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T,F,T,F] t711 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t711
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F,T,F] t708 = true := checkShortTree_node_of h709_ok t710_ok t711_ok
private def t712 : ShortTree := (PR 2 2)
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T,T,F] t712 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t712
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t712_ok
private def t697 : ShortTree := SN (some h698) t699 t706
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [F] t697 = true := checkShortTree_node_of h698_ok t699_ok t706_ok
private def t713 : ShortTree := (PR 4 0)
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [T] t713 = true := rfl
private def t696 : ShortTree := SN none t697 t713
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_1585 1 F [] t696 = true := checkShortTree_node_of rfl t697_ok t713_ok
private theorem st_1585_ok : ∃ st mv, certSigmaS1Tbl.get 1585 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1585) (mv := MF 1 F (LD d687) t696) rfl (checkSigmaMove_freeze_of rfl d687_ok t696_ok)

private def st_1586 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T])] 1)
private def h716 : HereWit := (DF 4)
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_1586 1 [F] h716 = true := rfl
private def h718 : HereWit := (DF 4)
private theorem h718_ok : checkHereWit certSigmaS1Tbl st_1586 1 [F,F] h718 = true := rfl
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [F,F,F] t719 = true := rfl
private def t720 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [F,F,T] t720 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [F,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t721 : ShortTree := (PL 4 0)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [F,T] t721 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t721
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [F] t715 = true := checkShortTree_node_of h716_ok t717_ok t721_ok
private def t722 : ShortTree := (PL 4 0)
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [T] t722 = true := rfl
private def t714 : ShortTree := SN none t715 t722
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_1586 1 T [] t714 = true := checkShortTree_node_of rfl t715_ok t722_ok
private theorem st_1586_ok : ∃ st mv, certSigmaS1Tbl.get 1586 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1586) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t714) rfl (checkSigmaMove_freeze_of rfl rfl t714_ok)

private def st_1587 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F])] 1)
private def t723 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (HS (SW 1588 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_1587 1 T [] t723 = true := rfl
private theorem st_1587_ok : ∃ st mv, certSigmaS1Tbl.get 1587 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1587) (mv := MF 1 T (LS (SW 2032 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def sl31 : List SigmaMove := [
  (MF 0 F (LS (SW 2033 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1588 sl31 = true := rfl

private def st_1589 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 1)
private def h726 : HereWit := (DF 4)
private theorem h726_ok : checkHereWit certSigmaS1Tbl st_1589 1 [F] h726 = true := rfl
private def h728 : HereWit := (DF 4)
private theorem h728_ok : checkHereWit certSigmaS1Tbl st_1589 1 [F,F] h728 = true := rfl
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [F,F,F] t729 = true := rfl
private def h731 : HereWit := (DF 4)
private theorem h731_ok : checkHereWit certSigmaS1Tbl st_1589 1 [T,F,F] h731 = true := rfl
private def t732 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [F,T,F,F] t732 = true := rfl
private def t733 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1572 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1580 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [T,T,F,F] t733 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [T,F,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [F,F] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t734 : ShortTree := (PR 4 0)
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [T,F] t734 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t734
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [F] t725 = true := checkShortTree_node_of h726_ok t727_ok t734_ok
private def t735 : ShortTree := (PR 4 0)
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [T] t735 = true := rfl
private def t724 : ShortTree := SN none t725 t735
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_1589 1 F [] t724 = true := checkShortTree_node_of rfl t725_ok t735_ok
private theorem st_1589_ok : ∃ st mv, certSigmaS1Tbl.get 1589 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1589) (mv := MF 1 F (LS (SW 2034 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t724) rfl (checkSigmaMove_freeze_of rfl rfl t724_ok)

private def st_1590 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T])] 1)
private def t736 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_1590 1 T [] t736 = true := rfl
private theorem st_1590_ok : ∃ st mv, certSigmaS1Tbl.get 1590 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1590) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t736) rfl (checkSigmaMove_freeze_of rfl rfl t736_ok)

private def st_1591 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F])] 1)
private def t738 : ShortTree := (PL 4 0)
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [F] t738 = true := rfl
private def h740 : HereWit := (DF 2)
private theorem h740_ok : checkHereWit certSigmaS1Tbl st_1591 1 [T] h740 = true := rfl
private def h742 : HereWit := (DF 2)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_1591 1 [T,F] h742 = true := rfl
private def h744 : HereWit := (DF 4)
private theorem h744_ok : checkHereWit certSigmaS1Tbl st_1591 1 [T,F,F] h744 = true := rfl
private def t745 : ShortTree := PF
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,F,F] t745 = true := rfl
private def h747 : HereWit := (DF 4)
private theorem h747_ok : checkHereWit certSigmaS1Tbl st_1591 1 [T,F,F,T] h747 = true := rfl
private def t748 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1592 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,F,T,F] t748 = true := rfl
private def t749 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,F,T,T] t749 = true := rfl
private def t746 : ShortTree := SN (some h747) t748 t749
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,F,T] t746 = true := checkShortTree_node_of h747_ok t748_ok t749_ok
private def t743 : ShortTree := SN (some h744) t745 t746
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,F] t743 = true := checkShortTree_node_of h744_ok t745_ok t746_ok
private def t750 : ShortTree := (PL 2 1)
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F,T] t750 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t750
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,F] t741 = true := checkShortTree_node_of h742_ok t743_ok t750_ok
private def t751 : ShortTree := (PL 2 1)
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T,T] t751 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t751
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [T] t739 = true := checkShortTree_node_of h740_ok t741_ok t751_ok
private def t737 : ShortTree := SN none t738 t739
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_1591 1 T [] t737 = true := checkShortTree_node_of rfl t738_ok t739_ok
private theorem st_1591_ok : ∃ st mv, certSigmaS1Tbl.get 1591 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1591) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t737) rfl (checkSigmaMove_freeze_of rfl rfl t737_ok)

private def sl32 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 1592 sl32 = true := rfl

private def st_1593 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T])] 1)
private def h754 : HereWit := (DF 4)
private theorem h754_ok : checkHereWit certSigmaS1Tbl st_1593 1 [F] h754 = true := rfl
private def h756 : HereWit := (DF 4)
private theorem h756_ok : checkHereWit certSigmaS1Tbl st_1593 1 [F,F] h756 = true := rfl
private def t757 : ShortTree := PF
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,F,F] t757 = true := rfl
private def h759 : HereWit := (DF 4)
private theorem h759_ok : checkHereWit certSigmaS1Tbl st_1593 1 [F,F,T] h759 = true := rfl
private def t760 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1554 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,F,T,F] t760 = true := rfl
private def t761 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,F,T,T] t761 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t761
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,F,T] t758 = true := checkShortTree_node_of h759_ok t760_ok t761_ok
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,F] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t762 : ShortTree := (PL 4 0)
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F,T] t762 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t762
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [F] t753 = true := checkShortTree_node_of h754_ok t755_ok t762_ok
private def t763 : ShortTree := (PL 4 0)
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [T] t763 = true := rfl
private def t752 : ShortTree := SN none t753 t763
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_1593 1 T [] t752 = true := checkShortTree_node_of rfl t753_ok t763_ok
private theorem st_1593_ok : ∃ st mv, certSigmaS1Tbl.get 1593 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1593) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t752) rfl (checkSigmaMove_freeze_of rfl rfl t752_ok)

private def st_1594 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h766 : HereWit := (DF 4)
private theorem h766_ok : checkHereWit certSigmaS1Tbl st_1594 1 [F] h766 = true := rfl
private def h768 : HereWit := (DF 4)
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_1594 1 [F,F] h768 = true := rfl
private def t769 : ShortTree := PF
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [F,F,F] t769 = true := rfl
private def h771 : HereWit := (DF 4)
private theorem h771_ok : checkHereWit certSigmaS1Tbl st_1594 1 [T,F,F] h771 = true := rfl
private def t772 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (HS (SW 1584 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) PF) PF))) PF)
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [F,T,F,F] t772 = true := rfl
private def t773 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1574 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [T,T,F,F] t773 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t773
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [T,F,F] t770 = true := checkShortTree_node_of h771_ok t772_ok t773_ok
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [F,F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t774 : ShortTree := (PR 4 0)
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [T,F] t774 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t774
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [F] t765 = true := checkShortTree_node_of h766_ok t767_ok t774_ok
private def t775 : ShortTree := (PR 4 0)
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [T] t775 = true := rfl
private def t764 : ShortTree := SN none t765 t775
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_1594 1 F [] t764 = true := checkShortTree_node_of rfl t765_ok t775_ok
private theorem st_1594_ok : ∃ st mv, certSigmaS1Tbl.get 1594 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1594) (mv := MF 1 F (LS (SW 2035 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t764) rfl (checkSigmaMove_freeze_of rfl rfl t764_ok)

private def st_1595 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F])] 1)
private def t776 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_1595 1 T [] t776 = true := rfl
private theorem st_1595_ok : ∃ st mv, certSigmaS1Tbl.get 1595 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1595) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t776) rfl (checkSigmaMove_freeze_of rfl rfl t776_ok)

private def st_1596 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T])] 1)
private def t777 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1568 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_1596 1 F [] t777 = true := rfl
private theorem st_1596_ok : ∃ st mv, certSigmaS1Tbl.get 1596 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1596) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t777) rfl (checkSigmaMove_freeze_of rfl rfl t777_ok)

private def st_1597 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F])] 1)
private def t778 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1592 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_1597 1 F [] t778 = true := rfl
private theorem st_1597_ok : ∃ st mv, certSigmaS1Tbl.get 1597 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1597) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t778) rfl (checkSigmaMove_freeze_of rfl rfl t778_ok)

private def st_1598 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t779 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1538 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_1598 1 F [] t779 = true := rfl
private theorem st_1598_ok : ∃ st mv, certSigmaS1Tbl.get 1598 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1598) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t779) rfl (checkSigmaMove_freeze_of rfl rfl t779_ok)

private def st_1599 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F])] 1)
private def h782 : HereWit := (DF 4)
private theorem h782_ok : checkHereWit certSigmaS1Tbl st_1599 1 [F] h782 = true := rfl
private def t783 : ShortTree := (PR 4 0)
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [F,F] t783 = true := rfl
private def h785 : HereWit := (DF 2)
private theorem h785_ok : checkHereWit certSigmaS1Tbl st_1599 1 [T,F] h785 = true := rfl
private def h787 : HereWit := (DF 2)
private theorem h787_ok : checkHereWit certSigmaS1Tbl st_1599 1 [F,T,F] h787 = true := rfl
private def h789 : HereWit := (HS (SW 1532 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h789_ok : checkHereWit certSigmaS1Tbl st_1599 1 [F,F,T,F] h789 = true := rfl
private def t790 : ShortTree := PF
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [F,F,F,T,F] t790 = true := rfl
private def t791 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1557 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [T,F,F,T,F] t791 = true := rfl
private def t788 : ShortTree := SN (some h789) t790 t791
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [F,F,T,F] t788 = true := checkShortTree_node_of h789_ok t790_ok t791_ok
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [T,F,T,F] t792 = true := rfl
private def t786 : ShortTree := SN (some h787) t788 t792
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [F,T,F] t786 = true := checkShortTree_node_of h787_ok t788_ok t792_ok
private def t793 : ShortTree := (PR 2 2)
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [T,T,F] t793 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t793
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [T,F] t784 = true := checkShortTree_node_of h785_ok t786_ok t793_ok
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [F] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t794 : ShortTree := (PR 4 0)
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [T] t794 = true := rfl
private def t780 : ShortTree := SN none t781 t794
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_1599 1 F [] t780 = true := checkShortTree_node_of rfl t781_ok t794_ok
private theorem st_1599_ok : ∃ st mv, certSigmaS1Tbl.get 1599 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1599) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t780) rfl (checkSigmaMove_freeze_of rfl rfl t780_ok)

private def st_1600 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h797 : HereWit := (HS (SW 1523 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_1600 1 [F] h797 = true := rfl
private def t798 : ShortTree := (PR 4 0)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [F,F] t798 = true := rfl
private def h800 : HereWit := (DF 2)
private theorem h800_ok : checkHereWit certSigmaS1Tbl st_1600 1 [T,F] h800 = true := rfl
private def h802 : HereWit := (DF 2)
private theorem h802_ok : checkHereWit certSigmaS1Tbl st_1600 1 [F,T,F] h802 = true := rfl
private def h804 : HereWit := (DF 4)
private theorem h804_ok : checkHereWit certSigmaS1Tbl st_1600 1 [F,F,T,F] h804 = true := rfl
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [F,F,F,T,F] t805 = true := rfl
private def t806 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1577 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [T,F,F,T,F] t806 = true := rfl
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [F,F,T,F] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t807 : ShortTree := PF
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [T,F,T,F] t807 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t807
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [F,T,F] t801 = true := checkShortTree_node_of h802_ok t803_ok t807_ok
private def t808 : ShortTree := (PR 2 2)
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [T,T,F] t808 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t808
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [T,F] t799 = true := checkShortTree_node_of h800_ok t801_ok t808_ok
private def t796 : ShortTree := SN (some h797) t798 t799
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [F] t796 = true := checkShortTree_node_of h797_ok t798_ok t799_ok
private def t809 : ShortTree := (PR 4 0)
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [T] t809 = true := rfl
private def t795 : ShortTree := SN none t796 t809
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_1600 1 F [] t795 = true := checkShortTree_node_of rfl t796_ok t809_ok
private theorem st_1600_ok : ∃ st mv, certSigmaS1Tbl.get 1600 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1600) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t795) rfl (checkSigmaMove_freeze_of rfl rfl t795_ok)

private def st_1601 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t810 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_1601 1 T [] t810 = true := rfl
private theorem st_1601_ok : ∃ st mv, certSigmaS1Tbl.get 1601 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1601) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t810) rfl (checkSigmaMove_freeze_of rfl rfl t810_ok)

private def st_1602 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t811 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1588 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_1602 1 F [] t811 = true := rfl
private theorem st_1602_ok : ∃ st mv, certSigmaS1Tbl.get 1602 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1602) (mv := MF 1 F (LS (SW 2036 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t811) rfl (checkSigmaMove_freeze_of rfl rfl t811_ok)

theorem sigmaS1P15_ok :
    ∀ i, 1483 ≤ i → i < 1603 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1546
  · 
    by_cases h1 : i < 1512
    · 
      by_cases h2 : i < 1497
      · 
        by_cases h3 : i < 1489
        · 
          by_cases h4 : i < 1486
          · 
            by_cases h5 : i < 1484
            · exact (by omega : 1483 = i) ▸ st_1483_ok
            · 
              by_cases h6 : i < 1485
              · exact (by omega : 1484 = i) ▸ st_1484_ok
              · exact (by omega : 1485 = i) ▸ st_1485_ok
          · 
            by_cases h7 : i < 1487
            · exact (by omega : 1486 = i) ▸ st_1486_ok
            · 
              by_cases h8 : i < 1488
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1488; omega)
              · exact (by omega : 1488 = i) ▸ st_1488_ok
        · 
          by_cases h9 : i < 1493
          · 
            by_cases h10 : i < 1490
            · exact (by omega : 1489 = i) ▸ st_1489_ok
            · 
              by_cases h11 : i < 1492
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1492; omega)
              · exact (by omega : 1492 = i) ▸ st_1492_ok
          · 
            by_cases h12 : i < 1495
            · 
              by_cases h13 : i < 1494
              · exact (by omega : 1493 = i) ▸ st_1493_ok
              · exact (by omega : 1494 = i) ▸ st_1494_ok
            · 
              by_cases h14 : i < 1496
              · exact (by omega : 1495 = i) ▸ st_1495_ok
              · exact (by omega : 1496 = i) ▸ st_1496_ok
      · 
        by_cases h15 : i < 1504
        · 
          by_cases h16 : i < 1500
          · 
            by_cases h17 : i < 1498
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1498; omega)
            · 
              by_cases h18 : i < 1499
              · exact (by omega : 1498 = i) ▸ st_1498_ok
              · exact (by omega : 1499 = i) ▸ st_1499_ok
          · 
            by_cases h19 : i < 1502
            · 
              by_cases h20 : i < 1501
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1501; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1502; omega)
            · 
              by_cases h21 : i < 1503
              · exact (by omega : 1502 = i) ▸ st_1502_ok
              · exact (by omega : 1503 = i) ▸ st_1503_ok
        · 
          by_cases h22 : i < 1507
          · 
            by_cases h23 : i < 1505
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1505; omega)
            · 
              by_cases h24 : i < 1506
              · exact (by omega : 1505 = i) ▸ st_1505_ok
              · exact (by omega : 1506 = i) ▸ st_1506_ok
          · 
            by_cases h25 : i < 1510
            · 
              by_cases h26 : i < 1508
              · exact (by omega : 1507 = i) ▸ st_1507_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1510; omega)
            · 
              by_cases h27 : i < 1511
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1511; omega)
              · exact (by omega : 1511 = i) ▸ st_1511_ok
    · 
      by_cases h28 : i < 1530
      · 
        by_cases h29 : i < 1520
        · 
          by_cases h30 : i < 1516
          · 
            by_cases h31 : i < 1513
            · exact (by omega : 1512 = i) ▸ st_1512_ok
            · 
              by_cases h32 : i < 1514
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1514; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1516; omega)
          · 
            by_cases h33 : i < 1517
            · exact (by omega : 1516 = i) ▸ st_1516_ok
            · 
              by_cases h34 : i < 1519
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1519; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1520; omega)
        · 
          by_cases h35 : i < 1524
          · 
            by_cases h36 : i < 1521
            · exact (by omega : 1520 = i) ▸ st_1520_ok
            · 
              by_cases h37 : i < 1522
              · exact (by omega : 1521 = i) ▸ st_1521_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1524; omega)
          · 
            by_cases h38 : i < 1527
            · 
              by_cases h39 : i < 1525
              · exact (by omega : 1524 = i) ▸ st_1524_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1527; omega)
            · 
              by_cases h40 : i < 1529
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1529; omega)
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1530; omega)
      · 
        by_cases h41 : i < 1538
        · 
          by_cases h42 : i < 1533
          · 
            by_cases h43 : i < 1531
            · exact (by omega : 1530 = i) ▸ st_1530_ok
            · 
              by_cases h44 : i < 1532
              · exact (by omega : 1531 = i) ▸ st_1531_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1533; omega)
          · 
            by_cases h45 : i < 1536
            · 
              by_cases h46 : i < 1534
              · exact (by omega : 1533 = i) ▸ st_1533_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1536; omega)
            · 
              by_cases h47 : i < 1537
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1537; omega)
              · exact (by omega : 1537 = i) ▸ st_1537_ok
        · 
          by_cases h48 : i < 1541
          · 
            by_cases h49 : i < 1539
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1539; omega)
            · 
              by_cases h50 : i < 1540
              · exact (by omega : 1539 = i) ▸ st_1539_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1541; omega)
          · 
            by_cases h51 : i < 1544
            · 
              by_cases h52 : i < 1542
              · exact (by omega : 1541 = i) ▸ st_1541_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1544; omega)
            · 
              by_cases h53 : i < 1545
              · exact (by omega : 1544 = i) ▸ st_1544_ok
              · exact (by omega : 1545 = i) ▸ st_1545_ok
  · 
    by_cases h54 : i < 1575
    · 
      by_cases h55 : i < 1560
      · 
        by_cases h56 : i < 1552
        · 
          by_cases h57 : i < 1549
          · 
            by_cases h58 : i < 1547
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1547; omega)
            · 
              by_cases h59 : i < 1548
              · exact (by omega : 1547 = i) ▸ st_1547_ok
              · exact (by omega : 1548 = i) ▸ st_1548_ok
          · 
            by_cases h60 : i < 1550
            · exact (by omega : 1549 = i) ▸ st_1549_ok
            · 
              by_cases h61 : i < 1551
              · exact (by omega : 1550 = i) ▸ st_1550_ok
              · exact (by omega : 1551 = i) ▸ st_1551_ok
        · 
          by_cases h62 : i < 1556
          · 
            by_cases h63 : i < 1554
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1554; omega)
            · 
              by_cases h64 : i < 1555
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1555; omega)
              · exact (by omega : 1555 = i) ▸ st_1555_ok
          · 
            by_cases h65 : i < 1558
            · 
              by_cases h66 : i < 1557
              · exact (by omega : 1556 = i) ▸ st_1556_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1558; omega)
            · 
              by_cases h67 : i < 1559
              · exact (by omega : 1558 = i) ▸ st_1558_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1560; omega)
      · 
        by_cases h68 : i < 1568
        · 
          by_cases h69 : i < 1563
          · 
            by_cases h70 : i < 1561
            · exact (by omega : 1560 = i) ▸ st_1560_ok
            · 
              by_cases h71 : i < 1562
              · exact (by omega : 1561 = i) ▸ st_1561_ok
              · exact (by omega : 1562 = i) ▸ st_1562_ok
          · 
            by_cases h72 : i < 1566
            · 
              by_cases h73 : i < 1564
              · exact (by omega : 1563 = i) ▸ st_1563_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1566; omega)
            · 
              by_cases h74 : i < 1567
              · exact (by omega : 1566 = i) ▸ st_1566_ok
              · exact (by omega : 1567 = i) ▸ st_1567_ok
        · 
          by_cases h75 : i < 1571
          · 
            by_cases h76 : i < 1569
            · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1569; omega)
            · 
              by_cases h77 : i < 1570
              · exact (by omega : 1569 = i) ▸ st_1569_ok
              · exact (by omega : 1570 = i) ▸ st_1570_ok
          · 
            by_cases h78 : i < 1573
            · 
              by_cases h79 : i < 1572
              · exact (by omega : 1571 = i) ▸ st_1571_ok
              · exact (by omega : 1572 = i) ▸ st_1572_ok
            · 
              by_cases h80 : i < 1574
              · exact (by omega : 1573 = i) ▸ st_1573_ok
              · exact (by omega : 1574 = i) ▸ st_1574_ok
    · 
      by_cases h81 : i < 1589
      · 
        by_cases h82 : i < 1582
        · 
          by_cases h83 : i < 1578
          · 
            by_cases h84 : i < 1576
            · exact (by omega : 1575 = i) ▸ st_1575_ok
            · 
              by_cases h85 : i < 1577
              · exact (by omega : 1576 = i) ▸ st_1576_ok
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1578; omega)
          · 
            by_cases h86 : i < 1580
            · 
              by_cases h87 : i < 1579
              · exact (by omega : 1578 = i) ▸ st_1578_ok
              · exact (by omega : 1579 = i) ▸ st_1579_ok
            · 
              by_cases h88 : i < 1581
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1581; omega)
              · exact (by omega : 1581 = i) ▸ st_1581_ok
        · 
          by_cases h89 : i < 1585
          · 
            by_cases h90 : i < 1583
            · exact (by omega : 1582 = i) ▸ st_1582_ok
            · 
              by_cases h91 : i < 1584
              · exact (by omega : 1583 = i) ▸ st_1583_ok
              · exact (by omega : 1584 = i) ▸ st_1584_ok
          · 
            by_cases h92 : i < 1587
            · 
              by_cases h93 : i < 1586
              · exact (by omega : 1585 = i) ▸ st_1585_ok
              · exact (by omega : 1586 = i) ▸ st_1586_ok
            · 
              by_cases h94 : i < 1588
              · exact (by omega : 1587 = i) ▸ st_1587_ok
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1589; omega)
      · 
        by_cases h95 : i < 1596
        · 
          by_cases h96 : i < 1592
          · 
            by_cases h97 : i < 1590
            · exact (by omega : 1589 = i) ▸ st_1589_ok
            · 
              by_cases h98 : i < 1591
              · exact (by omega : 1590 = i) ▸ st_1590_ok
              · exact (by omega : 1591 = i) ▸ st_1591_ok
          · 
            by_cases h99 : i < 1594
            · 
              by_cases h100 : i < 1593
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1593; omega)
              · exact (by omega : 1593 = i) ▸ st_1593_ok
            · 
              by_cases h101 : i < 1595
              · exact (by omega : 1594 = i) ▸ st_1594_ok
              · exact (by omega : 1595 = i) ▸ st_1595_ok
        · 
          by_cases h102 : i < 1599
          · 
            by_cases h103 : i < 1597
            · exact (by omega : 1596 = i) ▸ st_1596_ok
            · 
              by_cases h104 : i < 1598
              · exact (by omega : 1597 = i) ▸ st_1597_ok
              · exact (by omega : 1598 = i) ▸ st_1598_ok
          · 
            by_cases h105 : i < 1601
            · 
              by_cases h106 : i < 1600
              · exact (by omega : 1599 = i) ▸ st_1599_ok
              · exact (by omega : 1600 = i) ▸ st_1600_ok
            · 
              by_cases h107 : i < 1602
              · exact (by omega : 1601 = i) ▸ st_1601_ok
              · exact (by omega : 1602 = i) ▸ st_1602_ok

end SigmaS1P15

end XYXAvoid
