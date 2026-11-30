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
# Pure-Kernel `W_sigma` Verification Part 10 for `S1` (states 879..1047)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P10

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

private def st_879 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F])] 0)
private def h2 : HereWit := (DF 0)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_879 0 [F] h2 = true := rfl
private def h4 : HereWit := (HS (SW 1526 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_879 0 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_879 0 F [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 0)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_879 0 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_879 0 F [F,T,F,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1552 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_879 0 F [T,T,F,F] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_879 0 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_879 0 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PR 0 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_879 0 F [T,F] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_879 0 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PR 0 0)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_879 0 F [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_879 0 F [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_879_ok : ∃ st mv, certSigmaS1Tbl.get 879 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_879) (mv := MF 0 F (LS (SW 1582 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_880 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h14 : HereWit := (DF 0)
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_880 0 [F] h14 = true := rfl
private def h16 : HereWit := (DF 0)
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_880 0 [F,F] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_880 0 F [F,F,F] t17 = true := rfl
private def h19 : HereWit := (DF 0)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_880 0 [T,F,F] h19 = true := rfl
private def t20 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_880 0 F [F,T,F,F] t20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1573 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1584 1 2 0 0 [2,0,4,3,5,6,1])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_880 0 F [T,T,F,F] t21 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_880 0 F [T,F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_880 0 F [F,F] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t22 : ShortTree := (PR 0 0)
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_880 0 F [T,F] t22 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t22
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_880 0 F [F] t13 = true := checkShortTree_node_of h14_ok t15_ok t22_ok
private def t23 : ShortTree := (PR 0 0)
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_880 0 F [T] t23 = true := rfl
private def t12 : ShortTree := SN none t13 t23
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_880 0 F [] t12 = true := checkShortTree_node_of rfl t13_ok t23_ok
private theorem st_880_ok : ∃ st mv, certSigmaS1Tbl.get 880 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_880) (mv := MF 0 F (LS (SW 1583 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_881 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F])] 0)
private def h26 : HereWit := (HS (SW 1522 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_881 0 [F] h26 = true := rfl
private def h28 : HereWit := (HS (SW 1525 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h28_ok : checkHereWit certSigmaS1Tbl st_881 0 [F,F] h28 = true := rfl
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F,F,F] t29 = true := rfl
private def h31 : HereWit := (DF 0)
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_881 0 [T,F,F] h31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F,T,F,F] t32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1553 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T,T,F,F] t33 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T,F,F] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t27 : ShortTree := SN (some h28) t29 t30
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t30_ok
private def h35 : HereWit := (DF 0)
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_881 0 [T,F] h35 = true := rfl
private def h37 : HereWit := (DF 0)
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_881 0 [F,T,F] h37 = true := rfl
private def t38 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F,F,T,F] t38 = true := rfl
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T,F,T,F] t39 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F,T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t40 : ShortTree := (PR 0 0)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T,T,F] t40 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t40
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t40_ok
private def t25 : ShortTree := SN (some h26) t27 t34
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_881 0 F [F] t25 = true := checkShortTree_node_of h26_ok t27_ok t34_ok
private def t41 : ShortTree := (PR 0 0)
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_881 0 F [T] t41 = true := rfl
private def t24 : ShortTree := SN none t25 t41
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_881 0 F [] t24 = true := checkShortTree_node_of rfl t25_ok t41_ok
private theorem st_881_ok : ∃ st mv, certSigmaS1Tbl.get 881 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_881) (mv := MF 0 F (LS (SW 1585 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def st_882 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T])] 0)
private def h44 : HereWit := (DF 0)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_882 0 [F] h44 = true := rfl
private def h46 : HereWit := (DF 0)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_882 0 [F,F] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_882 0 T [F,F,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_882 0 T [F,F,T] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_882 0 T [F,F] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t49 : ShortTree := (PL 0 0)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_882 0 T [F,T] t49 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t49
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_882 0 T [F] t43 = true := checkShortTree_node_of h44_ok t45_ok t49_ok
private def t50 : ShortTree := (PL 0 0)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_882 0 T [T] t50 = true := rfl
private def t42 : ShortTree := SN none t43 t50
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_882 0 T [] t42 = true := checkShortTree_node_of rfl t43_ok t50_ok
private theorem st_882_ok : ∃ st mv, certSigmaS1Tbl.get 882 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_882) (mv := MF 0 T (LS (SW 1586 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t42) rfl (checkSigmaMove_freeze_of rfl rfl t42_ok)

private def st_883 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F])] 0)
private def t51 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (HS (SW 1588 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_883 0 T [] t51 = true := rfl
private theorem st_883_ok : ∃ st mv, certSigmaS1Tbl.get 883 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_883) (mv := MF 0 T (LS (SW 1587 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def st_884 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 0)
private def h54 : HereWit := (DF 0)
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_884 0 [F] h54 = true := rfl
private def h56 : HereWit := (DF 0)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_884 0 [F,F] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_884 0 F [F,F,F] t57 = true := rfl
private def h59 : HereWit := (DF 0)
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_884 0 [T,F,F] h59 = true := rfl
private def t60 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_884 0 F [F,T,F,F] t60 = true := rfl
private def t61 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1572 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1580 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_884 0 F [T,T,F,F] t61 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_884 0 F [T,F,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_884 0 F [F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t62 : ShortTree := (PR 0 0)
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_884 0 F [T,F] t62 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t62
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_884 0 F [F] t53 = true := checkShortTree_node_of h54_ok t55_ok t62_ok
private def t63 : ShortTree := (PR 0 0)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_884 0 F [T] t63 = true := rfl
private def t52 : ShortTree := SN none t53 t63
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_884 0 F [] t52 = true := checkShortTree_node_of rfl t53_ok t63_ok
private theorem st_884_ok : ∃ st mv, certSigmaS1Tbl.get 884 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_884) (mv := MF 0 F (LS (SW 1589 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t52) rfl (checkSigmaMove_freeze_of rfl rfl t52_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 1590 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 885 sl0 = true := rfl

private def st_886 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F])] 0)
private def t65 : ShortTree := (PL 0 0)
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_886 0 T [F] t65 = true := rfl
private def h67 : HereWit := (DF 0)
private theorem h67_ok : checkHereWit certSigmaS1Tbl st_886 0 [T] h67 = true := rfl
private def h69 : HereWit := (DF 0)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_886 0 [T,F] h69 = true := rfl
private def h71 : HereWit := (DF 0)
private theorem h71_ok : checkHereWit certSigmaS1Tbl st_886 0 [T,F,F] h71 = true := rfl
private def t72 : ShortTree := PF
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,F,F] t72 = true := rfl
private def h74 : HereWit := (DF 0)
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_886 0 [T,F,F,T] h74 = true := rfl
private def t75 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1592 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,F,T,F] t75 = true := rfl
private def t76 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,F,T,T] t76 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,F,T] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def t70 : ShortTree := SN (some h71) t72 t73
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,F] t70 = true := checkShortTree_node_of h71_ok t72_ok t73_ok
private def t77 : ShortTree := (PL 0 0)
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F,T] t77 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t77
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t77_ok
private def t78 : ShortTree := (PL 0 0)
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T,T] t78 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t78
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_886 0 T [T] t66 = true := checkShortTree_node_of h67_ok t68_ok t78_ok
private def t64 : ShortTree := SN none t65 t66
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_886 0 T [] t64 = true := checkShortTree_node_of rfl t65_ok t66_ok
private theorem st_886_ok : ∃ st mv, certSigmaS1Tbl.get 886 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_886) (mv := MF 0 T (LS (SW 1591 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t64) rfl (checkSigmaMove_freeze_of rfl rfl t64_ok)

private def st_887 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T])] 0)
private def h81 : HereWit := (DF 0)
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_887 0 [F] h81 = true := rfl
private def h83 : HereWit := (DF 0)
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_887 0 [F,F] h83 = true := rfl
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,F,F] t84 = true := rfl
private def h86 : HereWit := (DF 0)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_887 0 [F,F,T] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1554 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,F,T,F] t87 = true := rfl
private def t88 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,F,T,T] t88 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t89 : ShortTree := (PL 0 0)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F,T] t89 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t89
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_887 0 T [F] t80 = true := checkShortTree_node_of h81_ok t82_ok t89_ok
private def t90 : ShortTree := (PL 0 0)
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_887 0 T [T] t90 = true := rfl
private def t79 : ShortTree := SN none t80 t90
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_887 0 T [] t79 = true := checkShortTree_node_of rfl t80_ok t90_ok
private theorem st_887_ok : ∃ st mv, certSigmaS1Tbl.get 887 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_887) (mv := MF 0 T (LS (SW 1593 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t79) rfl (checkSigmaMove_freeze_of rfl rfl t79_ok)

private def st_888 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h93 : HereWit := (DF 0)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_888 0 [F] h93 = true := rfl
private def h95 : HereWit := (DF 0)
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_888 0 [F,F] h95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_888 0 F [F,F,F] t96 = true := rfl
private def h98 : HereWit := (DF 0)
private theorem h98_ok : checkHereWit certSigmaS1Tbl st_888 0 [T,F,F] h98 = true := rfl
private def t99 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (HS (SW 1584 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF))) PF)
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_888 0 F [F,T,F,F] t99 = true := rfl
private def t100 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1574 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_888 0 F [T,T,F,F] t100 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_888 0 F [T,F,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_888 0 F [F,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t101 : ShortTree := (PR 0 0)
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_888 0 F [T,F] t101 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t101
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_888 0 F [F] t92 = true := checkShortTree_node_of h93_ok t94_ok t101_ok
private def t102 : ShortTree := (PR 0 0)
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_888 0 F [T] t102 = true := rfl
private def t91 : ShortTree := SN none t92 t102
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_888 0 F [] t91 = true := checkShortTree_node_of rfl t92_ok t102_ok
private theorem st_888_ok : ∃ st mv, certSigmaS1Tbl.get 888 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_888) (mv := MF 0 F (LS (SW 1594 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t91) rfl (checkSigmaMove_freeze_of rfl rfl t91_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 1595 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 889 sl1 = true := rfl

private def st_890 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T])] 0)
private def t103 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1568 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_890 0 F [] t103 = true := rfl
private theorem st_890_ok : ∃ st mv, certSigmaS1Tbl.get 890 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_890) (mv := MF 0 F (LS (SW 1596 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t103) rfl (checkSigmaMove_freeze_of rfl rfl t103_ok)

private def st_891 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F])] 0)
private def t104 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1592 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_891 0 F [] t104 = true := rfl
private theorem st_891_ok : ∃ st mv, certSigmaS1Tbl.get 891 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_891) (mv := MF 0 F (LS (SW 1597 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def st_892 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t105 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1538 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_892 0 F [] t105 = true := rfl
private theorem st_892_ok : ∃ st mv, certSigmaS1Tbl.get 892 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_892) (mv := MF 0 F (LS (SW 1598 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t105) rfl (checkSigmaMove_freeze_of rfl rfl t105_ok)

private def st_893 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F])] 0)
private def h108 : HereWit := (DF 0)
private theorem h108_ok : checkHereWit certSigmaS1Tbl st_893 0 [F] h108 = true := rfl
private def t109 : ShortTree := (PR 0 0)
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_893 0 F [F,F] t109 = true := rfl
private def h111 : HereWit := (DF 0)
private theorem h111_ok : checkHereWit certSigmaS1Tbl st_893 0 [T,F] h111 = true := rfl
private def h113 : HereWit := (DF 0)
private theorem h113_ok : checkHereWit certSigmaS1Tbl st_893 0 [F,T,F] h113 = true := rfl
private def h115 : HereWit := (HS (SW 1532 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h115_ok : checkHereWit certSigmaS1Tbl st_893 0 [F,F,T,F] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_893 0 F [F,F,F,T,F] t116 = true := rfl
private def t117 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1557 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_893 0 F [T,F,F,T,F] t117 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_893 0 F [F,F,T,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_893 0 F [T,F,T,F] t118 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t118
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_893 0 F [F,T,F] t112 = true := checkShortTree_node_of h113_ok t114_ok t118_ok
private def t119 : ShortTree := (PR 0 0)
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_893 0 F [T,T,F] t119 = true := rfl
private def t110 : ShortTree := SN (some h111) t112 t119
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_893 0 F [T,F] t110 = true := checkShortTree_node_of h111_ok t112_ok t119_ok
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_893 0 F [F] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t120 : ShortTree := (PR 0 0)
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_893 0 F [T] t120 = true := rfl
private def t106 : ShortTree := SN none t107 t120
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_893 0 F [] t106 = true := checkShortTree_node_of rfl t107_ok t120_ok
private theorem st_893_ok : ∃ st mv, certSigmaS1Tbl.get 893 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_893) (mv := MF 0 F (LS (SW 1599 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t106) rfl (checkSigmaMove_freeze_of rfl rfl t106_ok)

private def st_894 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h123 : HereWit := (HS (SW 1523 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h123_ok : checkHereWit certSigmaS1Tbl st_894 0 [F] h123 = true := rfl
private def t124 : ShortTree := (PR 0 0)
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_894 0 F [F,F] t124 = true := rfl
private def h126 : HereWit := (DF 0)
private theorem h126_ok : checkHereWit certSigmaS1Tbl st_894 0 [T,F] h126 = true := rfl
private def h128 : HereWit := (DF 0)
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_894 0 [F,T,F] h128 = true := rfl
private def h130 : HereWit := (DF 0)
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_894 0 [F,F,T,F] h130 = true := rfl
private def t131 : ShortTree := PF
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_894 0 F [F,F,F,T,F] t131 = true := rfl
private def t132 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1577 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_894 0 F [T,F,F,T,F] t132 = true := rfl
private def t129 : ShortTree := SN (some h130) t131 t132
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_894 0 F [F,F,T,F] t129 = true := checkShortTree_node_of h130_ok t131_ok t132_ok
private def t133 : ShortTree := PF
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_894 0 F [T,F,T,F] t133 = true := rfl
private def t127 : ShortTree := SN (some h128) t129 t133
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_894 0 F [F,T,F] t127 = true := checkShortTree_node_of h128_ok t129_ok t133_ok
private def t134 : ShortTree := (PR 0 0)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_894 0 F [T,T,F] t134 = true := rfl
private def t125 : ShortTree := SN (some h126) t127 t134
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_894 0 F [T,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t134_ok
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_894 0 F [F] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t135 : ShortTree := (PR 0 0)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_894 0 F [T] t135 = true := rfl
private def t121 : ShortTree := SN none t122 t135
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_894 0 F [] t121 = true := checkShortTree_node_of rfl t122_ok t135_ok
private theorem st_894_ok : ∃ st mv, certSigmaS1Tbl.get 894 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_894) (mv := MF 0 F (LS (SW 1600 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t121) rfl (checkSigmaMove_freeze_of rfl rfl t121_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1601 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 895 sl2 = true := rfl

private def st_896 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t136 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1588 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_896 0 F [] t136 = true := rfl
private theorem st_896_ok : ∃ st mv, certSigmaS1Tbl.get 896 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_896) (mv := MF 0 F (LS (SW 1602 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t136) rfl (checkSigmaMove_freeze_of rfl rfl t136_ok)

private def st_897 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 1)
private def h139 : HereWit := (DF 0)
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_897 1 [F] h139 = true := rfl
private def t140 : ShortTree := (PR 0 2)
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F] t140 = true := rfl
private def h142 : HereWit := (HS (SW 898 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h142_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F] h142 = true := rfl
private def h144 : HereWit := (HS (SW 899 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,F] h144 = true := rfl
private def h146 : HereWit := (DF 0)
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,F,T,F] h146 = true := rfl
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,F,T,F] t147 = true := rfl
private def h149 : HereWit := (DF 0)
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,F,T,F] h149 = true := rfl
private def t150 : ShortTree := (PR 0 2)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,F,T,F] t150 = true := rfl
private def t151 : ShortTree := (SN (some (HS (SW 900 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 901 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 902 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 903 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 904 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (HS (SW 905 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF))) (PR 0 2)) PF)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,F,T,F] t151 = true := rfl
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,F,T,F] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,F] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,F] t152 = true := rfl
private def t143 : ShortTree := SN (some h144) t145 t152
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F] t143 = true := checkShortTree_node_of h144_ok t145_ok t152_ok
private def h154 : HereWit := (HS (SW 906 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h154_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,T,F] h154 = true := rfl
private def h156 : HereWit := (HS (SW 907 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,T,F] h156 = true := rfl
private def h158 : HereWit := (DF 0)
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,F,T,T,F] h158 = true := rfl
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,F,T,T,F] t159 = true := rfl
private def h161 : HereWit := (HS (SW 908 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h161_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,F,T,T,F] h161 = true := rfl
private def t162 : ShortTree := (SN (some (HS (SW 909 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 910 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 911 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) PF))) PF)
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,F,T,T,F] t162 = true := rfl
private def t163 : ShortTree := (SN (some (HS (SW 912 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 913 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 914 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (HS (SW 915 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)) PF)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,F,T,T,F] t163 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,F,T,T,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def h165 : HereWit := (HS (SW 916 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,T,T,F] h165 = true := rfl
private def h167 : HereWit := (HS (SW 917 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,F,T,T,F] h167 = true := rfl
private def t168 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 918 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 919 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 920 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) (SN (some (HS (SW 921 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 922 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 923 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF)))
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,F,T,T,F] t168 = true := rfl
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,F,T,T,F] t169 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,T,T,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,T,T,F] t170 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t170
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t170_ok
private def t155 : ShortTree := SN (some h156) t157 t164
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,T,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t164_ok
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,T,F] t171 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t171
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t171_ok
private def t141 : ShortTree := SN (some h142) t143 t153
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t153_ok
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def h173 : HereWit := (HS (SW 924 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_897 1 [T] h173 = true := rfl
private def h175 : HereWit := (HS (SW 925 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T] h175 = true := rfl
private def h177 : HereWit := (DF 0)
private theorem h177_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,F,T] h177 = true := rfl
private def t178 : ShortTree := PF
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,F,T] t178 = true := rfl
private def h180 : HereWit := (HS (SW 926 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,F,T] h180 = true := rfl
private def t181 : ShortTree := (SN (some (HS (SW 927 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 928 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 929 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 930 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 931 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 932 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF))) PF)
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,F,T] t181 = true := rfl
private def h183 : HereWit := (HS (SW 933 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,T,F,F,T] h183 = true := rfl
private def h185 : HereWit := (HS (SW 934 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h185_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,T,F,F,T] h185 = true := rfl
private def t186 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 935 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 936 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 937 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) (SN (some (HS (SW 938 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 939 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 940 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF)))
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,T,F,F,T] t186 = true := rfl
private def t187 : ShortTree := (SN (some (HS (SW 941 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 942 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 943 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 944 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,T,F,F,T] t187 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t187
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,T,F,F,T] t184 = true := checkShortTree_node_of h185_ok t186_ok t187_ok
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,T,F,F,T] t188 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t188
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,F,T] t182 = true := checkShortTree_node_of h183_ok t184_ok t188_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,F,T] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t189 : ShortTree := (PR 0 2)
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T] t189 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t189
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T] t174 = true := checkShortTree_node_of h175_ok t176_ok t189_ok
private def h191 : HereWit := (HS (SW 945 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,T] h191 = true := rfl
private def h193 : HereWit := (HS (SW 946 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,T] h193 = true := rfl
private def h195 : HereWit := (DF 0)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,F,T,T] h195 = true := rfl
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,F,T,T] t196 = true := rfl
private def h198 : HereWit := (HS (SW 947 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,F,T,T] h198 = true := rfl
private def t199 : ShortTree := (SN (some (HS (SW 948 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 949 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 950 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,F,T,T] t199 = true := rfl
private def t200 : ShortTree := (SN (some (HS (SW 951 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 952 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 953 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 954 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 955 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 956 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF)) PF)
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,F,T,T] t200 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,F,T,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,T] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def h202 : HereWit := (HS (SW 957 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,T,T] h202 = true := rfl
private def h204 : HereWit := (HS (SW 958 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h204_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,T,F,T,T] h204 = true := rfl
private def h206 : HereWit := (DF 0)
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_897 1 [F,F,T,F,T,T] h206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,F,T,F,T,T] t207 = true := rfl
private def h209 : HereWit := (HS (SW 959 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_897 1 [T,F,F,T,F,T,T] h209 = true := rfl
private def t210 : ShortTree := (SN (some (HS (SW 960 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 961 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 962 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF))) PF)
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,F,T,F,T,T] t210 = true := rfl
private def t211 : ShortTree := (SN (some (HS (SW 963 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 964 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 965 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) PF)) PF)
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,F,T,F,T,T] t211 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t211
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,F,T,F,T,T] t208 = true := checkShortTree_node_of h209_ok t210_ok t211_ok
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,F,T,F,T,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,F,T,T] t212 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t212
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,F,T,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t212_ok
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,F,T,T] t213 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t213
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,F,T,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t213_ok
private def t192 : ShortTree := SN (some h193) t194 t201
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_897 1 F [F,T,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t201_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T,T] t214 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t214
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T,T] t190 = true := checkShortTree_node_of h191_ok t192_ok t214_ok
private def t172 : ShortTree := SN (some h173) t174 t190
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_897 1 F [T] t172 = true := checkShortTree_node_of h173_ok t174_ok t190_ok
private def t137 : ShortTree := SN none t138 t172
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_897 1 F [] t137 = true := checkShortTree_node_of rfl t138_ok t172_ok
private theorem st_897_ok : ∃ st mv, certSigmaS1Tbl.get 897 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_897) (mv := MF 1 F (LS (SW 1603 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def st_898 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F] [F,T,F,F])] 0)
private def h217 : HereWit := (DF 0)
private theorem h217_ok : checkHereWit certSigmaS1Tbl st_898 0 [F] h217 = true := rfl
private def t218 : ShortTree := (PR 0 0)
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_898 0 F [F,F] t218 = true := rfl
private def h220 : HereWit := (DF 0)
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_898 0 [T,F] h220 = true := rfl
private def t221 : ShortTree := (PR 0 0)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_898 0 F [F,T,F] t221 = true := rfl
private def h223 : HereWit := (HS (SW 1605 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_898 0 [T,T,F] h223 = true := rfl
private def t224 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1606 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF))) (PR 0 0))
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_898 0 F [F,T,T,F] t224 = true := rfl
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_898 0 F [T,T,T,F] t225 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_898 0 F [T,T,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_898 0 F [T,F] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_898 0 F [F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t226 : ShortTree := (PR 0 0)
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_898 0 F [T] t226 = true := rfl
private def t215 : ShortTree := SN none t216 t226
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_898 0 F [] t215 = true := checkShortTree_node_of rfl t216_ok t226_ok
private theorem st_898_ok : ∃ st mv, certSigmaS1Tbl.get 898 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_898) (mv := MF 0 F (LS (SW 1604 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t215) rfl (checkSigmaMove_freeze_of rfl rfl t215_ok)

private def st_899 : SState := (SS [(SF [0] [] [F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F] [F,F,T,F,F])] 0)
private def t228 : ShortTree := (PR 0 0)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F] t228 = true := rfl
private def h230 : HereWit := (DF 0)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_899 0 [T] h230 = true := rfl
private def t231 : ShortTree := (PR 0 0)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F,T] t231 = true := rfl
private def h233 : HereWit := (HS (SW 1608 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_899 0 [T,T] h233 = true := rfl
private def h235 : HereWit := (DF 0)
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_899 0 [F,T,T] h235 = true := rfl
private def h237 : HereWit := (DF 0)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_899 0 [F,F,T,T] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F,F,F,T,T] t238 = true := rfl
private def h240 : HereWit := (DF 0)
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_899 0 [T,F,F,T,T] h240 = true := rfl
private def t241 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F,T,F,F,T,T] t241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1609 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T,T,F,F,T,T] t242 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T,F,F,T,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F,F,T,T] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t243 : ShortTree := (PR 0 0)
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T,F,T,T] t243 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t243
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_899 0 F [F,T,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t243_ok
private def t244 : ShortTree := PF
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T,T,T] t244 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t244
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t244_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_899 0 F [T] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t227 : ShortTree := SN none t228 t229
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_899 0 F [] t227 = true := checkShortTree_node_of rfl t228_ok t229_ok
private theorem st_899_ok : ∃ st mv, certSigmaS1Tbl.get 899 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_899) (mv := MF 0 F (LS (SW 1607 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t227) rfl (checkSigmaMove_freeze_of rfl rfl t227_ok)

private def st_900 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 0)
private def h247 : HereWit := (DF 0)
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_900 0 [F] h247 = true := rfl
private def t248 : ShortTree := (PR 0 0)
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_900 0 F [F,F] t248 = true := rfl
private def h250 : HereWit := (DF 0)
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_900 0 [T,F] h250 = true := rfl
private def t251 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_900 0 F [F,T,F] t251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1611 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1612 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_900 0 F [T,T,F] t252 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_900 0 F [T,F] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_900 0 F [F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t253 : ShortTree := (PR 0 0)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_900 0 F [T] t253 = true := rfl
private def t245 : ShortTree := SN none t246 t253
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_900 0 F [] t245 = true := checkShortTree_node_of rfl t246_ok t253_ok
private theorem st_900_ok : ∃ st mv, certSigmaS1Tbl.get 900 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_900) (mv := MF 0 F (LS (SW 1610 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

private def st_901 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F])] 0)
private def t255 : ShortTree := (PL 0 0)
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_901 0 T [F] t255 = true := rfl
private def h257 : HereWit := (DF 0)
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_901 0 [T] h257 = true := rfl
private def h259 : HereWit := (DF 0)
private theorem h259_ok : checkHereWit certSigmaS1Tbl st_901 0 [T,F] h259 = true := rfl
private def t260 : ShortTree := (PL 0 0)
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,F,F] t260 = true := rfl
private def h262 : HereWit := (DF 0)
private theorem h262_ok : checkHereWit certSigmaS1Tbl st_901 0 [T,F,T] h262 = true := rfl
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,F,T,F] t263 = true := rfl
private def t264 : ShortTree := (SN (some (HS (SW 1614 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1615 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,F,T,T] t264 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t265 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T,T] t265 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t265
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_901 0 T [T] t256 = true := checkShortTree_node_of h257_ok t258_ok t265_ok
private def t254 : ShortTree := SN none t255 t256
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_901 0 T [] t254 = true := checkShortTree_node_of rfl t255_ok t256_ok
private theorem st_901_ok : ∃ st mv, certSigmaS1Tbl.get 901 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_901) (mv := MF 0 T (LS (SW 1613 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t254) rfl (checkSigmaMove_freeze_of rfl rfl t254_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 1616 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 1))) PF) PF))) (PL 1 1))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 902 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 1617 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 903 sl4 = true := rfl

private def st_904 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def t267 : ShortTree := (PR 0 0)
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_904 0 F [F] t267 = true := rfl
private def h269 : HereWit := (HS (SW 1619 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h269_ok : checkHereWit certSigmaS1Tbl st_904 0 [T] h269 = true := rfl
private def h271 : HereWit := (DF 0)
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_904 0 [F,T] h271 = true := rfl
private def h273 : HereWit := (DF 0)
private theorem h273_ok : checkHereWit certSigmaS1Tbl st_904 0 [F,F,T] h273 = true := rfl
private def t274 : ShortTree := PF
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_904 0 F [F,F,F,T] t274 = true := rfl
private def h276 : HereWit := (DF 0)
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_904 0 [T,F,F,T] h276 = true := rfl
private def t277 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_904 0 F [F,T,F,F,T] t277 = true := rfl
private def t278 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1620 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_904 0 F [T,T,F,F,T] t278 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_904 0 F [T,F,F,T] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t272 : ShortTree := SN (some h273) t274 t275
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_904 0 F [F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t275_ok
private def t279 : ShortTree := (PR 0 0)
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_904 0 F [T,F,T] t279 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t279
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_904 0 F [F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t279_ok
private def t280 : ShortTree := (PR 0 0)
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_904 0 F [T,T] t280 = true := rfl
private def t268 : ShortTree := SN (some h269) t270 t280
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_904 0 F [T] t268 = true := checkShortTree_node_of h269_ok t270_ok t280_ok
private def t266 : ShortTree := SN none t267 t268
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_904 0 F [] t266 = true := checkShortTree_node_of rfl t267_ok t268_ok
private theorem st_904_ok : ∃ st mv, certSigmaS1Tbl.get 904 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_904) (mv := MF 0 F (LS (SW 1618 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t266) rfl (checkSigmaMove_freeze_of rfl rfl t266_ok)

private def st_905 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h283 : HereWit := (DF 0)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_905 0 [F] h283 = true := rfl
private def t284 : ShortTree := (PR 0 0)
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_905 0 F [F,F] t284 = true := rfl
private def h286 : HereWit := (DF 0)
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_905 0 [T,F] h286 = true := rfl
private def t287 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_905 0 F [F,T,F] t287 = true := rfl
private def t288 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1622 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1623 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_905 0 F [T,T,F] t288 = true := rfl
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_905 0 F [T,F] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_905 0 F [F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t289 : ShortTree := (PR 0 0)
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_905 0 F [T] t289 = true := rfl
private def t281 : ShortTree := SN none t282 t289
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_905 0 F [] t281 = true := checkShortTree_node_of rfl t282_ok t289_ok
private theorem st_905_ok : ∃ st mv, certSigmaS1Tbl.get 905 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_905) (mv := MF 0 F (LS (SW 1621 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t281) rfl (checkSigmaMove_freeze_of rfl rfl t281_ok)

private def st_906 : SState := (SS [(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F] [F,T,T,F,F])] 0)
private def t291 : ShortTree := (PL 0 0)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_906 0 T [F] t291 = true := rfl
private def h293 : HereWit := (HS (SW 1625 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_906 0 [T] h293 = true := rfl
private def h295 : HereWit := (HS (SW 1605 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_906 0 [T,F] h295 = true := rfl
private def h297 : HereWit := (DF 0)
private theorem h297_ok : checkHereWit certSigmaS1Tbl st_906 0 [T,F,F] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,F,F] t298 = true := rfl
private def h300 : HereWit := (DF 1)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_906 0 [T,F,F,T] h300 = true := rfl
private def t301 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1626 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,F,T,F] t301 = true := rfl
private def t302 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,F,T,T] t302 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,F] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t303 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF) PF))) PF) PF))
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F,T] t303 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t303
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t303_ok
private def t304 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T,T] t304 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t304
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_906 0 T [T] t292 = true := checkShortTree_node_of h293_ok t294_ok t304_ok
private def t290 : ShortTree := SN none t291 t292
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_906 0 T [] t290 = true := checkShortTree_node_of rfl t291_ok t292_ok
private theorem st_906_ok : ∃ st mv, certSigmaS1Tbl.get 906 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_906) (mv := MF 0 T (LS (SW 1624 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t290) rfl (checkSigmaMove_freeze_of rfl rfl t290_ok)

private def st_907 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F])] 0)
private def t306 : ShortTree := (PL 0 0)
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_907 0 T [F] t306 = true := rfl
private def h308 : HereWit := (HS (SW 1628 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_907 0 [T] h308 = true := rfl
private def h310 : HereWit := (DF 0)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_907 0 [T,F] h310 = true := rfl
private def h312 : HereWit := (DF 0)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_907 0 [T,F,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,F,F] t313 = true := rfl
private def h315 : HereWit := (DF 0)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_907 0 [T,F,F,T] h315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1629 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,F,T,F] t316 = true := rfl
private def t317 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,F,T,T] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t318 : ShortTree := (PL 1 1)
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F,T] t318 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t318
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t318_ok
private def t319 : ShortTree := (PL 1 1)
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T,T] t319 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t319
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_907 0 T [T] t307 = true := checkShortTree_node_of h308_ok t309_ok t319_ok
private def t305 : ShortTree := SN none t306 t307
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_907 0 T [] t305 = true := checkShortTree_node_of rfl t306_ok t307_ok
private theorem st_907_ok : ∃ st mv, certSigmaS1Tbl.get 907 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_907) (mv := MF 0 T (LS (SW 1627 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t305) rfl (checkSigmaMove_freeze_of rfl rfl t305_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 1630 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 908 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1631 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 909 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 1632 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 910 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 1633 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 911 sl8 = true := rfl

private def st_912 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F])] 0)
private def t321 : ShortTree := (PR 0 0)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_912 0 F [F] t321 = true := rfl
private def h323 : HereWit := (DF 0)
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_912 0 [T] h323 = true := rfl
private def h325 : HereWit := (DF 0)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_912 0 [F,T] h325 = true := rfl
private def h327 : HereWit := (DF 0)
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_912 0 [F,F,T] h327 = true := rfl
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_912 0 F [F,F,F,T] t328 = true := rfl
private def h330 : HereWit := (HS (SW 1635 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h330_ok : checkHereWit certSigmaS1Tbl st_912 0 [T,F,F,T] h330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_912 0 F [F,T,F,F,T] t331 = true := rfl
private def t332 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1636 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_912 0 F [T,T,F,F,T] t332 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_912 0 F [T,F,F,T] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t326 : ShortTree := SN (some h327) t328 t329
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_912 0 F [F,F,T] t326 = true := checkShortTree_node_of h327_ok t328_ok t329_ok
private def t333 : ShortTree := (PR 0 0)
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_912 0 F [T,F,T] t333 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t333
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_912 0 F [F,T] t324 = true := checkShortTree_node_of h325_ok t326_ok t333_ok
private def t334 : ShortTree := (PR 0 0)
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_912 0 F [T,T] t334 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t334
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_912 0 F [T] t322 = true := checkShortTree_node_of h323_ok t324_ok t334_ok
private def t320 : ShortTree := SN none t321 t322
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_912 0 F [] t320 = true := checkShortTree_node_of rfl t321_ok t322_ok
private theorem st_912_ok : ∃ st mv, certSigmaS1Tbl.get 912 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_912) (mv := MF 0 F (LS (SW 1634 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t320) rfl (checkSigmaMove_freeze_of rfl rfl t320_ok)

private def st_913 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 0)
private def t336 : ShortTree := (PL 0 0)
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_913 0 T [F] t336 = true := rfl
private def h338 : HereWit := (DF 0)
private theorem h338_ok : checkHereWit certSigmaS1Tbl st_913 0 [T] h338 = true := rfl
private def h340 : HereWit := (HS (SW 1606 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_913 0 [T,F] h340 = true := rfl
private def h342 : HereWit := (DF 0)
private theorem h342_ok : checkHereWit certSigmaS1Tbl st_913 0 [T,F,F] h342 = true := rfl
private def t343 : ShortTree := PF
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,F,F] t343 = true := rfl
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_913 0 [T,F,F,T] h345 = true := rfl
private def t346 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1638 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,F,T,F] t346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,F,T,T] t347 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,F,T] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,F] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t348 : ShortTree := (PL 0 0)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F,T] t348 = true := rfl
private def t339 : ShortTree := SN (some h340) t341 t348
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t348_ok
private def t349 : ShortTree := (PL 0 0)
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T,T] t349 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t349
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_913 0 T [T] t337 = true := checkShortTree_node_of h338_ok t339_ok t349_ok
private def t335 : ShortTree := SN none t336 t337
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_913 0 T [] t335 = true := checkShortTree_node_of rfl t336_ok t337_ok
private theorem st_913_ok : ∃ st mv, certSigmaS1Tbl.get 913 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_913) (mv := MF 0 T (LS (SW 1637 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def st_914 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 0)
private def t351 : ShortTree := (PL 0 0)
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_914 0 T [F] t351 = true := rfl
private def h353 : HereWit := (HS (SW 1640 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_914 0 [T] h353 = true := rfl
private def h355 : HereWit := (DF 0)
private theorem h355_ok : checkHereWit certSigmaS1Tbl st_914 0 [T,F] h355 = true := rfl
private def h357 : HereWit := (DF 0)
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_914 0 [T,F,F] h357 = true := rfl
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,F,F] t358 = true := rfl
private def h360 : HereWit := (DF 0)
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_914 0 [T,F,F,T] h360 = true := rfl
private def t361 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1641 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,F,T,F] t361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,F,T,T] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,F,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,F] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t363 : ShortTree := (PL 0 0)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F,T] t363 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t363
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t363_ok
private def t364 : ShortTree := (PL 0 0)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T,T] t364 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t364
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_914 0 T [T] t352 = true := checkShortTree_node_of h353_ok t354_ok t364_ok
private def t350 : ShortTree := SN none t351 t352
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_914 0 T [] t350 = true := checkShortTree_node_of rfl t351_ok t352_ok
private theorem st_914_ok : ∃ st mv, certSigmaS1Tbl.get 914 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_914) (mv := MF 0 T (LS (SW 1639 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t350) rfl (checkSigmaMove_freeze_of rfl rfl t350_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 1642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 915 sl9 = true := rfl

private def st_916 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F])] 0)
private def h367 : HereWit := (DF 0)
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_916 0 [F] h367 = true := rfl
private def t368 : ShortTree := (PR 0 0)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_916 0 F [F,F] t368 = true := rfl
private def h370 : HereWit := (DF 0)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_916 0 [T,F] h370 = true := rfl
private def t371 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1611 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1622 1 2 0 0 [2,0,4,3,5,6,1])))) PF))) (PR 0 0)) PF))) PF)
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_916 0 F [F,T,F] t371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1644 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_916 0 F [T,T,F] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_916 0 F [T,F] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_916 0 F [F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t373 : ShortTree := (PR 0 0)
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_916 0 F [T] t373 = true := rfl
private def t365 : ShortTree := SN none t366 t373
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_916 0 F [] t365 = true := checkShortTree_node_of rfl t366_ok t373_ok
private theorem st_916_ok : ∃ st mv, certSigmaS1Tbl.get 916 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_916) (mv := MF 0 F (LS (SW 1643 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t365) rfl (checkSigmaMove_freeze_of rfl rfl t365_ok)

private def st_917 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F])] 0)
private def t375 : ShortTree := (PL 0 0)
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_917 0 T [F] t375 = true := rfl
private def h377 : HereWit := (DF 0)
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_917 0 [T] h377 = true := rfl
private def t378 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1646 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_917 0 T [T,F] t378 = true := rfl
private def h380 : HereWit := (DF 0)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_917 0 [T,T] h380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1647 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1648 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_917 0 T [T,T,F] t381 = true := rfl
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_917 0 T [T,T,T] t382 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_917 0 T [T,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_917 0 T [T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t374 : ShortTree := SN none t375 t376
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_917 0 T [] t374 = true := checkShortTree_node_of rfl t375_ok t376_ok
private theorem st_917_ok : ∃ st mv, certSigmaS1Tbl.get 917 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_917) (mv := MF 0 T (LS (SW 1645 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t374) rfl (checkSigmaMove_freeze_of rfl rfl t374_ok)

private def st_918 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F])] 0)
private def h385 : HereWit := (DF 0)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_918 0 [F] h385 = true := rfl
private def t386 : ShortTree := (PR 0 0)
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_918 0 F [F,F] t386 = true := rfl
private def h388 : HereWit := (DF 0)
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_918 0 [T,F] h388 = true := rfl
private def t389 : ShortTree := (PR 0 0)
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_918 0 F [F,T,F] t389 = true := rfl
private def h391 : HereWit := (HS (SW 1626 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h391_ok : checkHereWit certSigmaS1Tbl st_918 0 [T,T,F] h391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1638 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_918 0 F [F,T,T,F] t392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_918 0 F [T,T,T,F] t393 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_918 0 F [T,T,F] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_918 0 F [T,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_918 0 F [F] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t394 : ShortTree := (PR 0 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_918 0 F [T] t394 = true := rfl
private def t383 : ShortTree := SN none t384 t394
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_918 0 F [] t383 = true := checkShortTree_node_of rfl t384_ok t394_ok
private theorem st_918_ok : ∃ st mv, certSigmaS1Tbl.get 918 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_918) (mv := MF 0 F (LS (SW 1649 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t383) rfl (checkSigmaMove_freeze_of rfl rfl t383_ok)

private def st_919 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F])] 0)
private def t396 : ShortTree := (PR 0 0)
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_919 0 F [F] t396 = true := rfl
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_919 0 [T] h398 = true := rfl
private def t399 : ShortTree := (PR 0 0)
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_919 0 F [F,T] t399 = true := rfl
private def h401 : HereWit := (DF 0)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_919 0 [T,T] h401 = true := rfl
private def h403 : HereWit := (DF 0)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_919 0 [F,T,T] h403 = true := rfl
private def h405 : HereWit := (DF 0)
private theorem h405_ok : checkHereWit certSigmaS1Tbl st_919 0 [F,F,T,T] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_919 0 F [F,F,F,T,T] t406 = true := rfl
private def t407 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1651 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_919 0 F [T,F,F,T,T] t407 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_919 0 F [F,F,T,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t408 : ShortTree := (PR 0 0)
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_919 0 F [T,F,T,T] t408 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t408
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_919 0 F [F,T,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t408_ok
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_919 0 F [T,T,T] t409 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t409
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_919 0 F [T,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t409_ok
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_919 0 F [T] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t395 : ShortTree := SN none t396 t397
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_919 0 F [] t395 = true := checkShortTree_node_of rfl t396_ok t397_ok
private theorem st_919_ok : ∃ st mv, certSigmaS1Tbl.get 919 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_919) (mv := MF 0 F (LS (SW 1650 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_920 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h412 : HereWit := (DF 0)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_920 0 [F] h412 = true := rfl
private def t413 : ShortTree := (PR 0 0)
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_920 0 F [F,F] t413 = true := rfl
private def h415 : HereWit := (DF 0)
private theorem h415_ok : checkHereWit certSigmaS1Tbl st_920 0 [T,F] h415 = true := rfl
private def t416 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1623 1 2 0 0 [0,2,3,4,5,1,6])))) PF))) (PR 0 0)) PF))) PF)
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_920 0 F [F,T,F] t416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1644 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_920 0 F [T,T,F] t417 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_920 0 F [T,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_920 0 F [F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t418 : ShortTree := (PR 0 0)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_920 0 F [T] t418 = true := rfl
private def t410 : ShortTree := SN none t411 t418
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_920 0 F [] t410 = true := checkShortTree_node_of rfl t411_ok t418_ok
private theorem st_920_ok : ∃ st mv, certSigmaS1Tbl.get 920 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_920) (mv := MF 0 F (LS (SW 1652 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t410) rfl (checkSigmaMove_freeze_of rfl rfl t410_ok)

private def st_921 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t419 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1654 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_921 0 F [] t419 = true := rfl
private theorem st_921_ok : ∃ st mv, certSigmaS1Tbl.get 921 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_921) (mv := MF 0 F (LS (SW 1653 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t419) rfl (checkSigmaMove_freeze_of rfl rfl t419_ok)

private def st_922 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t421 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1612 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF) (PR 0 0)))
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_922 0 F [F] t421 = true := rfl
private def t422 : ShortTree := (PR 0 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_922 0 F [T] t422 = true := rfl
private def t420 : ShortTree := SN none t421 t422
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_922 0 F [] t420 = true := checkShortTree_node_of rfl t421_ok t422_ok
private theorem st_922_ok : ∃ st mv, certSigmaS1Tbl.get 922 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_922) (mv := MF 0 F (LS (SW 1655 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def st_923 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t424 : ShortTree := (PL 0 0)
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_923 0 T [F] t424 = true := rfl
private def h426 : HereWit := (DF 0)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_923 0 [T] h426 = true := rfl
private def t427 : ShortTree := (PL 0 0)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_923 0 T [T,F] t427 = true := rfl
private def h429 : HereWit := (DF 0)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_923 0 [T,T] h429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1657 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1658 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_923 0 T [T,T,F] t430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_923 0 T [T,T,T] t431 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_923 0 T [T,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_923 0 T [T] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t423 : ShortTree := SN none t424 t425
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_923 0 T [] t423 = true := checkShortTree_node_of rfl t424_ok t425_ok
private theorem st_923_ok : ∃ st mv, certSigmaS1Tbl.get 923 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_923) (mv := MF 0 T (LS (SW 1656 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t423) rfl (checkSigmaMove_freeze_of rfl rfl t423_ok)

private def st_924 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F] [F,T,F])] 0)
private def h434 : HereWit := (DF 0)
private theorem h434_ok : checkHereWit certSigmaS1Tbl st_924 0 [F] h434 = true := rfl
private def t435 : ShortTree := (PR 0 0)
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_924 0 F [F,F] t435 = true := rfl
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_924 0 [T,F] h437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1619 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_924 0 F [F,T,F] t438 = true := rfl
private def h440 : HereWit := (HS (SW 1625 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_924 0 [T,T,F] h440 = true := rfl
private def h442 : HereWit := (HS (SW 1628 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_924 0 [F,T,T,F] h442 = true := rfl
private def t443 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1640 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_924 0 F [F,F,T,T,F] t443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_924 0 F [T,F,T,T,F] t444 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t444
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_924 0 F [F,T,T,F] t441 = true := checkShortTree_node_of h442_ok t443_ok t444_ok
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_924 0 F [T,T,T,F] t445 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t445
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_924 0 F [T,T,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t445_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_924 0 F [T,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_924 0 F [F] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t446 : ShortTree := (PR 0 0)
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_924 0 F [T] t446 = true := rfl
private def t432 : ShortTree := SN none t433 t446
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_924 0 F [] t432 = true := checkShortTree_node_of rfl t433_ok t446_ok
private theorem st_924_ok : ∃ st mv, certSigmaS1Tbl.get 924 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_924) (mv := MF 0 F (LS (SW 1659 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t432) rfl (checkSigmaMove_freeze_of rfl rfl t432_ok)

private def st_925 : SState := (SS [(SF [0] [] [F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F] [F,F,T,F])] 0)
private def t448 : ShortTree := (PR 0 0)
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F] t448 = true := rfl
private def h450 : HereWit := (DF 0)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_925 0 [T] h450 = true := rfl
private def t451 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (HS (SW 1661 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F,T] t451 = true := rfl
private def h453 : HereWit := (HS (SW 1662 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h453_ok : checkHereWit certSigmaS1Tbl st_925 0 [T,T] h453 = true := rfl
private def h455 : HereWit := (HS (SW 1663 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h455_ok : checkHereWit certSigmaS1Tbl st_925 0 [F,T,T] h455 = true := rfl
private def h457 : HereWit := (DF 0)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_925 0 [F,F,T,T] h457 = true := rfl
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F,F,F,T,T] t458 = true := rfl
private def h460 : HereWit := (DF 0)
private theorem h460_ok : checkHereWit certSigmaS1Tbl st_925 0 [T,F,F,T,T] h460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F,T,F,F,T,T] t461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1664 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 1)))) PF) PF)) PF)
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T,T,F,F,T,T] t462 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T,F,F,T,T] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F,F,T,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t463 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) PF) (PR 0 0))) PF) PF)
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T,F,T,T] t463 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t463
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_925 0 F [F,T,T] t454 = true := checkShortTree_node_of h455_ok t456_ok t463_ok
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T,T,T] t464 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t464
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T,T] t452 = true := checkShortTree_node_of h453_ok t454_ok t464_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_925 0 F [T] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t447 : ShortTree := SN none t448 t449
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_925 0 F [] t447 = true := checkShortTree_node_of rfl t448_ok t449_ok
private theorem st_925_ok : ∃ st mv, certSigmaS1Tbl.get 925 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_925) (mv := MF 0 F (LS (SW 1660 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t447) rfl (checkSigmaMove_freeze_of rfl rfl t447_ok)

private def st_926 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F] [F,T,F,F,T,F])] 0)
private def h467 : HereWit := (DF 0)
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_926 0 [F] h467 = true := rfl
private def t468 : ShortTree := (PR 0 0)
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_926 0 F [F,F] t468 = true := rfl
private def h470 : HereWit := (DF 0)
private theorem h470_ok : checkHereWit certSigmaS1Tbl st_926 0 [T,F] h470 = true := rfl
private def t471 : ShortTree := (PR 0 0)
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_926 0 F [F,T,F] t471 = true := rfl
private def h473 : HereWit := (DF 0)
private theorem h473_ok : checkHereWit certSigmaS1Tbl st_926 0 [T,T,F] h473 = true := rfl
private def t474 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (HS (SW 1635 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_926 0 F [F,T,T,F] t474 = true := rfl
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_926 0 F [T,T,T,F] t475 = true := rfl
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_926 0 F [T,T,F] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_926 0 F [T,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_926 0 F [F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t476 : ShortTree := (PR 0 0)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_926 0 F [T] t476 = true := rfl
private def t465 : ShortTree := SN none t466 t476
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_926 0 F [] t465 = true := checkShortTree_node_of rfl t466_ok t476_ok
private theorem st_926_ok : ∃ st mv, certSigmaS1Tbl.get 926 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_926) (mv := MF 0 F (LS (SW 1665 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t465) rfl (checkSigmaMove_freeze_of rfl rfl t465_ok)

private def st_927 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F])] 0)
private def t478 : ShortTree := (PL 0 0)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_927 0 T [F] t478 = true := rfl
private def h480 : HereWit := (DF 0)
private theorem h480_ok : checkHereWit certSigmaS1Tbl st_927 0 [T] h480 = true := rfl
private def t481 : ShortTree := (PL 0 0)
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,F] t481 = true := rfl
private def h483 : HereWit := (DF 0)
private theorem h483_ok : checkHereWit certSigmaS1Tbl st_927 0 [T,T] h483 = true := rfl
private def h485 : HereWit := (DF 0)
private theorem h485_ok : checkHereWit certSigmaS1Tbl st_927 0 [T,T,F] h485 = true := rfl
private def h487 : HereWit := (DF 0)
private theorem h487_ok : checkHereWit certSigmaS1Tbl st_927 0 [T,T,F,F] h487 = true := rfl
private def t488 : ShortTree := PF
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,F,F,F] t488 = true := rfl
private def t489 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1667 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,F,F,T] t489 = true := rfl
private def t486 : ShortTree := SN (some h487) t488 t489
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,F,F] t486 = true := checkShortTree_node_of h487_ok t488_ok t489_ok
private def t490 : ShortTree := PF
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,F,T] t490 = true := rfl
private def t484 : ShortTree := SN (some h485) t486 t490
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,F] t484 = true := checkShortTree_node_of h485_ok t486_ok t490_ok
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T,T] t491 = true := rfl
private def t482 : ShortTree := SN (some h483) t484 t491
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T,T] t482 = true := checkShortTree_node_of h483_ok t484_ok t491_ok
private def t479 : ShortTree := SN (some h480) t481 t482
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_927 0 T [T] t479 = true := checkShortTree_node_of h480_ok t481_ok t482_ok
private def t477 : ShortTree := SN none t478 t479
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_927 0 T [] t477 = true := checkShortTree_node_of rfl t478_ok t479_ok
private theorem st_927_ok : ∃ st mv, certSigmaS1Tbl.get 927 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_927) (mv := MF 0 T (LS (SW 1666 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def st_928 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F])] 0)
private def t493 : ShortTree := (PL 0 0)
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_928 0 T [F] t493 = true := rfl
private def h495 : HereWit := (DF 0)
private theorem h495_ok : checkHereWit certSigmaS1Tbl st_928 0 [T] h495 = true := rfl
private def t496 : ShortTree := (PL 0 0)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,F] t496 = true := rfl
private def h498 : HereWit := (DF 0)
private theorem h498_ok : checkHereWit certSigmaS1Tbl st_928 0 [T,T] h498 = true := rfl
private def h500 : HereWit := (DF 0)
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_928 0 [T,T,F] h500 = true := rfl
private def h502 : HereWit := (DF 0)
private theorem h502_ok : checkHereWit certSigmaS1Tbl st_928 0 [T,T,F,F] h502 = true := rfl
private def t503 : ShortTree := PF
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,F,F,F] t503 = true := rfl
private def t504 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1654 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,F,F,T] t504 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,F,F] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t505 : ShortTree := PF
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,F,T] t505 = true := rfl
private def t499 : ShortTree := SN (some h500) t501 t505
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t505_ok
private def t506 : ShortTree := PF
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T,T] t506 = true := rfl
private def t497 : ShortTree := SN (some h498) t499 t506
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T,T] t497 = true := checkShortTree_node_of h498_ok t499_ok t506_ok
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_928 0 T [T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t492 : ShortTree := SN none t493 t494
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_928 0 T [] t492 = true := checkShortTree_node_of rfl t493_ok t494_ok
private theorem st_928_ok : ∃ st mv, certSigmaS1Tbl.get 928 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_928) (mv := MF 0 T (LS (SW 1668 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t492) rfl (checkSigmaMove_freeze_of rfl rfl t492_ok)

private def st_929 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t508 : ShortTree := (PL 0 0)
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_929 0 T [F] t508 = true := rfl
private def h510 : HereWit := (DF 0)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_929 0 [T] h510 = true := rfl
private def t511 : ShortTree := (PL 0 0)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,F] t511 = true := rfl
private def h513 : HereWit := (DF 0)
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_929 0 [T,T] h513 = true := rfl
private def h515 : HereWit := (DF 0)
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_929 0 [T,T,F] h515 = true := rfl
private def h517 : HereWit := (DF 0)
private theorem h517_ok : checkHereWit certSigmaS1Tbl st_929 0 [T,T,F,F] h517 = true := rfl
private def t518 : ShortTree := PF
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,F,F,F] t518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1670 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,F,F,T] t519 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,F,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t520 : ShortTree := PF
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,F,T] t520 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t520
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t520_ok
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T,T] t521 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t521
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t521_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_929 0 T [T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t507 : ShortTree := SN none t508 t509
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_929 0 T [] t507 = true := checkShortTree_node_of rfl t508_ok t509_ok
private theorem st_929_ok : ∃ st mv, certSigmaS1Tbl.get 929 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_929) (mv := MF 0 T (LS (SW 1669 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t507) rfl (checkSigmaMove_freeze_of rfl rfl t507_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 1671 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (PL 1 1))) PF) PF))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 930 sl10 = true := rfl

private def st_931 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t522 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1673 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) (PL 0 0))) PF) PF)))
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_931 0 T [] t522 = true := rfl
private theorem st_931_ok : ∃ st mv, certSigmaS1Tbl.get 931 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_931) (mv := MF 0 T (LS (SW 1672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def st_932 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t523 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1675 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_932 0 F [] t523 = true := rfl
private theorem st_932_ok : ∃ st mv, certSigmaS1Tbl.get 932 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_932) (mv := MF 0 F (LS (SW 1674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_933 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F])] 0)
private def h526 : HereWit := (DF 0)
private theorem h526_ok : checkHereWit certSigmaS1Tbl st_933 0 [F] h526 = true := rfl
private def t527 : ShortTree := (PL 0 0)
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_933 0 T [F,F] t527 = true := rfl
private def h529 : HereWit := (DF 1)
private theorem h529_ok : checkHereWit certSigmaS1Tbl st_933 0 [F,T] h529 = true := rfl
private def t530 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1647 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1657 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_933 0 T [F,T,F] t530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_933 0 T [F,T,T] t531 = true := rfl
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_933 0 T [F,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_933 0 T [F] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t532 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1675 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF)) PF) PF))) PF) PF))
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_933 0 T [T] t532 = true := rfl
private def t524 : ShortTree := SN none t525 t532
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_933 0 T [] t524 = true := checkShortTree_node_of rfl t525_ok t532_ok
private theorem st_933_ok : ∃ st mv, certSigmaS1Tbl.get 933 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_933) (mv := MF 0 T (LS (SW 1676 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t524) rfl (checkSigmaMove_freeze_of rfl rfl t524_ok)

private def st_934 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 0)
private def h535 : HereWit := (DF 0)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_934 0 [F] h535 = true := rfl
private def t536 : ShortTree := (PL 0 0)
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_934 0 T [F,F] t536 = true := rfl
private def h538 : HereWit := (DF 0)
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_934 0 [F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1678 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1679 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_934 0 T [F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_934 0 T [F,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_934 0 T [F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_934 0 T [F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PL 1 1)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_934 0 T [T] t541 = true := rfl
private def t533 : ShortTree := SN none t534 t541
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_934 0 T [] t533 = true := checkShortTree_node_of rfl t534_ok t541_ok
private theorem st_934_ok : ∃ st mv, certSigmaS1Tbl.get 934 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_934) (mv := MF 0 T (LS (SW 1677 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t533) rfl (checkSigmaMove_freeze_of rfl rfl t533_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 1680 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 935 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 1681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 936 sl12 = true := rfl

private def st_937 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F])] 0)
private def t542 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1658 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0))
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_937 0 T [] t542 = true := rfl
private theorem st_937_ok : ∃ st mv, certSigmaS1Tbl.get 937 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_937) (mv := MF 0 T (LS (SW 1682 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t542) rfl (checkSigmaMove_freeze_of rfl rfl t542_ok)

private def st_938 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 0)
private def t544 : ShortTree := (PR 0 0)
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_938 0 F [F] t544 = true := rfl
private def h546 : HereWit := (DF 0)
private theorem h546_ok : checkHereWit certSigmaS1Tbl st_938 0 [T] h546 = true := rfl
private def h548 : HereWit := (HS (SW 1661 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h548_ok : checkHereWit certSigmaS1Tbl st_938 0 [F,T] h548 = true := rfl
private def h550 : HereWit := (DF 0)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_938 0 [F,F,T] h550 = true := rfl
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_938 0 F [F,F,F,T] t551 = true := rfl
private def h553 : HereWit := (DF 0)
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_938 0 [T,F,F,T] h553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_938 0 F [F,T,F,F,T] t554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1684 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_938 0 F [T,T,F,F,T] t555 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_938 0 F [T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_938 0 F [F,F,T] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t556 : ShortTree := (PR 0 0)
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_938 0 F [T,F,T] t556 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t556
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_938 0 F [F,T] t547 = true := checkShortTree_node_of h548_ok t549_ok t556_ok
private def t557 : ShortTree := (PR 0 0)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_938 0 F [T,T] t557 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t557
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_938 0 F [T] t545 = true := checkShortTree_node_of h546_ok t547_ok t557_ok
private def t543 : ShortTree := SN none t544 t545
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_938 0 F [] t543 = true := checkShortTree_node_of rfl t544_ok t545_ok
private theorem st_938_ok : ∃ st mv, certSigmaS1Tbl.get 938 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_938) (mv := MF 0 F (LS (SW 1683 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_939 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def h560 : HereWit := (DF 0)
private theorem h560_ok : checkHereWit certSigmaS1Tbl st_939 0 [F] h560 = true := rfl
private def t561 : ShortTree := (PR 0 0)
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_939 0 F [F,F] t561 = true := rfl
private def h563 : HereWit := (DF 0)
private theorem h563_ok : checkHereWit certSigmaS1Tbl st_939 0 [T,F] h563 = true := rfl
private def t564 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_939 0 F [F,T,F] t564 = true := rfl
private def t565 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1646 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_939 0 F [T,T,F] t565 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_939 0 F [T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_939 0 F [F] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t566 : ShortTree := (PR 0 0)
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_939 0 F [T] t566 = true := rfl
private def t558 : ShortTree := SN none t559 t566
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_939 0 F [] t558 = true := checkShortTree_node_of rfl t559_ok t566_ok
private theorem st_939_ok : ∃ st mv, certSigmaS1Tbl.get 939 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_939) (mv := MF 0 F (LS (SW 1685 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def st_940 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def t568 : ShortTree := (PR 0 0)
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_940 0 F [F] t568 = true := rfl
private def h570 : HereWit := (DF 0)
private theorem h570_ok : checkHereWit certSigmaS1Tbl st_940 0 [T] h570 = true := rfl
private def t571 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_940 0 F [F,T] t571 = true := rfl
private def t572 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1687 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1688 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_940 0 F [T,T] t572 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t572
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_940 0 F [T] t569 = true := checkShortTree_node_of h570_ok t571_ok t572_ok
private def t567 : ShortTree := SN none t568 t569
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_940 0 F [] t567 = true := checkShortTree_node_of rfl t568_ok t569_ok
private theorem st_940_ok : ∃ st mv, certSigmaS1Tbl.get 940 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_940) (mv := MF 0 F (LS (SW 1686 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t567) rfl (checkSigmaMove_freeze_of rfl rfl t567_ok)

private def st_941 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F])] 0)
private def t573 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1620 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_941 0 T [] t573 = true := rfl
private theorem st_941_ok : ∃ st mv, certSigmaS1Tbl.get 941 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_941) (mv := MF 0 T (LS (SW 1689 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t573) rfl (checkSigmaMove_freeze_of rfl rfl t573_ok)

private def st_942 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F])] 0)
private def t574 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1684 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_942 0 T [] t574 = true := rfl
private theorem st_942_ok : ∃ st mv, certSigmaS1Tbl.get 942 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_942) (mv := MF 0 T (LS (SW 1690 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t574) rfl (checkSigmaMove_freeze_of rfl rfl t574_ok)

private def st_943 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F])] 0)
private def t575 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1636 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_943 0 T [] t575 = true := rfl
private theorem st_943_ok : ∃ st mv, certSigmaS1Tbl.get 943 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_943) (mv := MF 0 T (LS (SW 1691 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t575) rfl (checkSigmaMove_freeze_of rfl rfl t575_ok)

private def st_944 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F])] 0)
private def t576 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1693 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_944 0 T [] t576 = true := rfl
private theorem st_944_ok : ∃ st mv, certSigmaS1Tbl.get 944 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_944) (mv := MF 0 T (LS (SW 1692 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t576) rfl (checkSigmaMove_freeze_of rfl rfl t576_ok)

private def st_945 : SState := (SS [(SF [0] [] [T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F] [F,T,T,F])] 0)
private def h579 : HereWit := (DF 0)
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_945 0 [F] h579 = true := rfl
private def t580 : ShortTree := (PL 0 0)
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,F] t580 = true := rfl
private def h582 : HereWit := (HS (SW 1662 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h582_ok : checkHereWit certSigmaS1Tbl st_945 0 [F,T] h582 = true := rfl
private def h584 : HereWit := (HS (SW 1608 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h584_ok : checkHereWit certSigmaS1Tbl st_945 0 [F,T,F] h584 = true := rfl
private def h586 : HereWit := (DF 0)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_945 0 [F,T,F,F] h586 = true := rfl
private def t587 : ShortTree := PF
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,F,F,F] t587 = true := rfl
private def t588 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,F,F,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,F,F] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t589 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,F,T] t589 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t589
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,F] t583 = true := checkShortTree_node_of h584_ok t585_ok t589_ok
private def t590 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T,T] t590 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t590
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F,T] t581 = true := checkShortTree_node_of h582_ok t583_ok t590_ok
private def t578 : ShortTree := SN (some h579) t580 t581
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_945 0 T [F] t578 = true := checkShortTree_node_of h579_ok t580_ok t581_ok
private def t591 : ShortTree := (PL 0 0)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_945 0 T [T] t591 = true := rfl
private def t577 : ShortTree := SN none t578 t591
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_945 0 T [] t577 = true := checkShortTree_node_of rfl t578_ok t591_ok
private theorem st_945_ok : ∃ st mv, certSigmaS1Tbl.get 945 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_945) (mv := MF 0 T (LS (SW 1694 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t577) rfl (checkSigmaMove_freeze_of rfl rfl t577_ok)

private def st_946 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F] [F,F,T,T,F])] 0)
private def h594 : HereWit := (DF 0)
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_946 0 [F] h594 = true := rfl
private def t595 : ShortTree := (PL 0 0)
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,F] t595 = true := rfl
private def h597 : HereWit := (HS (SW 1663 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_946 0 [F,T] h597 = true := rfl
private def h599 : HereWit := (DF 0)
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_946 0 [F,T,F] h599 = true := rfl
private def h601 : HereWit := (DF 0)
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_946 0 [F,T,F,F] h601 = true := rfl
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,F,F,F] t602 = true := rfl
private def t603 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,F,F,T] t603 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,F,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t604 : ShortTree := (PL 1 1)
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,F,T] t604 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t604
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t604_ok
private def t605 : ShortTree := (PL 1 1)
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T,T] t605 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t605
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t605_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_946 0 T [F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t606 : ShortTree := (PL 0 0)
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_946 0 T [T] t606 = true := rfl
private def t592 : ShortTree := SN none t593 t606
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_946 0 T [] t592 = true := checkShortTree_node_of rfl t593_ok t606_ok
private theorem st_946_ok : ∃ st mv, certSigmaS1Tbl.get 946 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_946) (mv := MF 0 T (LS (SW 1695 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t592) rfl (checkSigmaMove_freeze_of rfl rfl t592_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 1696 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 947 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 1697 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 948 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 1698 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 949 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 1699 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 950 sl16 = true := rfl

private def st_951 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F])] 0)
private def h609 : HereWit := (DF 0)
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_951 0 [F] h609 = true := rfl
private def t610 : ShortTree := (PL 0 0)
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,F] t610 = true := rfl
private def h612 : HereWit := (DF 0)
private theorem h612_ok : checkHereWit certSigmaS1Tbl st_951 0 [F,T] h612 = true := rfl
private def h614 : HereWit := (DF 0)
private theorem h614_ok : checkHereWit certSigmaS1Tbl st_951 0 [F,T,F] h614 = true := rfl
private def h616 : HereWit := (DF 0)
private theorem h616_ok : checkHereWit certSigmaS1Tbl st_951 0 [F,T,F,F] h616 = true := rfl
private def t617 : ShortTree := PF
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,F,F] t617 = true := rfl
private def h619 : HereWit := (DF 1)
private theorem h619_ok : checkHereWit certSigmaS1Tbl st_951 0 [F,T,F,F,T] h619 = true := rfl
private def t620 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1693 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,F,T,F] t620 = true := rfl
private def t621 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,F,T,T] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,F,T] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,F] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t622 : ShortTree := (PL 0 0)
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F,T] t622 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t622
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t622_ok
private def t623 : ShortTree := (PL 0 0)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T,T] t623 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t623
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F,T] t611 = true := checkShortTree_node_of h612_ok t613_ok t623_ok
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_951 0 T [F] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def t624 : ShortTree := (PL 0 0)
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_951 0 T [T] t624 = true := rfl
private def t607 : ShortTree := SN none t608 t624
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_951 0 T [] t607 = true := checkShortTree_node_of rfl t608_ok t624_ok
private theorem st_951_ok : ∃ st mv, certSigmaS1Tbl.get 951 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_951) (mv := MF 0 T (LS (SW 1700 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t607) rfl (checkSigmaMove_freeze_of rfl rfl t607_ok)

private def st_952 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F])] 0)
private def h627 : HereWit := (DF 0)
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_952 0 [F] h627 = true := rfl
private def t628 : ShortTree := (PL 0 0)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,F] t628 = true := rfl
private def h630 : HereWit := (DF 0)
private theorem h630_ok : checkHereWit certSigmaS1Tbl st_952 0 [F,T] h630 = true := rfl
private def h632 : HereWit := (HS (SW 1609 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_952 0 [F,T,F] h632 = true := rfl
private def h634 : HereWit := (DF 0)
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_952 0 [F,T,F,F] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,F,F] t635 = true := rfl
private def h637 : HereWit := (DF 0)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_952 0 [F,T,F,F,T] h637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1651 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,F,T,F] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,F,T,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t640 : ShortTree := (PL 0 0)
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F,T] t640 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t640
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t640_ok
private def t641 : ShortTree := (PL 0 0)
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T,T] t641 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t641
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F,T] t629 = true := checkShortTree_node_of h630_ok t631_ok t641_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_952 0 T [F] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t642 : ShortTree := (PL 0 0)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_952 0 T [T] t642 = true := rfl
private def t625 : ShortTree := SN none t626 t642
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_952 0 T [] t625 = true := checkShortTree_node_of rfl t626_ok t642_ok
private theorem st_952_ok : ∃ st mv, certSigmaS1Tbl.get 952 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_952) (mv := MF 0 T (LS (SW 1701 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t625) rfl (checkSigmaMove_freeze_of rfl rfl t625_ok)

private def st_953 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F])] 0)
private def h645 : HereWit := (DF 0)
private theorem h645_ok : checkHereWit certSigmaS1Tbl st_953 0 [F] h645 = true := rfl
private def t646 : ShortTree := (PL 0 0)
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,F] t646 = true := rfl
private def h648 : HereWit := (HS (SW 1664 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_953 0 [F,T] h648 = true := rfl
private def h650 : HereWit := (DF 0)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_953 0 [F,T,F] h650 = true := rfl
private def h652 : HereWit := (DF 0)
private theorem h652_ok : checkHereWit certSigmaS1Tbl st_953 0 [F,T,F,F] h652 = true := rfl
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,F,F] t653 = true := rfl
private def h655 : HereWit := (DF 0)
private theorem h655_ok : checkHereWit certSigmaS1Tbl st_953 0 [F,T,F,F,T] h655 = true := rfl
private def t656 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1703 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,F,T,F] t656 = true := rfl
private def t657 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,F,T,T] t657 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t657
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,F,T] t654 = true := checkShortTree_node_of h655_ok t656_ok t657_ok
private def t651 : ShortTree := SN (some h652) t653 t654
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,F] t651 = true := checkShortTree_node_of h652_ok t653_ok t654_ok
private def t658 : ShortTree := (PL 0 0)
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F,T] t658 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t658
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t658_ok
private def t659 : ShortTree := (PL 0 0)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T,T] t659 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t659
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F,T] t647 = true := checkShortTree_node_of h648_ok t649_ok t659_ok
private def t644 : ShortTree := SN (some h645) t646 t647
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_953 0 T [F] t644 = true := checkShortTree_node_of h645_ok t646_ok t647_ok
private def t660 : ShortTree := (PL 0 0)
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_953 0 T [T] t660 = true := rfl
private def t643 : ShortTree := SN none t644 t660
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_953 0 T [] t643 = true := checkShortTree_node_of rfl t644_ok t660_ok
private theorem st_953_ok : ∃ st mv, certSigmaS1Tbl.get 953 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_953) (mv := MF 0 T (LS (SW 1702 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t643) rfl (checkSigmaMove_freeze_of rfl rfl t643_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 1704 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 954 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 1705 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 955 sl18 = true := rfl

private def st_956 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F])] 0)
private def t661 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1667 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1673 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_956 0 F [] t661 = true := rfl
private theorem st_956_ok : ∃ st mv, certSigmaS1Tbl.get 956 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_956) (mv := MF 0 F (LS (SW 1706 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t661) rfl (checkSigmaMove_freeze_of rfl rfl t661_ok)

private def st_957 : SState := (SS [(SF [0] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F] [F,T,F,T,T,F])] 0)
private def h664 : HereWit := (DF 0)
private theorem h664_ok : checkHereWit certSigmaS1Tbl st_957 0 [F] h664 = true := rfl
private def t665 : ShortTree := (PL 0 0)
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_957 0 T [F,F] t665 = true := rfl
private def h667 : HereWit := (DF 0)
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_957 0 [F,T] h667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_957 0 T [F,T,F] t668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1614 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_957 0 T [F,T,T] t669 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_957 0 T [F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_957 0 T [F] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t670 : ShortTree := (PL 0 0)
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_957 0 T [T] t670 = true := rfl
private def t662 : ShortTree := SN none t663 t670
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_957 0 T [] t662 = true := checkShortTree_node_of rfl t663_ok t670_ok
private theorem st_957_ok : ∃ st mv, certSigmaS1Tbl.get 957 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_957) (mv := MF 0 T (LS (SW 1707 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t662) rfl (checkSigmaMove_freeze_of rfl rfl t662_ok)

private def st_958 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F])] 0)
private def h673 : HereWit := (DF 0)
private theorem h673_ok : checkHereWit certSigmaS1Tbl st_958 0 [F] h673 = true := rfl
private def t674 : ShortTree := (PL 0 0)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_958 0 T [F,F] t674 = true := rfl
private def h676 : HereWit := (DF 0)
private theorem h676_ok : checkHereWit certSigmaS1Tbl st_958 0 [F,T] h676 = true := rfl
private def t677 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1687 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) PF) PF)))
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_958 0 T [F,T,F] t677 = true := rfl
private def t678 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1678 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1709 1 2 0 0 [2,0,4,3,5,6,1]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_958 0 T [F,T,T] t678 = true := rfl
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_958 0 T [F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t672 : ShortTree := SN (some h673) t674 t675
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_958 0 T [F] t672 = true := checkShortTree_node_of h673_ok t674_ok t675_ok
private def t679 : ShortTree := (PL 0 0)
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_958 0 T [T] t679 = true := rfl
private def t671 : ShortTree := SN none t672 t679
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_958 0 T [] t671 = true := checkShortTree_node_of rfl t672_ok t679_ok
private theorem st_958_ok : ∃ st mv, certSigmaS1Tbl.get 958 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_958) (mv := MF 0 T (LS (SW 1708 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t671) rfl (checkSigmaMove_freeze_of rfl rfl t671_ok)

private def st_959 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F])] 0)
private def h682 : HereWit := (DF 0)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_959 0 [F] h682 = true := rfl
private def t683 : ShortTree := (PR 0 0)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_959 0 F [F,F] t683 = true := rfl
private def h685 : HereWit := (DF 0)
private theorem h685_ok : checkHereWit certSigmaS1Tbl st_959 0 [T,F] h685 = true := rfl
private def t686 : ShortTree := (PR 0 0)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_959 0 F [F,T,F] t686 = true := rfl
private def h688 : HereWit := (DF 0)
private theorem h688_ok : checkHereWit certSigmaS1Tbl st_959 0 [T,T,F] h688 = true := rfl
private def h690 : HereWit := (HS (SW 1629 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h690_ok : checkHereWit certSigmaS1Tbl st_959 0 [F,T,T,F] h690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1641 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_959 0 F [F,F,T,T,F] t691 = true := rfl
private def t692 : ShortTree := (PR 0 0)
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_959 0 F [T,F,T,T,F] t692 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_959 0 F [F,T,T,F] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def t693 : ShortTree := PF
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_959 0 F [T,T,T,F] t693 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t693
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_959 0 F [T,T,F] t687 = true := checkShortTree_node_of h688_ok t689_ok t693_ok
private def t684 : ShortTree := SN (some h685) t686 t687
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_959 0 F [T,F] t684 = true := checkShortTree_node_of h685_ok t686_ok t687_ok
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_959 0 F [F] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def t694 : ShortTree := (PR 0 0)
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_959 0 F [T] t694 = true := rfl
private def t680 : ShortTree := SN none t681 t694
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_959 0 F [] t680 = true := checkShortTree_node_of rfl t681_ok t694_ok
private theorem st_959_ok : ∃ st mv, certSigmaS1Tbl.get 959 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_959) (mv := MF 0 F (LS (SW 1710 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t680) rfl (checkSigmaMove_freeze_of rfl rfl t680_ok)

private def st_960 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F])] 0)
private def t696 : ShortTree := (PR 0 0)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_960 0 F [F] t696 = true := rfl
private def h698 : HereWit := (DF 0)
private theorem h698_ok : checkHereWit certSigmaS1Tbl st_960 0 [T] h698 = true := rfl
private def t699 : ShortTree := (PR 0 0)
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_960 0 F [F,T] t699 = true := rfl
private def h701 : HereWit := (DF 0)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_960 0 [T,T] h701 = true := rfl
private def h703 : HereWit := (DF 0)
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_960 0 [F,T,T] h703 = true := rfl
private def h705 : HereWit := (DF 0)
private theorem h705_ok : checkHereWit certSigmaS1Tbl st_960 0 [F,F,T,T] h705 = true := rfl
private def t706 : ShortTree := PF
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_960 0 F [F,F,F,T,T] t706 = true := rfl
private def t707 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1703 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_960 0 F [T,F,F,T,T] t707 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t707
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_960 0 F [F,F,T,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t707_ok
private def t708 : ShortTree := (PR 0 0)
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_960 0 F [T,F,T,T] t708 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t708
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_960 0 F [F,T,T] t702 = true := checkShortTree_node_of h703_ok t704_ok t708_ok
private def t709 : ShortTree := PF
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_960 0 F [T,T,T] t709 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t709
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_960 0 F [T,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t709_ok
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_960 0 F [T] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t695 : ShortTree := SN none t696 t697
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_960 0 F [] t695 = true := checkShortTree_node_of rfl t696_ok t697_ok
private theorem st_960_ok : ∃ st mv, certSigmaS1Tbl.get 960 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_960) (mv := MF 0 F (LS (SW 1711 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t695) rfl (checkSigmaMove_freeze_of rfl rfl t695_ok)

private def st_961 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h712 : HereWit := (DF 0)
private theorem h712_ok : checkHereWit certSigmaS1Tbl st_961 0 [F] h712 = true := rfl
private def t713 : ShortTree := (PL 0 0)
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_961 0 T [F,F] t713 = true := rfl
private def h715 : HereWit := (DF 0)
private theorem h715_ok : checkHereWit certSigmaS1Tbl st_961 0 [F,T] h715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1648 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_961 0 T [F,T,F] t716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_961 0 T [F,T,T] t717 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t717
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_961 0 T [F,T] t714 = true := checkShortTree_node_of h715_ok t716_ok t717_ok
private def t711 : ShortTree := SN (some h712) t713 t714
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_961 0 T [F] t711 = true := checkShortTree_node_of h712_ok t713_ok t714_ok
private def t718 : ShortTree := (PL 0 0)
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_961 0 T [T] t718 = true := rfl
private def t710 : ShortTree := SN none t711 t718
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_961 0 T [] t710 = true := checkShortTree_node_of rfl t711_ok t718_ok
private theorem st_961_ok : ∃ st mv, certSigmaS1Tbl.get 961 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_961) (mv := MF 0 T (LS (SW 1712 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t710) rfl (checkSigmaMove_freeze_of rfl rfl t710_ok)

private def st_962 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h721 : HereWit := (DF 0)
private theorem h721_ok : checkHereWit certSigmaS1Tbl st_962 0 [F] h721 = true := rfl
private def t722 : ShortTree := (PL 0 0)
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_962 0 T [F,F] t722 = true := rfl
private def h724 : HereWit := (DF 0)
private theorem h724_ok : checkHereWit certSigmaS1Tbl st_962 0 [F,T] h724 = true := rfl
private def t725 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1709 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1688 1 2 0 0 [0,2,3,4,5,1,6])))) PF) PF))) PF) PF)))
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_962 0 T [F,T,F] t725 = true := rfl
private def t726 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_962 0 T [F,T,T] t726 = true := rfl
private def t723 : ShortTree := SN (some h724) t725 t726
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_962 0 T [F,T] t723 = true := checkShortTree_node_of h724_ok t725_ok t726_ok
private def t720 : ShortTree := SN (some h721) t722 t723
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_962 0 T [F] t720 = true := checkShortTree_node_of h721_ok t722_ok t723_ok
private def t727 : ShortTree := (PL 0 0)
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_962 0 T [T] t727 = true := rfl
private def t719 : ShortTree := SN none t720 t727
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_962 0 T [] t719 = true := checkShortTree_node_of rfl t720_ok t727_ok
private theorem st_962_ok : ∃ st mv, certSigmaS1Tbl.get 962 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_962) (mv := MF 0 T (LS (SW 1713 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t719) rfl (checkSigmaMove_freeze_of rfl rfl t719_ok)

private def st_963 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F])] 0)
private def t728 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1670 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_963 0 F [] t728 = true := rfl
private theorem st_963_ok : ∃ st mv, certSigmaS1Tbl.get 963 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_963) (mv := MF 0 F (LS (SW 1714 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t728) rfl (checkSigmaMove_freeze_of rfl rfl t728_ok)

private def st_964 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t730 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1615 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_964 0 T [F] t730 = true := rfl
private def t731 : ShortTree := (PL 0 0)
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_964 0 T [T] t731 = true := rfl
private def t729 : ShortTree := SN none t730 t731
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_964 0 T [] t729 = true := checkShortTree_node_of rfl t730_ok t731_ok
private theorem st_964_ok : ∃ st mv, certSigmaS1Tbl.get 964 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_964) (mv := MF 0 T (LS (SW 1715 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t729) rfl (checkSigmaMove_freeze_of rfl rfl t729_ok)

private def st_965 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t733 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1679 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_965 0 T [F] t733 = true := rfl
private def t734 : ShortTree := (PL 0 0)
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_965 0 T [T] t734 = true := rfl
private def t732 : ShortTree := SN none t733 t734
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_965 0 T [] t732 = true := checkShortTree_node_of rfl t733_ok t734_ok
private theorem st_965_ok : ∃ st mv, certSigmaS1Tbl.get 965 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_965) (mv := MF 0 T (LS (SW 1716 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t732) rfl (checkSigmaMove_freeze_of rfl rfl t732_ok)

private def st_966 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 1)
private def t736 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 967 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 968 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 969 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 5)) (PL 5 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_966 1 T [F] t736 = true := rfl
private def h738 : HereWit := (HS (SW 970 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h738_ok : checkHereWit certSigmaS1Tbl st_966 1 [T] h738 = true := rfl
private def h740 : HereWit := (HS (SW 971 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h740_ok : checkHereWit certSigmaS1Tbl st_966 1 [T,F] h740 = true := rfl
private def h742 : HereWit := (DF 0)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_966 1 [T,F,F] h742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,F,F] t743 = true := rfl
private def h745 : HereWit := (HS (SW 972 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h745_ok : checkHereWit certSigmaS1Tbl st_966 1 [T,F,F,T] h745 = true := rfl
private def t746 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (HS (SW 973 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 974 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 975 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 976 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF))) PF) PF)))
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,F,T,F] t746 = true := rfl
private def t747 : ShortTree := (SN (some (HS (SW 977 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 978 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 979 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 980 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 981 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,F,T,T] t747 = true := rfl
private def t744 : ShortTree := SN (some h745) t746 t747
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,F,T] t744 = true := checkShortTree_node_of h745_ok t746_ok t747_ok
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,F] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t748 : ShortTree := (PL 5 2)
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F,T] t748 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t748
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,F] t739 = true := checkShortTree_node_of h740_ok t741_ok t748_ok
private def t749 : ShortTree := (PL 5 2)
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T,T] t749 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t749
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_966 1 T [T] t737 = true := checkShortTree_node_of h738_ok t739_ok t749_ok
private def t735 : ShortTree := SN none t736 t737
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_966 1 T [] t735 = true := checkShortTree_node_of rfl t736_ok t737_ok
private theorem st_966_ok : ∃ st mv, certSigmaS1Tbl.get 966 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_966) (mv := MF 1 T (LS (SW 1717 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t735) rfl (checkSigmaMove_freeze_of rfl rfl t735_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 1718 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 967 sl19 = true := rfl

private def st_968 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F])] 0)
private def t751 : ShortTree := (PL 0 0)
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_968 0 T [F] t751 = true := rfl
private def h753 : HereWit := (HS (SW 1720 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h753_ok : checkHereWit certSigmaS1Tbl st_968 0 [T] h753 = true := rfl
private def h755 : HereWit := (DF 0)
private theorem h755_ok : checkHereWit certSigmaS1Tbl st_968 0 [T,F] h755 = true := rfl
private def h757 : HereWit := (DF 0)
private theorem h757_ok : checkHereWit certSigmaS1Tbl st_968 0 [T,F,F] h757 = true := rfl
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,F,F] t758 = true := rfl
private def h760 : HereWit := (DF 0)
private theorem h760_ok : checkHereWit certSigmaS1Tbl st_968 0 [T,F,F,T] h760 = true := rfl
private def t761 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1721 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,F,T,F] t761 = true := rfl
private def t762 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,F,T,T] t762 = true := rfl
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,F,T] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,F] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t763 : ShortTree := (PL 1 1)
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F,T] t763 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t763
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t763_ok
private def t764 : ShortTree := (PL 1 1)
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T,T] t764 = true := rfl
private def t752 : ShortTree := SN (some h753) t754 t764
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_968 0 T [T] t752 = true := checkShortTree_node_of h753_ok t754_ok t764_ok
private def t750 : ShortTree := SN none t751 t752
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_968 0 T [] t750 = true := checkShortTree_node_of rfl t751_ok t752_ok
private theorem st_968_ok : ∃ st mv, certSigmaS1Tbl.get 968 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_968) (mv := MF 0 T (LS (SW 1719 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t750) rfl (checkSigmaMove_freeze_of rfl rfl t750_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LS (SW 1722 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 969 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 1723 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 1720 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2)))),
  (MF 0 T (LS (SW 1724 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 1725 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 1 1) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 970 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 T (LS (SW 1726 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 1721 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0))),
  (MF 0 T (LS (SW 1727 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 1728 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 973 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LS (SW 1729 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 1730 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 976 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 0 T (LS (SW 1731 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 1732 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 978 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 T (LS (SW 1733 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 1 1)))),
  (MF 0 T (LS (SW 1734 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 980 sl25 = true := rfl

private def st_982 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t766 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 983 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 984 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 985 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 5)) (PL 5 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_982 1 T [F] t766 = true := rfl
private def h768 : HereWit := (HS (SW 986 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_982 1 [T] h768 = true := rfl
private def h770 : HereWit := (HS (SW 987 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_982 1 [T,F] h770 = true := rfl
private def h772 : HereWit := (DF 0)
private theorem h772_ok : checkHereWit certSigmaS1Tbl st_982 1 [T,F,F] h772 = true := rfl
private def t773 : ShortTree := PF
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,F,F] t773 = true := rfl
private def h775 : HereWit := (HS (SW 988 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h775_ok : checkHereWit certSigmaS1Tbl st_982 1 [T,F,F,T] h775 = true := rfl
private def t776 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (HS (SW 989 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 990 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PL 5 2) (SN (some (HS (SW 991 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SL (HS (SW 992 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) PF))) PF) PF)))
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,F,T,F] t776 = true := rfl
private def t777 : ShortTree := (SN (some (HS (SW 993 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 994 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 995 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 996 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 997 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,F,T,T] t777 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,F,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,F] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t778 : ShortTree := (PL 5 2)
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F,T] t778 = true := rfl
private def t769 : ShortTree := SN (some h770) t771 t778
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,F] t769 = true := checkShortTree_node_of h770_ok t771_ok t778_ok
private def t779 : ShortTree := (PL 5 2)
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T,T] t779 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t779
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_982 1 T [T] t767 = true := checkShortTree_node_of h768_ok t769_ok t779_ok
private def t765 : ShortTree := SN none t766 t767
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_982 1 T [] t765 = true := checkShortTree_node_of rfl t766_ok t767_ok
private theorem st_982_ok : ∃ st mv, certSigmaS1Tbl.get 982 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_982) (mv := MF 1 T (LS (SW 1735 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t765) rfl (checkSigmaMove_freeze_of rfl rfl t765_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LS (SW 1736 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 983 sl26 = true := rfl

private def st_984 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 0)
private def h782 : HereWit := (DF 5)
private theorem h782_ok : checkHereWit certSigmaS1Tbl st_984 2 [F] h782 = true := rfl
private def h784 : HereWit := (DF 3)
private theorem h784_ok : checkHereWit certSigmaS1Tbl st_984 2 [F,F] h784 = true := rfl
private def t785 : ShortTree := PF
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_984 2 F [F,F,F] t785 = true := rfl
private def h787 : HereWit := (DF 8)
private theorem h787_ok : checkHereWit certSigmaS1Tbl st_984 2 [T,F,F] h787 = true := rfl
private def t788 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 1738 0 1 0 0 [0,5,1,3,2,4,6]))) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 5)) (SL (DF 3)) PF) (SN (some (DF 5)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_984 2 F [F,T,F,F] t788 = true := rfl
private def t789 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_984 2 F [T,T,F,F] t789 = true := rfl
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_984 2 F [T,F,F] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def t783 : ShortTree := SN (some h784) t785 t786
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_984 2 F [F,F] t783 = true := checkShortTree_node_of h784_ok t785_ok t786_ok
private def t790 : ShortTree := (PR 5 0)
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_984 2 F [T,F] t790 = true := rfl
private def t781 : ShortTree := SN (some h782) t783 t790
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_984 2 F [F] t781 = true := checkShortTree_node_of h782_ok t783_ok t790_ok
private def t791 : ShortTree := (PR 5 0)
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_984 2 F [T] t791 = true := rfl
private def t780 : ShortTree := SN none t781 t791
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_984 2 F [] t780 = true := checkShortTree_node_of rfl t781_ok t791_ok
private theorem st_984_ok : ∃ st mv, certSigmaS1Tbl.get 984 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_984) (mv := MF 2 F (LS (SW 1737 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t780) rfl (checkSigmaMove_freeze_of rfl rfl t780_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LS (SW 1739 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 985 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 T (LS (SW 1740 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 1741 1 2 0 0 [0,2,1,3,5,4,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2)))),
  (MF 0 T (LS (SW 1742 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 1743 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 1 1) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 986 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LS (SW 1744 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 1745 1 2 0 0 [0,2,1,3,5,4,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0))),
  (MF 0 T (LS (SW 1746 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 3 2)))),
  (MF 0 T (LS (SW 1747 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 989 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LS (SW 1748 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 1749 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 0 0))) (PL 0 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 992 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LS (SW 1750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (PL 1 1))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))),
  (MF 0 T (LS (SW 1751 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (PL 1 1))) (PL 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 994 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 0 T (LS (SW 1752 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 2)) (PL 1 1)))),
  (MF 0 T (LS (SW 1753 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 996 sl32 = true := rfl

private def st_998 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 1)
private def t793 : ShortTree := (SN (some (HS (SW 1755 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 5 1) (SN (some (HS (SW 1756 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1757 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_998 3 T [F] t793 = true := rfl
private def h795 : HereWit := (DF 2)
private theorem h795_ok : checkHereWit certSigmaS1Tbl st_998 3 [T] h795 = true := rfl
private def h797 : HereWit := (DF 2)
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_998 3 [T,F] h797 = true := rfl
private def h799 : HereWit := (HS (SW 1758 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h799_ok : checkHereWit certSigmaS1Tbl st_998 3 [T,F,F] h799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,F,F] t800 = true := rfl
private def h802 : HereWit := (HS (SW 1759 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h802_ok : checkHereWit certSigmaS1Tbl st_998 3 [T,F,F,T] h802 = true := rfl
private def t803 : ShortTree := (SN (some (HS (SW 1760 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 5 1) (SN (some (HS (SW 1761 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1762 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (HS (SW 1763 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,F,T,F] t803 = true := rfl
private def t804 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1764 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1765 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 5)) (SL (HS (SW 1766 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 5 1))) PF) PF)) PF) PF)
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,F,T,T] t804 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t804
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,F,T] t801 = true := checkShortTree_node_of h802_ok t803_ok t804_ok
private def t798 : ShortTree := SN (some h799) t800 t801
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,F] t798 = true := checkShortTree_node_of h799_ok t800_ok t801_ok
private def t805 : ShortTree := (PL 2 1)
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F,T] t805 = true := rfl
private def t796 : ShortTree := SN (some h797) t798 t805
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,F] t796 = true := checkShortTree_node_of h797_ok t798_ok t805_ok
private def t806 : ShortTree := (PL 2 1)
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T,T] t806 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t806
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_998 3 T [T] t794 = true := checkShortTree_node_of h795_ok t796_ok t806_ok
private def t792 : ShortTree := SN none t793 t794
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_998 3 T [] t792 = true := checkShortTree_node_of rfl t793_ok t794_ok
private theorem st_998_ok : ∃ st mv, certSigmaS1Tbl.get 998 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_998) (mv := MF 3 T (LS (SW 1754 0 3 1 2 [2,0,1,3,5,4,6,8,7])) t792) rfl (checkSigmaMove_freeze_of rfl rfl t792_ok)

private def st_999 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T])] 0)
private def t808 : ShortTree := (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1768 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_999 0 T [F] t808 = true := rfl
private def t809 : ShortTree := (SN (some (HS (SW 1769 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1770 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1))) (PL 0 0)) (PL 0 0))
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_999 0 T [T] t809 = true := rfl
private def t807 : ShortTree := SN none t808 t809
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_999 0 T [] t807 = true := checkShortTree_node_of rfl t808_ok t809_ok
private theorem st_999_ok : ∃ st mv, certSigmaS1Tbl.get 999 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_999) (mv := MF 0 T (LS (SW 1767 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t807) rfl (checkSigmaMove_freeze_of rfl rfl t807_ok)

private def sl33 : List SigmaMove := [
  (MF 0 T (LS (SW 1771 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 1772 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 1000 sl33 = true := rfl

private def st_1002 : SState := (SS [(SF [0] [] [T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 0)
private def t810 : ShortTree := (SN none (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF))) (SN (some (DF 0)) (SN (some (HS (SW 1774 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_1002 0 T [] t810 = true := rfl
private theorem st_1002_ok : ∃ st mv, certSigmaS1Tbl.get 1002 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1002) (mv := MF 0 T (LS (SW 1773 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t810) rfl (checkSigmaMove_freeze_of rfl rfl t810_ok)

private def sl34 : List SigmaMove := [
  (MF 0 T (LS (SW 1775 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 1003 sl34 = true := rfl

private def st_1004 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 0)
private def t811 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 1777 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) (PR 8 0))) PF) (PR 3 2))) (PR 8 0))
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_1004 2 F [] t811 = true := rfl
private theorem st_1004_ok : ∃ st mv, certSigmaS1Tbl.get 1004 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1004) (mv := MF 2 F (LS (SW 1776 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t811) rfl (checkSigmaMove_freeze_of rfl rfl t811_ok)

private def sl35 : List SigmaMove := [
  (MF 0 T (LS (SW 1778 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 1779 2 0 1 0 [8,0,3,1,2,4,7,5,6])) (SN none (SN (some (DF 8)) (PL 3 1) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (PL 8 0) (PL 3 1))) PF) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 3 1) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 1005 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 0 T (LS (SW 1780 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 1781 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 1782 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 1007 sl36 = true := rfl

private def st_1010 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t812 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 1784 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_1010 0 T [] t812 = true := rfl
private theorem st_1010_ok : ∃ st mv, certSigmaS1Tbl.get 1010 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1010) (mv := MF 0 T (LS (SW 1783 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t812) rfl (checkSigmaMove_freeze_of rfl rfl t812_ok)

private def st_1011 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 1)
private def t814 : ShortTree := (SN (some (HS (SW 1012 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PL 5 1) (SN (some (HS (SW 1013 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1014 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [F] t814 = true := rfl
private def h816 : HereWit := (DF 2)
private theorem h816_ok : checkHereWit certSigmaS1Tbl st_1011 3 [T] h816 = true := rfl
private def h818 : HereWit := (DF 2)
private theorem h818_ok : checkHereWit certSigmaS1Tbl st_1011 3 [T,F] h818 = true := rfl
private def h820 : HereWit := (HS (SW 1015 1 2 0 0 [7,5,4,3,8,6,0,1,2]))
private theorem h820_ok : checkHereWit certSigmaS1Tbl st_1011 3 [T,F,F] h820 = true := rfl
private def t821 : ShortTree := PF
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,F,F] t821 = true := rfl
private def h823 : HereWit := (HS (SW 1016 1 2 0 0 [7,5,4,3,8,6,0,1,2]))
private theorem h823_ok : checkHereWit certSigmaS1Tbl st_1011 3 [T,F,F,T] h823 = true := rfl
private def t824 : ShortTree := (SN (some (HS (SW 1017 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PL 5 1) (SN (some (HS (SW 1018 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1019 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (HS (SW 1020 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,F,T,F] t824 = true := rfl
private def t825 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1021 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1022 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 5)) (SL (HS (SW 1023 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PL 5 1))) PF) PF)) PF) PF)
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,F,T,T] t825 = true := rfl
private def t822 : ShortTree := SN (some h823) t824 t825
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,F,T] t822 = true := checkShortTree_node_of h823_ok t824_ok t825_ok
private def t819 : ShortTree := SN (some h820) t821 t822
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,F] t819 = true := checkShortTree_node_of h820_ok t821_ok t822_ok
private def t826 : ShortTree := (PL 2 1)
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F,T] t826 = true := rfl
private def t817 : ShortTree := SN (some h818) t819 t826
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,F] t817 = true := checkShortTree_node_of h818_ok t819_ok t826_ok
private def t827 : ShortTree := (PL 2 1)
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T,T] t827 = true := rfl
private def t815 : ShortTree := SN (some h816) t817 t827
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [T] t815 = true := checkShortTree_node_of h816_ok t817_ok t827_ok
private def t813 : ShortTree := SN none t814 t815
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_1011 3 T [] t813 = true := checkShortTree_node_of rfl t814_ok t815_ok
private theorem st_1011_ok : ∃ st mv, certSigmaS1Tbl.get 1011 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1011) (mv := MF 3 T (LS (SW 1785 0 3 1 2 [2,0,1,6,7,8,3,5,4])) t813) rfl (checkSigmaMove_freeze_of rfl rfl t813_ok)

private def st_1012 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t829 : ShortTree := (PL 8 1)
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [F] t829 = true := rfl
private def h831 : HereWit := (DF 5)
private theorem h831_ok : checkHereWit certSigmaS1Tbl st_1012 2 [T] h831 = true := rfl
private def h833 : HereWit := (DF 5)
private theorem h833_ok : checkHereWit certSigmaS1Tbl st_1012 2 [T,F] h833 = true := rfl
private def h835 : HereWit := (HS (SW 1787 0 1 0 0 [0,5,1,3,2,4,6]))
private theorem h835_ok : checkHereWit certSigmaS1Tbl st_1012 2 [T,F,F] h835 = true := rfl
private def t836 : ShortTree := PF
private theorem t836_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,F,F] t836 = true := rfl
private def h838 : HereWit := (DF 5)
private theorem h838_ok : checkHereWit certSigmaS1Tbl st_1012 2 [T,F,F,T] h838 = true := rfl
private def t839 : ShortTree := (SN (some (DF 5)) (PL 3 1) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t839_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,F,T,F] t839 = true := rfl
private def t840 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 1788 0 1 0 0 [0,5,1,3,2,4,6]))) PF (SN (some (DF 3)) (SL (DF 5)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,F,T,T] t840 = true := rfl
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,F,T] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t834 : ShortTree := SN (some h835) t836 t837
private theorem t834_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,F] t834 = true := checkShortTree_node_of h835_ok t836_ok t837_ok
private def t841 : ShortTree := (PL 5 0)
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F,T] t841 = true := rfl
private def t832 : ShortTree := SN (some h833) t834 t841
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,F] t832 = true := checkShortTree_node_of h833_ok t834_ok t841_ok
private def t842 : ShortTree := (PL 5 0)
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T,T] t842 = true := rfl
private def t830 : ShortTree := SN (some h831) t832 t842
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [T] t830 = true := checkShortTree_node_of h831_ok t832_ok t842_ok
private def t828 : ShortTree := SN none t829 t830
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_1012 2 T [] t828 = true := checkShortTree_node_of rfl t829_ok t830_ok
private theorem st_1012_ok : ∃ st mv, certSigmaS1Tbl.get 1012 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1012) (mv := MF 2 T (LS (SW 1786 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t828) rfl (checkSigmaMove_freeze_of rfl rfl t828_ok)

private def sl37 : List SigmaMove := [
  (MF 0 T (LS (SW 1789 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 1790 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 1013 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 2 T (LS (SW 1791 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (HS (SW 1787 0 1 0 0 [5,0,3,1,2,6,4]))) (PL 3 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (PL 8 1) (PL 3 1))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 3 1) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))),
  (MF 0 T (LS (SW 1792 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 1015 sl38 = true := rfl

private def st_1017 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t843 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 8 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SL (HS (SW 1794 0 1 0 0 [0,5,1,3,2,4,6]))) (PL 3 1))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_1017 2 T [] t843 = true := rfl
private theorem st_1017_ok : ∃ st mv, certSigmaS1Tbl.get 1017 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1017) (mv := MF 2 T (LS (SW 1793 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t843) rfl (checkSigmaMove_freeze_of rfl rfl t843_ok)

private def sl39 : List SigmaMove := [
  (MF 0 T (LS (SW 1795 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 2 T (LS (SW 1796 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (PL 8 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 3 1) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))),
  (MF 0 T (LS (SW 1797 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 2) (PL 0 0)) (PL 0 0))),
  (MF 0 T (LS (SW 1798 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 1018 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 0 T (LS (SW 1799 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 1022 sl40 = true := rfl

private def st_1023 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t844 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 1801 1 2 0 0 [0,2,1,3,5,4,6]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_1023 0 T [] t844 = true := rfl
private theorem st_1023_ok : ∃ st mv, certSigmaS1Tbl.get 1023 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1023) (mv := MF 0 T (LS (SW 1800 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t844) rfl (checkSigmaMove_freeze_of rfl rfl t844_ok)

private def st_1024 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 1)
private def t846 : ShortTree := (SN (some (HS (SW 1025 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PL 4 1) (SN (some (HS (SW 1026 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1027 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1))) PF) PF)))
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [F] t846 = true := rfl
private def h848 : HereWit := (DF 1)
private theorem h848_ok : checkHereWit certSigmaS1Tbl st_1024 2 [T] h848 = true := rfl
private def h850 : HereWit := (DF 1)
private theorem h850_ok : checkHereWit certSigmaS1Tbl st_1024 2 [T,F] h850 = true := rfl
private def h852 : HereWit := (HS (SW 1028 1 0 3 0 [7,4,3,5,6,0,1,2,8]))
private theorem h852_ok : checkHereWit certSigmaS1Tbl st_1024 2 [T,F,F] h852 = true := rfl
private def t853 : ShortTree := PF
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,F,F] t853 = true := rfl
private def h855 : HereWit := (HS (SW 1029 1 0 3 0 [7,4,3,5,6,0,1,2,8]))
private theorem h855_ok : checkHereWit certSigmaS1Tbl st_1024 2 [T,F,F,T] h855 = true := rfl
private def t856 : ShortTree := (SN (some (HS (SW 1030 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PL 4 1) (SN (some (HS (SW 1031 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1032 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (HS (SW 1033 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,F,T,F] t856 = true := rfl
private def t857 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1034 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1035 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 4)) (SL (HS (SW 1036 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PL 4 1))) PF) PF)) PF) PF)
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,F,T,T] t857 = true := rfl
private def t854 : ShortTree := SN (some h855) t856 t857
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,F,T] t854 = true := checkShortTree_node_of h855_ok t856_ok t857_ok
private def t851 : ShortTree := SN (some h852) t853 t854
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,F] t851 = true := checkShortTree_node_of h852_ok t853_ok t854_ok
private def t858 : ShortTree := (PL 1 1)
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F,T] t858 = true := rfl
private def t849 : ShortTree := SN (some h850) t851 t858
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,F] t849 = true := checkShortTree_node_of h850_ok t851_ok t858_ok
private def t859 : ShortTree := (PL 1 1)
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T,T] t859 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t859
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [T] t847 = true := checkShortTree_node_of h848_ok t849_ok t859_ok
private def t845 : ShortTree := SN none t846 t847
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_1024 2 T [] t845 = true := checkShortTree_node_of rfl t846_ok t847_ok
private theorem st_1024_ok : ∃ st mv, certSigmaS1Tbl.get 1024 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1024) (mv := MF 2 T (LS (SW 1802 0 2 1 3 [1,0,2,6,7,8,3,4,5])) t845) rfl (checkSigmaMove_freeze_of rfl rfl t845_ok)

private def st_1025 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T])] 0)
private def t861 : ShortTree := (PL 6 1)
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [F] t861 = true := rfl
private def h863 : HereWit := (DF 4)
private theorem h863_ok : checkHereWit certSigmaS1Tbl st_1025 1 [T] h863 = true := rfl
private def h865 : HereWit := (DF 4)
private theorem h865_ok : checkHereWit certSigmaS1Tbl st_1025 1 [T,F] h865 = true := rfl
private def h867 : HereWit := (HS (SW 1804 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h867_ok : checkHereWit certSigmaS1Tbl st_1025 1 [T,F,F] h867 = true := rfl
private def t868 : ShortTree := PF
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,F,F] t868 = true := rfl
private def h870 : HereWit := (DF 4)
private theorem h870_ok : checkHereWit certSigmaS1Tbl st_1025 1 [T,F,F,T] h870 = true := rfl
private def t871 : ShortTree := (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,F,T,F] t871 = true := rfl
private def t872 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1805 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SL (DF 4)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,F,T,T] t872 = true := rfl
private def t869 : ShortTree := SN (some h870) t871 t872
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,F,T] t869 = true := checkShortTree_node_of h870_ok t871_ok t872_ok
private def t866 : ShortTree := SN (some h867) t868 t869
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,F] t866 = true := checkShortTree_node_of h867_ok t868_ok t869_ok
private def t873 : ShortTree := (PL 4 0)
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F,T] t873 = true := rfl
private def t864 : ShortTree := SN (some h865) t866 t873
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,F] t864 = true := checkShortTree_node_of h865_ok t866_ok t873_ok
private def t874 : ShortTree := (PL 4 0)
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T,T] t874 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t874
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [T] t862 = true := checkShortTree_node_of h863_ok t864_ok t874_ok
private def t860 : ShortTree := SN none t861 t862
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_1025 1 T [] t860 = true := checkShortTree_node_of rfl t861_ok t862_ok
private theorem st_1025_ok : ∃ st mv, certSigmaS1Tbl.get 1025 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1025) (mv := MF 1 T (LS (SW 1803 1 0 2 0 [4,6,5,7,0,2,1,3,8])) t860) rfl (checkSigmaMove_freeze_of rfl rfl t860_ok)

private def sl41 : List SigmaMove := [
  (MF 1 T (LS (SW 1806 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LS (SW 1807 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (PL 4 0) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS1Tbl 1026 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 1 T (LS (SW 1808 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (HS (SW 1804 0 2 0 0 [4,0,2,1,3,5,6]))) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (PL 6 1) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))),
  (MF 1 T (LS (SW 1809 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS1Tbl 1028 sl42 = true := rfl

private def st_1030 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 0)
private def t875 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (HS (SW 1811 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_1030 1 T [] t875 = true := rfl
private theorem st_1030_ok : ∃ st mv, certSigmaS1Tbl.get 1030 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1030) (mv := MF 1 T (LS (SW 1810 1 0 2 0 [4,6,5,7,0,2,1,3,8])) t875) rfl (checkSigmaMove_freeze_of rfl rfl t875_ok)

private def sl43 : List SigmaMove := [
  (MF 1 T (LS (SW 1812 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LS (SW 1813 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (PL 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))),
  (MF 1 T (LS (SW 1814 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LS (SW 1815 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS1Tbl 1031 sl43 = true := rfl

private def sl44 : List SigmaMove := [
  (MF 0 T (LS (SW 1816 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 1 1))) PF) PF))) (PL 1 1)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS1Tbl 1035 sl44 = true := rfl

private def st_1036 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t876 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 1818 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF))) (PL 1 1))) (PL 0 0)) (PL 0 0)))
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_1036 0 T [] t876 = true := rfl
private theorem st_1036_ok : ∃ st mv, certSigmaS1Tbl.get 1036 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1036) (mv := MF 0 T (LS (SW 1817 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t876) rfl (checkSigmaMove_freeze_of rfl rfl t876_ok)

private def st_1037 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 1)
private def t878 : ShortTree := (SN (some (HS (SW 1038 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PL 4 2) (SN (some (HS (SW 1039 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1040 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 2)) (PL 4 2))) PF) PF)))
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [F] t878 = true := rfl
private def h880 : HereWit := (DF 1)
private theorem h880_ok : checkHereWit certSigmaS1Tbl st_1037 2 [T] h880 = true := rfl
private def h882 : HereWit := (DF 1)
private theorem h882_ok : checkHereWit certSigmaS1Tbl st_1037 2 [T,F] h882 = true := rfl
private def h884 : HereWit := (HS (SW 1041 1 0 3 0 [4,3,0,1,2,5,7,6,8]))
private theorem h884_ok : checkHereWit certSigmaS1Tbl st_1037 2 [T,F,F] h884 = true := rfl
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,F,F] t885 = true := rfl
private def h887 : HereWit := (HS (SW 1042 1 0 3 0 [4,3,0,1,2,5,7,6,8]))
private theorem h887_ok : checkHereWit certSigmaS1Tbl st_1037 2 [T,F,F,T] h887 = true := rfl
private def t888 : ShortTree := (SN (some (HS (SW 1043 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PL 4 2) (SN (some (HS (SW 1044 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1045 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (HS (SW 1046 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,F,T,F] t888 = true := rfl
private def t889 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1047 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1048 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 4)) (SL (HS (SW 1049 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PL 4 2))) PF) PF)) PF) PF)
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,F,T,T] t889 = true := rfl
private def t886 : ShortTree := SN (some h887) t888 t889
private theorem t886_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,F,T] t886 = true := checkShortTree_node_of h887_ok t888_ok t889_ok
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,F] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t890 : ShortTree := (PL 1 1)
private theorem t890_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F,T] t890 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t890
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,F] t881 = true := checkShortTree_node_of h882_ok t883_ok t890_ok
private def t891 : ShortTree := (PL 1 1)
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T,T] t891 = true := rfl
private def t879 : ShortTree := SN (some h880) t881 t891
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [T] t879 = true := checkShortTree_node_of h880_ok t881_ok t891_ok
private def t877 : ShortTree := SN none t878 t879
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_1037 2 T [] t877 = true := checkShortTree_node_of rfl t878_ok t879_ok
private theorem st_1037_ok : ∃ st mv, certSigmaS1Tbl.get 1037 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1037) (mv := MF 2 T (LS (SW 1819 0 2 1 3 [1,0,2,3,4,5,6,8,7])) t877) rfl (checkSigmaMove_freeze_of rfl rfl t877_ok)

private def st_1038 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t893 : ShortTree := (PL 3 1)
private theorem t893_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [F] t893 = true := rfl
private def h895 : HereWit := (DF 1)
private theorem h895_ok : checkHereWit certSigmaS1Tbl st_1038 1 [T] h895 = true := rfl
private def h897 : HereWit := (DF 1)
private theorem h897_ok : checkHereWit certSigmaS1Tbl st_1038 1 [T,F] h897 = true := rfl
private def h899 : HereWit := (HS (SW 1821 0 2 0 0 [0,1,3,2,4,6,5]))
private theorem h899_ok : checkHereWit certSigmaS1Tbl st_1038 1 [T,F,F] h899 = true := rfl
private def t900 : ShortTree := PF
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,F,F] t900 = true := rfl
private def h902 : HereWit := (DF 1)
private theorem h902_ok : checkHereWit certSigmaS1Tbl st_1038 1 [T,F,F,T] h902 = true := rfl
private def t903 : ShortTree := (SN (some (DF 1)) (PL 2 2) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,F,T,F] t903 = true := rfl
private def t904 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1822 0 2 0 0 [0,1,3,2,4,6,5]))) PF (SN (some (DF 1)) (SL (DF 1)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t904_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,F,T,T] t904 = true := rfl
private def t901 : ShortTree := SN (some h902) t903 t904
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,F,T] t901 = true := checkShortTree_node_of h902_ok t903_ok t904_ok
private def t898 : ShortTree := SN (some h899) t900 t901
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,F] t898 = true := checkShortTree_node_of h899_ok t900_ok t901_ok
private def t905 : ShortTree := (PL 1 0)
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F,T] t905 = true := rfl
private def t896 : ShortTree := SN (some h897) t898 t905
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,F] t896 = true := checkShortTree_node_of h897_ok t898_ok t905_ok
private def t906 : ShortTree := (PL 1 0)
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T,T] t906 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t906
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [T] t894 = true := checkShortTree_node_of h895_ok t896_ok t906_ok
private def t892 : ShortTree := SN none t893 t894
private theorem t892_ok : checkShortTree certSigmaS1Tbl st_1038 1 T [] t892 = true := checkShortTree_node_of rfl t893_ok t894_ok
private theorem st_1038_ok : ∃ st mv, certSigmaS1Tbl.get 1038 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1038) (mv := MF 1 T (LS (SW 1820 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t892) rfl (checkSigmaMove_freeze_of rfl rfl t892_ok)

private def sl45 : List SigmaMove := [
  (MF 1 T (LS (SW 1823 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))),
  (MF 1 T (LS (SW 1824 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 0) (PL 2 2))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS1Tbl 1039 sl45 = true := rfl

private def sl46 : List SigmaMove := [
  (MF 1 T (LS (SW 1825 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (HS (SW 1821 0 2 0 0 [1,0,2,3,4,5,6]))) (PL 2 2) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (PL 3 1) (PL 2 2))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))),
  (MF 1 T (LS (SW 1826 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS1Tbl 1041 sl46 = true := rfl

private def st_1043 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 0)
private def t907 : ShortTree := (SN none (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (HS (SW 1828 0 2 0 0 [0,1,3,2,4,6,5]))) (PL 2 2))) PF) PF)) PF) PF))) (PL 1 0)) (PL 1 0)))
private theorem t907_ok : checkShortTree certSigmaS1Tbl st_1043 1 T [] t907 = true := rfl
private theorem st_1043_ok : ∃ st mv, certSigmaS1Tbl.get 1043 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1043) (mv := MF 1 T (LS (SW 1827 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t907) rfl (checkSigmaMove_freeze_of rfl rfl t907_ok)

private def sl47 : List SigmaMove := [
  (MF 1 T (LS (SW 1829 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))),
  (MF 1 T (LS (SW 1830 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (PL 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))),
  (MF 1 T (LS (SW 1831 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))),
  (MF 1 T (LS (SW 1832 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS1Tbl 1044 sl47 = true := rfl

theorem sigmaS1P10_ok :
    ∀ i, 879 ≤ i → i < 1048 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 947
  · 
    by_cases h1 : i < 913
    · 
      by_cases h2 : i < 896
      · 
        by_cases h3 : i < 887
        · 
          by_cases h4 : i < 883
          · 
            by_cases h5 : i < 881
            · 
              by_cases h6 : i < 880
              · exact (by omega : 879 = i) ▸ st_879_ok
              · exact (by omega : 880 = i) ▸ st_880_ok
            · 
              by_cases h7 : i < 882
              · exact (by omega : 881 = i) ▸ st_881_ok
              · exact (by omega : 882 = i) ▸ st_882_ok
          · 
            by_cases h8 : i < 885
            · 
              by_cases h9 : i < 884
              · exact (by omega : 883 = i) ▸ st_883_ok
              · exact (by omega : 884 = i) ▸ st_884_ok
            · 
              by_cases h10 : i < 886
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 886; omega)
              · exact (by omega : 886 = i) ▸ st_886_ok
        · 
          by_cases h11 : i < 891
          · 
            by_cases h12 : i < 889
            · 
              by_cases h13 : i < 888
              · exact (by omega : 887 = i) ▸ st_887_ok
              · exact (by omega : 888 = i) ▸ st_888_ok
            · 
              by_cases h14 : i < 890
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 890; omega)
              · exact (by omega : 890 = i) ▸ st_890_ok
          · 
            by_cases h15 : i < 893
            · 
              by_cases h16 : i < 892
              · exact (by omega : 891 = i) ▸ st_891_ok
              · exact (by omega : 892 = i) ▸ st_892_ok
            · 
              by_cases h17 : i < 894
              · exact (by omega : 893 = i) ▸ st_893_ok
              · 
                by_cases h18 : i < 895
                · exact (by omega : 894 = i) ▸ st_894_ok
                · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 896; omega)
      · 
        by_cases h19 : i < 904
        · 
          by_cases h20 : i < 900
          · 
            by_cases h21 : i < 898
            · 
              by_cases h22 : i < 897
              · exact (by omega : 896 = i) ▸ st_896_ok
              · exact (by omega : 897 = i) ▸ st_897_ok
            · 
              by_cases h23 : i < 899
              · exact (by omega : 898 = i) ▸ st_898_ok
              · exact (by omega : 899 = i) ▸ st_899_ok
          · 
            by_cases h24 : i < 902
            · 
              by_cases h25 : i < 901
              · exact (by omega : 900 = i) ▸ st_900_ok
              · exact (by omega : 901 = i) ▸ st_901_ok
            · 
              by_cases h26 : i < 903
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 903; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 904; omega)
        · 
          by_cases h27 : i < 908
          · 
            by_cases h28 : i < 906
            · 
              by_cases h29 : i < 905
              · exact (by omega : 904 = i) ▸ st_904_ok
              · exact (by omega : 905 = i) ▸ st_905_ok
            · 
              by_cases h30 : i < 907
              · exact (by omega : 906 = i) ▸ st_906_ok
              · exact (by omega : 907 = i) ▸ st_907_ok
          · 
            by_cases h31 : i < 910
            · 
              by_cases h32 : i < 909
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 909; omega)
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 910; omega)
            · 
              by_cases h33 : i < 911
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 911; omega)
              · 
                by_cases h34 : i < 912
                · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 912; omega)
                · exact (by omega : 912 = i) ▸ st_912_ok
    · 
      by_cases h35 : i < 930
      · 
        by_cases h36 : i < 921
        · 
          by_cases h37 : i < 917
          · 
            by_cases h38 : i < 915
            · 
              by_cases h39 : i < 914
              · exact (by omega : 913 = i) ▸ st_913_ok
              · exact (by omega : 914 = i) ▸ st_914_ok
            · 
              by_cases h40 : i < 916
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 916; omega)
              · exact (by omega : 916 = i) ▸ st_916_ok
          · 
            by_cases h41 : i < 919
            · 
              by_cases h42 : i < 918
              · exact (by omega : 917 = i) ▸ st_917_ok
              · exact (by omega : 918 = i) ▸ st_918_ok
            · 
              by_cases h43 : i < 920
              · exact (by omega : 919 = i) ▸ st_919_ok
              · exact (by omega : 920 = i) ▸ st_920_ok
        · 
          by_cases h44 : i < 925
          · 
            by_cases h45 : i < 923
            · 
              by_cases h46 : i < 922
              · exact (by omega : 921 = i) ▸ st_921_ok
              · exact (by omega : 922 = i) ▸ st_922_ok
            · 
              by_cases h47 : i < 924
              · exact (by omega : 923 = i) ▸ st_923_ok
              · exact (by omega : 924 = i) ▸ st_924_ok
          · 
            by_cases h48 : i < 927
            · 
              by_cases h49 : i < 926
              · exact (by omega : 925 = i) ▸ st_925_ok
              · exact (by omega : 926 = i) ▸ st_926_ok
            · 
              by_cases h50 : i < 928
              · exact (by omega : 927 = i) ▸ st_927_ok
              · 
                by_cases h51 : i < 929
                · exact (by omega : 928 = i) ▸ st_928_ok
                · exact (by omega : 929 = i) ▸ st_929_ok
      · 
        by_cases h52 : i < 938
        · 
          by_cases h53 : i < 934
          · 
            by_cases h54 : i < 932
            · 
              by_cases h55 : i < 931
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 931; omega)
              · exact (by omega : 931 = i) ▸ st_931_ok
            · 
              by_cases h56 : i < 933
              · exact (by omega : 932 = i) ▸ st_932_ok
              · exact (by omega : 933 = i) ▸ st_933_ok
          · 
            by_cases h57 : i < 936
            · 
              by_cases h58 : i < 935
              · exact (by omega : 934 = i) ▸ st_934_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 936; omega)
            · 
              by_cases h59 : i < 937
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 937; omega)
              · exact (by omega : 937 = i) ▸ st_937_ok
        · 
          by_cases h60 : i < 942
          · 
            by_cases h61 : i < 940
            · 
              by_cases h62 : i < 939
              · exact (by omega : 938 = i) ▸ st_938_ok
              · exact (by omega : 939 = i) ▸ st_939_ok
            · 
              by_cases h63 : i < 941
              · exact (by omega : 940 = i) ▸ st_940_ok
              · exact (by omega : 941 = i) ▸ st_941_ok
          · 
            by_cases h64 : i < 944
            · 
              by_cases h65 : i < 943
              · exact (by omega : 942 = i) ▸ st_942_ok
              · exact (by omega : 943 = i) ▸ st_943_ok
            · 
              by_cases h66 : i < 945
              · exact (by omega : 944 = i) ▸ st_944_ok
              · 
                by_cases h67 : i < 946
                · exact (by omega : 945 = i) ▸ st_945_ok
                · exact (by omega : 946 = i) ▸ st_946_ok
  · 
    by_cases h68 : i < 992
    · 
      by_cases h69 : i < 964
      · 
        by_cases h70 : i < 955
        · 
          by_cases h71 : i < 951
          · 
            by_cases h72 : i < 949
            · 
              by_cases h73 : i < 948
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 948; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 949; omega)
            · 
              by_cases h74 : i < 950
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 950; omega)
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 951; omega)
          · 
            by_cases h75 : i < 953
            · 
              by_cases h76 : i < 952
              · exact (by omega : 951 = i) ▸ st_951_ok
              · exact (by omega : 952 = i) ▸ st_952_ok
            · 
              by_cases h77 : i < 954
              · exact (by omega : 953 = i) ▸ st_953_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 955; omega)
        · 
          by_cases h78 : i < 959
          · 
            by_cases h79 : i < 957
            · 
              by_cases h80 : i < 956
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 956; omega)
              · exact (by omega : 956 = i) ▸ st_956_ok
            · 
              by_cases h81 : i < 958
              · exact (by omega : 957 = i) ▸ st_957_ok
              · exact (by omega : 958 = i) ▸ st_958_ok
          · 
            by_cases h82 : i < 961
            · 
              by_cases h83 : i < 960
              · exact (by omega : 959 = i) ▸ st_959_ok
              · exact (by omega : 960 = i) ▸ st_960_ok
            · 
              by_cases h84 : i < 962
              · exact (by omega : 961 = i) ▸ st_961_ok
              · 
                by_cases h85 : i < 963
                · exact (by omega : 962 = i) ▸ st_962_ok
                · exact (by omega : 963 = i) ▸ st_963_ok
      · 
        by_cases h86 : i < 976
        · 
          by_cases h87 : i < 968
          · 
            by_cases h88 : i < 966
            · 
              by_cases h89 : i < 965
              · exact (by omega : 964 = i) ▸ st_964_ok
              · exact (by omega : 965 = i) ▸ st_965_ok
            · 
              by_cases h90 : i < 967
              · exact (by omega : 966 = i) ▸ st_966_ok
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 968; omega)
          · 
            by_cases h91 : i < 970
            · 
              by_cases h92 : i < 969
              · exact (by omega : 968 = i) ▸ st_968_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 970; omega)
            · 
              by_cases h93 : i < 973
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 973; omega)
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 976; omega)
        · 
          by_cases h94 : i < 983
          · 
            by_cases h95 : i < 980
            · 
              by_cases h96 : i < 978
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 978; omega)
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 980; omega)
            · 
              by_cases h97 : i < 982
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 982; omega)
              · exact (by omega : 982 = i) ▸ st_982_ok
          · 
            by_cases h98 : i < 985
            · 
              by_cases h99 : i < 984
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 984; omega)
              · exact (by omega : 984 = i) ▸ st_984_ok
            · 
              by_cases h100 : i < 986
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 986; omega)
              · 
                by_cases h101 : i < 989
                · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 989; omega)
                · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 992; omega)
    · 
      by_cases h102 : i < 1018
      · 
        by_cases h103 : i < 1004
        · 
          by_cases h104 : i < 999
          · 
            by_cases h105 : i < 996
            · 
              by_cases h106 : i < 994
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 994; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 996; omega)
            · 
              by_cases h107 : i < 998
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 998; omega)
              · exact (by omega : 998 = i) ▸ st_998_ok
          · 
            by_cases h108 : i < 1002
            · 
              by_cases h109 : i < 1000
              · exact (by omega : 999 = i) ▸ st_999_ok
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1002; omega)
            · 
              by_cases h110 : i < 1003
              · exact (by omega : 1002 = i) ▸ st_1002_ok
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1004; omega)
        · 
          by_cases h111 : i < 1011
          · 
            by_cases h112 : i < 1007
            · 
              by_cases h113 : i < 1005
              · exact (by omega : 1004 = i) ▸ st_1004_ok
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1007; omega)
            · 
              by_cases h114 : i < 1010
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1010; omega)
              · exact (by omega : 1010 = i) ▸ st_1010_ok
          · 
            by_cases h115 : i < 1013
            · 
              by_cases h116 : i < 1012
              · exact (by omega : 1011 = i) ▸ st_1011_ok
              · exact (by omega : 1012 = i) ▸ st_1012_ok
            · 
              by_cases h117 : i < 1015
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1015; omega)
              · 
                by_cases h118 : i < 1017
                · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 1017; omega)
                · exact (by omega : 1017 = i) ▸ st_1017_ok
      · 
        by_cases h119 : i < 1031
        · 
          by_cases h120 : i < 1025
          · 
            by_cases h121 : i < 1023
            · 
              by_cases h122 : i < 1022
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 1022; omega)
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 1023; omega)
            · 
              by_cases h123 : i < 1024
              · exact (by omega : 1023 = i) ▸ st_1023_ok
              · exact (by omega : 1024 = i) ▸ st_1024_ok
          · 
            by_cases h124 : i < 1028
            · 
              by_cases h125 : i < 1026
              · exact (by omega : 1025 = i) ▸ st_1025_ok
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 1028; omega)
            · 
              by_cases h126 : i < 1030
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 1030; omega)
              · exact (by omega : 1030 = i) ▸ st_1030_ok
        · 
          by_cases h127 : i < 1038
          · 
            by_cases h128 : i < 1036
            · 
              by_cases h129 : i < 1035
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 1035; omega)
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 1036; omega)
            · 
              by_cases h130 : i < 1037
              · exact (by omega : 1036 = i) ▸ st_1036_ok
              · exact (by omega : 1037 = i) ▸ st_1037_ok
          · 
            by_cases h131 : i < 1041
            · 
              by_cases h132 : i < 1039
              · exact (by omega : 1038 = i) ▸ st_1038_ok
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 1041; omega)
            · 
              by_cases h133 : i < 1043
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 1043; omega)
              · 
                by_cases h134 : i < 1044
                · exact (by omega : 1043 = i) ▸ st_1043_ok
                · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 1048; omega)

end SigmaS1P10

end XYXAvoid
