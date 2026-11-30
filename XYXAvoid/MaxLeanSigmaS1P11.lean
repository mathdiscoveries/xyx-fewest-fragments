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
# Pure-Kernel `W_sigma` Verification Part 11 for `S1` (states 1048..1153)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P11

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

private def st_1048 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def t0 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1834 1 2 0 0 [0,1,2,3,4,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1048 0 F [] t0 = true := rfl
private theorem st_1048_ok : ∃ st mv, certSigmaS1Tbl.get 1048 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1048) (mv := MF 0 F (LS (SW 1833 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1049 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 0)
private def t1 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (HS (SW 1828 0 2 0 0 [1,0,2,3,4,5,6]))) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) PF)) PF) PF)) PF))) PF) (PR 1 0))) (PR 1 0))
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1049 1 F [] t1 = true := rfl
private theorem st_1049_ok : ∃ st mv, certSigmaS1Tbl.get 1049 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1049) (mv := MF 1 F (LS (SW 1835 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def st_1050 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 1)
private def h4 : HereWit := (HS (SW 1051 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F] h4 = true := rfl
private def h6 : HereWit := (HS (SW 1052 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h6_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F] h6 = true := rfl
private def t7 : ShortTree := PF
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,F] t7 = true := rfl
private def h9 : HereWit := (HS (SW 1053 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h9_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F,T] h9 = true := rfl
private def h11 : HereWit := (HS (SW 1054 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F,T,F] h11 = true := rfl
private def h13 : HereWit := (HS (SW 1055 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h13_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F,T,F,F] h13 = true := rfl
private def t14 : ShortTree := PF
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,F,F] t14 = true := rfl
private def h16 : HereWit := (HS (SW 1056 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F,T,F,F,T] h16 = true := rfl
private def t17 : ShortTree := (SN (some (HS (SW 1057 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1058 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1059 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 1060 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)))
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,F,T,F] t17 = true := rfl
private def t18 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1061 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1062 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,F,T,T] t18 = true := rfl
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,F,T] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t12 : ShortTree := SN (some h13) t14 t15
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,F] t12 = true := checkShortTree_node_of h13_ok t14_ok t15_ok
private def h20 : HereWit := (HS (SW 1063 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,F,T,F,T] h20 = true := rfl
private def t21 : ShortTree := PF
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,T,F] t21 = true := rfl
private def t22 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1064 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1065 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 1066 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1067 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1068 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF))) PF) PF)
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,T,T] t22 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t10 : ShortTree := SN (some h11) t12 t19
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t19_ok
private def t23 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1069 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1070 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1071 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 1072 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 1073 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T,T] t23 = true := rfl
private def t8 : ShortTree := SN (some h9) t10 t23
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F,T] t8 = true := checkShortTree_node_of h9_ok t10_ok t23_ok
private def t5 : ShortTree := SN (some h6) t7 t8
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,F] t5 = true := checkShortTree_node_of h6_ok t7_ok t8_ok
private def h25 : HereWit := (HS (SW 1074 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,T] h25 = true := rfl
private def t26 : ShortTree := (PL 0 1)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,F] t26 = true := rfl
private def h28 : HereWit := (DF 0)
private theorem h28_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,T,T] h28 = true := rfl
private def h30 : HereWit := (DF 0)
private theorem h30_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,T,T,F] h30 = true := rfl
private def h32 : HereWit := (HS (SW 1075 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,T,T,F,F] h32 = true := rfl
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,F,F] t33 = true := rfl
private def h35 : HereWit := (HS (SW 1076 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_1050 1 [F,T,T,F,F,T] h35 = true := rfl
private def t36 : ShortTree := (SN (some (HS (SW 1077 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (HS (SW 1078 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1079 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 1080 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)))
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,F,T,F] t36 = true := rfl
private def t37 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1081 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1082 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,F,T,T] t37 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,F,T] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F,T] t38 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t38
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t38_ok
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T,T] t39 = true := rfl
private def t27 : ShortTree := SN (some h28) t29 t39
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T,T] t27 = true := checkShortTree_node_of h28_ok t29_ok t39_ok
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t3 : ShortTree := SN (some h4) t5 t24
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [F] t3 = true := checkShortTree_node_of h4_ok t5_ok t24_ok
private def h41 : HereWit := (DF 0)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T] h41 = true := rfl
private def h43 : HereWit := (DF 0)
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T,F] h43 = true := rfl
private def h45 : HereWit := (HS (SW 1083 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h45_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T,F,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,F] t46 = true := rfl
private def h48 : HereWit := (HS (SW 1084 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T,F,F,T] h48 = true := rfl
private def h50 : HereWit := (HS (SW 1085 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T,F,F,T,F] h50 = true := rfl
private def h52 : HereWit := (HS (SW 1086 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_1050 1 [T,F,F,T,F,F] h52 = true := rfl
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,F,F,F] t53 = true := rfl
private def t54 : ShortTree := (SN (some (HS (SW 1087 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 1088 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1089 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1090 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1091 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,F,F,T] t54 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,F,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t55 : ShortTree := (SN (some (HS (SW 1092 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1093 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1094 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,F,T] t55 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t55
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t55_ok
private def t56 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1095 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1096 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1097 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 1098 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T,T] t56 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t56
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t56_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t57 : ShortTree := (PL 0 1)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F,T] t57 = true := rfl
private def t42 : ShortTree := SN (some h43) t44 t57
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t57_ok
private def t58 : ShortTree := (PL 0 1)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T,T] t58 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t58
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [T] t40 = true := checkShortTree_node_of h41_ok t42_ok t58_ok
private def t2 : ShortTree := SN none t3 t40
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_1050 1 T [] t2 = true := checkShortTree_node_of rfl t3_ok t40_ok
private theorem st_1050_ok : ∃ st mv, certSigmaS1Tbl.get 1050 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1050) (mv := MF 1 T (LS (SW 1836 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t2) rfl (checkSigmaMove_freeze_of rfl rfl t2_ok)

private def st_1051 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T])] 0)
private def t60 : ShortTree := (PL 1 1)
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [F] t60 = true := rfl
private def h62 : HereWit := (DF 0)
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_1051 0 [T] h62 = true := rfl
private def h64 : HereWit := (DF 0)
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_1051 0 [T,F] h64 = true := rfl
private def h66 : HereWit := (HS (SW 1838 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_1051 0 [T,F,F] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,F,F] t67 = true := rfl
private def h69 : HereWit := (DF 0)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_1051 0 [T,F,F,T] h69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,F,T,F] t70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1839 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,F,T,T] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,F,T] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t72 : ShortTree := (PL 0 0)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F,T] t72 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t72
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t72_ok
private def t73 : ShortTree := (PL 0 0)
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T,T] t73 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t73
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [T] t61 = true := checkShortTree_node_of h62_ok t63_ok t73_ok
private def t59 : ShortTree := SN none t60 t61
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1051 0 T [] t59 = true := checkShortTree_node_of rfl t60_ok t61_ok
private theorem st_1051_ok : ∃ st mv, certSigmaS1Tbl.get 1051 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1051) (mv := MF 0 T (LS (SW 1837 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t59) rfl (checkSigmaMove_freeze_of rfl rfl t59_ok)

private def st_1052 : SState := (SS [(SF [0] [] [F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T] [T,F,F,T])] 0)
private def h76 : HereWit := (DF 0)
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_1052 0 [F] h76 = true := rfl
private def h78 : HereWit := (DF 0)
private theorem h78_ok : checkHereWit certSigmaS1Tbl st_1052 0 [F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,F,F] t79 = true := rfl
private def h81 : HereWit := (HS (SW 1841 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_1052 0 [T,F,F] h81 = true := rfl
private def t82 : ShortTree := (PR 0 0)
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,T,F,F] t82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1842 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,T,F,F] t83 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,F,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t84 : ShortTree := (PR 0 0)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,F] t84 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t84
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F] t75 = true := checkShortTree_node_of h76_ok t77_ok t84_ok
private def h86 : HereWit := (DF 0)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1052 0 [T] h86 = true := rfl
private def h88 : HereWit := (HS (SW 1843 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_1052 0 [F,T] h88 = true := rfl
private def h90 : HereWit := (HS (SW 1844 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_1052 0 [F,F,T] h90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,F,F,T] t91 = true := rfl
private def h93 : HereWit := (DF 0)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_1052 0 [T,F,F,T] h93 = true := rfl
private def t94 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,T,F,F,T] t94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1845 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)) PF)
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,T,F,F,T] t95 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,F,F,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,F,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t96 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF))) PF) PF)
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,F,T] t96 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t96
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [F,T] t87 = true := checkShortTree_node_of h88_ok t89_ok t96_ok
private def t97 : ShortTree := (PR 0 0)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T,T] t97 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t97
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [T] t85 = true := checkShortTree_node_of h86_ok t87_ok t97_ok
private def t74 : ShortTree := SN none t75 t85
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_1052 0 F [] t74 = true := checkShortTree_node_of rfl t75_ok t85_ok
private theorem st_1052_ok : ∃ st mv, certSigmaS1Tbl.get 1052 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1052) (mv := MF 0 F (LS (SW 1840 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t74) rfl (checkSigmaMove_freeze_of rfl rfl t74_ok)

private def st_1053 : SState := (SS [(SF [0] [] [F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T] [T,F,F,T,T])] 0)
private def h100 : HereWit := (DF 0)
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_1053 0 [F] h100 = true := rfl
private def h102 : HereWit := (HS (SW 1844 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_1053 0 [F,F] h102 = true := rfl
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [F,F,F] t103 = true := rfl
private def t104 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [F,F,T] t104 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [F,F] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t105 : ShortTree := (PL 0 0)
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [F,T] t105 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t105
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [F] t99 = true := checkShortTree_node_of h100_ok t101_ok t105_ok
private def t106 : ShortTree := (PL 0 0)
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [T] t106 = true := rfl
private def t98 : ShortTree := SN none t99 t106
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1053 0 T [] t98 = true := checkShortTree_node_of rfl t99_ok t106_ok
private theorem st_1053_ok : ∃ st mv, certSigmaS1Tbl.get 1053 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1053) (mv := MF 0 T (LS (SW 1846 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t98) rfl (checkSigmaMove_freeze_of rfl rfl t98_ok)

private def st_1054 : SState := (SS [(SF [0] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T] [T,F,F,T,F,T])] 0)
private def t108 : ShortTree := (PL 0 0)
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [F] t108 = true := rfl
private def h110 : HereWit := (DF 0)
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_1054 0 [T] h110 = true := rfl
private def h112 : HereWit := (DF 0)
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_1054 0 [T,F] h112 = true := rfl
private def h114 : HereWit := (DF 0)
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_1054 0 [T,F,F] h114 = true := rfl
private def t115 : ShortTree := PF
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,F,F] t115 = true := rfl
private def h117 : HereWit := (DF 0)
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_1054 0 [T,F,F,T] h117 = true := rfl
private def t118 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,F,T,F] t118 = true := rfl
private def t119 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1848 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,F,T,T] t119 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t120 : ShortTree := (PL 0 0)
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F,T] t120 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t120
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t120_ok
private def t121 : ShortTree := (PL 0 0)
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T,T] t121 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t121
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [T] t109 = true := checkShortTree_node_of h110_ok t111_ok t121_ok
private def t107 : ShortTree := SN none t108 t109
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_1054 0 T [] t107 = true := checkShortTree_node_of rfl t108_ok t109_ok
private theorem st_1054_ok : ∃ st mv, certSigmaS1Tbl.get 1054 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1054) (mv := MF 0 T (LS (SW 1847 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t107) rfl (checkSigmaMove_freeze_of rfl rfl t107_ok)

private def st_1055 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T])] 0)
private def t123 : ShortTree := (PR 0 0)
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [F] t123 = true := rfl
private def h125 : HereWit := (DF 0)
private theorem h125_ok : checkHereWit certSigmaS1Tbl st_1055 0 [T] h125 = true := rfl
private def h127 : HereWit := (DF 0)
private theorem h127_ok : checkHereWit certSigmaS1Tbl st_1055 0 [F,T] h127 = true := rfl
private def h129 : HereWit := (DF 0)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_1055 0 [F,F,T] h129 = true := rfl
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [F,F,F,T] t130 = true := rfl
private def h132 : HereWit := (DF 0)
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_1055 0 [T,F,F,T] h132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [F,T,F,F,T] t133 = true := rfl
private def t134 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1850 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1851 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) PF)) PF)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [T,T,F,F,T] t134 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [T,F,F,T] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [F,F,T] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t135 : ShortTree := (PR 0 0)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [T,F,T] t135 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t135
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [F,T] t126 = true := checkShortTree_node_of h127_ok t128_ok t135_ok
private def t136 : ShortTree := (PR 0 0)
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [T,T] t136 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t136
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [T] t124 = true := checkShortTree_node_of h125_ok t126_ok t136_ok
private def t122 : ShortTree := SN none t123 t124
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_1055 0 F [] t122 = true := checkShortTree_node_of rfl t123_ok t124_ok
private theorem st_1055_ok : ∃ st mv, certSigmaS1Tbl.get 1055 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1055) (mv := MF 0 F (LS (SW 1849 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t122) rfl (checkSigmaMove_freeze_of rfl rfl t122_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 1852 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1056 sl0 = true := rfl

private def st_1057 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T])] 0)
private def t138 : ShortTree := (PL 0 0)
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [F] t138 = true := rfl
private def h140 : HereWit := (DF 0)
private theorem h140_ok : checkHereWit certSigmaS1Tbl st_1057 0 [T] h140 = true := rfl
private def h142 : HereWit := (DF 0)
private theorem h142_ok : checkHereWit certSigmaS1Tbl st_1057 0 [T,F] h142 = true := rfl
private def h144 : HereWit := (DF 0)
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_1057 0 [T,F,F] h144 = true := rfl
private def t145 : ShortTree := PF
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,F,F] t145 = true := rfl
private def h147 : HereWit := (DF 0)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_1057 0 [T,F,F,T] h147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1854 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,F,T,F] t148 = true := rfl
private def t149 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,F,T,T] t149 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,F] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t150 : ShortTree := (PL 0 0)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F,T] t150 = true := rfl
private def t141 : ShortTree := SN (some h142) t143 t150
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t150_ok
private def t151 : ShortTree := (PL 0 0)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T,T] t151 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t151
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [T] t139 = true := checkShortTree_node_of h140_ok t141_ok t151_ok
private def t137 : ShortTree := SN none t138 t139
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1057 0 T [] t137 = true := checkShortTree_node_of rfl t138_ok t139_ok
private theorem st_1057_ok : ∃ st mv, certSigmaS1Tbl.get 1057 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1057) (mv := MF 0 T (LS (SW 1853 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def st_1058 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T])] 0)
private def t153 : ShortTree := (PR 0 0)
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [F] t153 = true := rfl
private def h155 : HereWit := (DF 0)
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_1058 0 [T] h155 = true := rfl
private def h157 : HereWit := (DF 0)
private theorem h157_ok : checkHereWit certSigmaS1Tbl st_1058 0 [F,T] h157 = true := rfl
private def h159 : HereWit := (DF 0)
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_1058 0 [F,F,T] h159 = true := rfl
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [F,F,F,T] t160 = true := rfl
private def h162 : HereWit := (DF 0)
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1058 0 [T,F,F,T] h162 = true := rfl
private def t163 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [F,T,F,F,T] t163 = true := rfl
private def t164 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1856 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [T,T,F,F,T] t164 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [T,F,F,T] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t158 : ShortTree := SN (some h159) t160 t161
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [F,F,T] t158 = true := checkShortTree_node_of h159_ok t160_ok t161_ok
private def t165 : ShortTree := (PR 0 0)
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [T,F,T] t165 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t165
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [F,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t165_ok
private def t166 : ShortTree := (PR 0 0)
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [T,T] t166 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t166
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [T] t154 = true := checkShortTree_node_of h155_ok t156_ok t166_ok
private def t152 : ShortTree := SN none t153 t154
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1058 0 F [] t152 = true := checkShortTree_node_of rfl t153_ok t154_ok
private theorem st_1058_ok : ∃ st mv, certSigmaS1Tbl.get 1058 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1058) (mv := MF 0 F (LS (SW 1855 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t152) rfl (checkSigmaMove_freeze_of rfl rfl t152_ok)

private def st_1059 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def t168 : ShortTree := (PR 0 0)
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [F] t168 = true := rfl
private def h170 : HereWit := (DF 0)
private theorem h170_ok : checkHereWit certSigmaS1Tbl st_1059 0 [T] h170 = true := rfl
private def h172 : HereWit := (DF 0)
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_1059 0 [F,T] h172 = true := rfl
private def h174 : HereWit := (DF 0)
private theorem h174_ok : checkHereWit certSigmaS1Tbl st_1059 0 [F,F,T] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [F,F,F,T] t175 = true := rfl
private def h177 : HereWit := (DF 0)
private theorem h177_ok : checkHereWit certSigmaS1Tbl st_1059 0 [T,F,F,T] h177 = true := rfl
private def t178 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [F,T,F,F,T] t178 = true := rfl
private def t179 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1858 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [T,T,F,F,T] t179 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [F,F,T] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t180 : ShortTree := (PR 0 0)
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [T,F,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [F,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def t181 : ShortTree := (PR 0 0)
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [T,T] t181 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t181
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [T] t169 = true := checkShortTree_node_of h170_ok t171_ok t181_ok
private def t167 : ShortTree := SN none t168 t169
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1059 0 F [] t167 = true := checkShortTree_node_of rfl t168_ok t169_ok
private theorem st_1059_ok : ∃ st mv, certSigmaS1Tbl.get 1059 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1059) (mv := MF 0 F (LS (SW 1857 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t167) rfl (checkSigmaMove_freeze_of rfl rfl t167_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 1859 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1060 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1860 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1061 sl2 = true := rfl

private def st_1062 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def t182 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1862 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1062 0 T [] t182 = true := rfl
private theorem st_1062_ok : ∃ st mv, certSigmaS1Tbl.get 1062 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1062) (mv := MF 0 T (LS (SW 1861 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t182) rfl (checkSigmaMove_freeze_of rfl rfl t182_ok)

private def st_1063 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T])] 0)
private def h185 : HereWit := (DF 0)
private theorem h185_ok : checkHereWit certSigmaS1Tbl st_1063 0 [F] h185 = true := rfl
private def h187 : HereWit := (DF 0)
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_1063 0 [F,F] h187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,F,F] t188 = true := rfl
private def h190 : HereWit := (DF 0)
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_1063 0 [F,F,T] h190 = true := rfl
private def t191 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1864 1 2 0 0 [2,0,4,3,5,6,1]))) PF) PF))) PF) PF)))
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,F,T,F] t191 = true := rfl
private def t192 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1865 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1866 1 2 0 0 [2,0,4,3,5,6,1])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,F,T,T] t192 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t193 : ShortTree := (PL 0 0)
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F,T] t193 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t193
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [F] t184 = true := checkShortTree_node_of h185_ok t186_ok t193_ok
private def t194 : ShortTree := (PL 0 0)
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [T] t194 = true := rfl
private def t183 : ShortTree := SN none t184 t194
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1063 0 T [] t183 = true := checkShortTree_node_of rfl t184_ok t194_ok
private theorem st_1063_ok : ∃ st mv, certSigmaS1Tbl.get 1063 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1063) (mv := MF 0 T (LS (SW 1863 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t183) rfl (checkSigmaMove_freeze_of rfl rfl t183_ok)

private def st_1064 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 0)
private def t196 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1868 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF) PF)))
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [F] t196 = true := rfl
private def h198 : HereWit := (DF 0)
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1064 0 [T] h198 = true := rfl
private def h200 : HereWit := (DF 0)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1064 0 [T,F] h200 = true := rfl
private def h202 : HereWit := (HS (SW 1869 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_1064 0 [T,F,F] h202 = true := rfl
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,F,F,F] t203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1870 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,F,F,T] t204 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,F,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t205 : ShortTree := (PL 0 0)
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,F,T] t205 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t205
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t205_ok
private def t206 : ShortTree := (PL 0 0)
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T,T] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [T] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t195 : ShortTree := SN none t196 t197
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1064 0 T [] t195 = true := checkShortTree_node_of rfl t196_ok t197_ok
private theorem st_1064_ok : ∃ st mv, certSigmaS1Tbl.get 1064 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1064) (mv := MF 0 T (LS (SW 1867 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t195) rfl (checkSigmaMove_freeze_of rfl rfl t195_ok)

private def st_1065 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T])] 0)
private def h209 : HereWit := (DF 0)
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_1065 0 [F] h209 = true := rfl
private def h211 : HereWit := (HS (SW 1845 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_1065 0 [F,F] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,F,F] t212 = true := rfl
private def h214 : HereWit := (DF 0)
private theorem h214_ok : checkHereWit certSigmaS1Tbl st_1065 0 [F,F,T] h214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1856 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,F,T,F] t215 = true := rfl
private def t216 : ShortTree := (PL 0 0)
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,F,T,T] t216 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,F,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t217 : ShortTree := (PL 0 0)
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F,T] t217 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t217
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [F] t208 = true := checkShortTree_node_of h209_ok t210_ok t217_ok
private def t218 : ShortTree := (PL 0 0)
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [T] t218 = true := rfl
private def t207 : ShortTree := SN none t208 t218
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1065 0 T [] t207 = true := checkShortTree_node_of rfl t208_ok t218_ok
private theorem st_1065_ok : ∃ st mv, certSigmaS1Tbl.get 1065 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1065) (mv := MF 0 T (LS (SW 1871 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t207) rfl (checkSigmaMove_freeze_of rfl rfl t207_ok)

private def st_1066 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 0)
private def t219 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1873 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1066 0 T [] t219 = true := rfl
private theorem st_1066_ok : ∃ st mv, certSigmaS1Tbl.get 1066 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1066) (mv := MF 0 T (LS (SW 1872 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t219) rfl (checkSigmaMove_freeze_of rfl rfl t219_ok)

private def st_1067 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T])] 0)
private def t220 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1875 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1067 0 T [] t220 = true := rfl
private theorem st_1067_ok : ∃ st mv, certSigmaS1Tbl.get 1067 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1067) (mv := MF 0 T (LS (SW 1874 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t220) rfl (checkSigmaMove_freeze_of rfl rfl t220_ok)

private def st_1068 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h223 : HereWit := (DF 0)
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_1068 0 [F] h223 = true := rfl
private def h225 : HereWit := (DF 0)
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_1068 0 [F,F] h225 = true := rfl
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,F,F] t226 = true := rfl
private def h228 : HereWit := (DF 0)
private theorem h228_ok : checkHereWit certSigmaS1Tbl st_1068 0 [F,F,T] h228 = true := rfl
private def t229 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1864 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,F,T,F] t229 = true := rfl
private def t230 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1877 1 2 0 0 [2,0,4,3,5,6,1])))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,F,T,T] t230 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t230
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,F,T] t227 = true := checkShortTree_node_of h228_ok t229_ok t230_ok
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t231 : ShortTree := (PL 0 0)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F,T] t231 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t231
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [F] t222 = true := checkShortTree_node_of h223_ok t224_ok t231_ok
private def t232 : ShortTree := (PL 0 0)
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [T] t232 = true := rfl
private def t221 : ShortTree := SN none t222 t232
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1068 0 T [] t221 = true := checkShortTree_node_of rfl t222_ok t232_ok
private theorem st_1068_ok : ∃ st mv, certSigmaS1Tbl.get 1068 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1068) (mv := MF 0 T (LS (SW 1876 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t221) rfl (checkSigmaMove_freeze_of rfl rfl t221_ok)

private def st_1069 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 0)
private def h235 : HereWit := (DF 0)
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_1069 0 [F] h235 = true := rfl
private def h237 : HereWit := (DF 0)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_1069 0 [F,F] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,F,F] t238 = true := rfl
private def h240 : HereWit := (DF 0)
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_1069 0 [F,F,T] h240 = true := rfl
private def t241 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1865 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1875 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,F,T,F] t241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,F,T,T] t242 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,F] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t243 : ShortTree := (PL 0 0)
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F,T] t243 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t243
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [F] t234 = true := checkShortTree_node_of h235_ok t236_ok t243_ok
private def t244 : ShortTree := (PL 0 0)
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [T] t244 = true := rfl
private def t233 : ShortTree := SN none t234 t244
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1069 0 T [] t233 = true := checkShortTree_node_of rfl t234_ok t244_ok
private theorem st_1069_ok : ∃ st mv, certSigmaS1Tbl.get 1069 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1069) (mv := MF 0 T (LS (SW 1878 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t233) rfl (checkSigmaMove_freeze_of rfl rfl t233_ok)

private def st_1070 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h247 : HereWit := (DF 0)
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_1070 0 [F] h247 = true := rfl
private def t248 : ShortTree := (PL 0 0)
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,F] t248 = true := rfl
private def h250 : HereWit := (HS (SW 1880 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_1070 0 [F,T] h250 = true := rfl
private def t251 : ShortTree := (PL 0 0)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,T,F] t251 = true := rfl
private def h253 : HereWit := (DF 0)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_1070 0 [F,T,T] h253 = true := rfl
private def t254 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1881 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF)
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,T,T,F] t254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,T,T,T] t255 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t256 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [T] t256 = true := rfl
private def t245 : ShortTree := SN none t246 t256
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1070 0 T [] t245 = true := checkShortTree_node_of rfl t246_ok t256_ok
private theorem st_1070_ok : ∃ st mv, certSigmaS1Tbl.get 1070 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1070) (mv := MF 0 T (LS (SW 1879 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 1882 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1071 sl3 = true := rfl

private def st_1072 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t258 : ShortTree := (PL 0 0)
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [F] t258 = true := rfl
private def h260 : HereWit := (DF 0)
private theorem h260_ok : checkHereWit certSigmaS1Tbl st_1072 0 [T] h260 = true := rfl
private def h262 : HereWit := (DF 0)
private theorem h262_ok : checkHereWit certSigmaS1Tbl st_1072 0 [T,F] h262 = true := rfl
private def h264 : HereWit := (DF 0)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_1072 0 [T,F,F] h264 = true := rfl
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,F,F] t265 = true := rfl
private def h267 : HereWit := (DF 0)
private theorem h267_ok : checkHereWit certSigmaS1Tbl st_1072 0 [T,F,F,T] h267 = true := rfl
private def t268 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1884 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,F,T,F] t268 = true := rfl
private def t269 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,F,T,T] t269 = true := rfl
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,F,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,F] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t270 : ShortTree := (PL 0 0)
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F,T] t270 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t270
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t270_ok
private def t271 : ShortTree := (PL 0 0)
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T,T] t271 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t271
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [T] t259 = true := checkShortTree_node_of h260_ok t261_ok t271_ok
private def t257 : ShortTree := SN none t258 t259
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1072 0 T [] t257 = true := checkShortTree_node_of rfl t258_ok t259_ok
private theorem st_1072_ok : ∃ st mv, certSigmaS1Tbl.get 1072 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1072) (mv := MF 0 T (LS (SW 1883 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t257) rfl (checkSigmaMove_freeze_of rfl rfl t257_ok)

private def st_1073 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h274 : HereWit := (DF 0)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1073 0 [F] h274 = true := rfl
private def h276 : HereWit := (DF 0)
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_1073 0 [F,F] h276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,F,F] t277 = true := rfl
private def h279 : HereWit := (DF 0)
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_1073 0 [F,F,T] h279 = true := rfl
private def t280 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1866 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1877 1 2 0 0 [0,2,3,4,5,1,6]))) PF) PF))) PF) PF)))
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,F,T,F] t280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,F,T,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,F,T] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t282 : ShortTree := (PL 0 0)
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F,T] t282 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t282
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [F] t273 = true := checkShortTree_node_of h274_ok t275_ok t282_ok
private def t283 : ShortTree := (PL 0 0)
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [T] t283 = true := rfl
private def t272 : ShortTree := SN none t273 t283
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1073 0 T [] t272 = true := checkShortTree_node_of rfl t273_ok t283_ok
private theorem st_1073_ok : ∃ st mv, certSigmaS1Tbl.get 1073 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1073) (mv := MF 0 T (LS (SW 1885 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t272) rfl (checkSigmaMove_freeze_of rfl rfl t272_ok)

private def st_1074 : SState := (SS [(SF [0] [] [F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T] [T,F,T,T])] 0)
private def h286 : HereWit := (DF 0)
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_1074 0 [F] h286 = true := rfl
private def h288 : HereWit := (HS (SW 1843 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h288_ok : checkHereWit certSigmaS1Tbl st_1074 0 [F,F] h288 = true := rfl
private def t289 : ShortTree := PF
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,F,F] t289 = true := rfl
private def h291 : HereWit := (DF 0)
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_1074 0 [F,F,T] h291 = true := rfl
private def t292 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,F,T,F] t292 = true := rfl
private def t293 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1880 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,F,T,T] t293 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,F,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t287 : ShortTree := SN (some h288) t289 t290
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,F] t287 = true := checkShortTree_node_of h288_ok t289_ok t290_ok
private def t294 : ShortTree := (PL 0 0)
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F,T] t294 = true := rfl
private def t285 : ShortTree := SN (some h286) t287 t294
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [F] t285 = true := checkShortTree_node_of h286_ok t287_ok t294_ok
private def t295 : ShortTree := (PL 0 0)
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [T] t295 = true := rfl
private def t284 : ShortTree := SN none t285 t295
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1074 0 T [] t284 = true := checkShortTree_node_of rfl t285_ok t295_ok
private theorem st_1074_ok : ∃ st mv, certSigmaS1Tbl.get 1074 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1074) (mv := MF 0 T (LS (SW 1886 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t284) rfl (checkSigmaMove_freeze_of rfl rfl t284_ok)

private def st_1075 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T])] 0)
private def h298 : HereWit := (DF 0)
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_1075 0 [F] h298 = true := rfl
private def h300 : HereWit := (DF 1)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_1075 0 [F,F] h300 = true := rfl
private def t301 : ShortTree := PF
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [F,F,F] t301 = true := rfl
private def h303 : HereWit := (DF 0)
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_1075 0 [T,F,F] h303 = true := rfl
private def t304 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1888 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1889 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) PF))) PF)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [F,T,F,F] t304 = true := rfl
private def t305 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1890 1 2 0 0 [2,0,4,3,5,6,1])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [T,T,F,F] t305 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [T,F,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [F,F] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t306 : ShortTree := (PR 0 0)
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [T,F] t306 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t306
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [F] t297 = true := checkShortTree_node_of h298_ok t299_ok t306_ok
private def t307 : ShortTree := (PR 0 0)
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [T] t307 = true := rfl
private def t296 : ShortTree := SN none t297 t307
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1075 0 F [] t296 = true := checkShortTree_node_of rfl t297_ok t307_ok
private theorem st_1075_ok : ∃ st mv, certSigmaS1Tbl.get 1075 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1075) (mv := MF 0 F (LS (SW 1887 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t296) rfl (checkSigmaMove_freeze_of rfl rfl t296_ok)

private def st_1076 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T])] 0)
private def h310 : HereWit := (DF 0)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_1076 0 [F] h310 = true := rfl
private def h312 : HereWit := (DF 0)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_1076 0 [F,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,F] t313 = true := rfl
private def h315 : HereWit := (DF 0)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_1076 0 [F,F,T] h315 = true := rfl
private def h317 : HereWit := (DF 0)
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_1076 0 [F,F,T,F] h317 = true := rfl
private def t318 : ShortTree := (SN (some (HS (SW 1850 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1858 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,T,F,F] t318 = true := rfl
private def t319 : ShortTree := (PL 0 0)
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,T,F,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t320 : ShortTree := (PL 0 0)
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,T,T] t320 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t320
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t320_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t321 : ShortTree := (PL 0 0)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F,T] t321 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t321
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [F] t309 = true := checkShortTree_node_of h310_ok t311_ok t321_ok
private def t322 : ShortTree := (PL 0 0)
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [T] t322 = true := rfl
private def t308 : ShortTree := SN none t309 t322
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1076 0 T [] t308 = true := checkShortTree_node_of rfl t309_ok t322_ok
private theorem st_1076_ok : ∃ st mv, certSigmaS1Tbl.get 1076 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1076) (mv := MF 0 T (LS (SW 1891 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t308) rfl (checkSigmaMove_freeze_of rfl rfl t308_ok)

private def st_1077 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T])] 0)
private def t323 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1893 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1077 0 T [] t323 = true := rfl
private theorem st_1077_ok : ∃ st mv, certSigmaS1Tbl.get 1077 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1077) (mv := MF 0 T (LS (SW 1892 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_1078 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T])] 0)
private def t324 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1881 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_1078 0 T [] t324 = true := rfl
private theorem st_1078_ok : ∃ st mv, certSigmaS1Tbl.get 1078 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1078) (mv := MF 0 T (LS (SW 1894 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t324) rfl (checkSigmaMove_freeze_of rfl rfl t324_ok)

private def st_1079 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t325 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1896 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1079 0 F [] t325 = true := rfl
private theorem st_1079_ok : ∃ st mv, certSigmaS1Tbl.get 1079 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1079) (mv := MF 0 F (LS (SW 1895 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t325) rfl (checkSigmaMove_freeze_of rfl rfl t325_ok)

private def st_1080 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T])] 0)
private def t327 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1851 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1862 1 2 0 0 [0,2,3,4,5,1,6]))) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1080 0 F [F] t327 = true := rfl
private def t328 : ShortTree := (PR 0 0)
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1080 0 F [T] t328 = true := rfl
private def t326 : ShortTree := SN none t327 t328
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1080 0 F [] t326 = true := checkShortTree_node_of rfl t327_ok t328_ok
private theorem st_1080_ok : ∃ st mv, certSigmaS1Tbl.get 1080 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1080) (mv := MF 0 F (LS (SW 1897 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def st_1081 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h331 : HereWit := (DF 0)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_1081 0 [F] h331 = true := rfl
private def h333 : HereWit := (HS (SW 1842 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_1081 0 [F,F] h333 = true := rfl
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [F,F,F] t334 = true := rfl
private def h336 : HereWit := (DF 0)
private theorem h336_ok : checkHereWit certSigmaS1Tbl st_1081 0 [T,F,F] h336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [F,T,F,F] t337 = true := rfl
private def t338 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1868 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [T,T,F,F] t338 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [T,F,F] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [F,F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t339 : ShortTree := (PR 0 0)
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [T,F] t339 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t339
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [F] t330 = true := checkShortTree_node_of h331_ok t332_ok t339_ok
private def t340 : ShortTree := (PR 0 0)
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [T] t340 = true := rfl
private def t329 : ShortTree := SN none t330 t340
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1081 0 F [] t329 = true := checkShortTree_node_of rfl t330_ok t340_ok
private theorem st_1081_ok : ∃ st mv, certSigmaS1Tbl.get 1081 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1081) (mv := MF 0 F (LS (SW 1898 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_1082 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_1082 0 [F] h343 = true := rfl
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_1082 0 [F,F] h345 = true := rfl
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [F,F,F] t346 = true := rfl
private def h348 : HereWit := (DF 0)
private theorem h348_ok : checkHereWit certSigmaS1Tbl st_1082 0 [T,F,F] h348 = true := rfl
private def t349 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [F,T,F,F] t349 = true := rfl
private def t350 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1889 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1900 1 2 0 0 [2,0,4,3,5,6,1])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [T,T,F,F] t350 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t350
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [T,F,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t350_ok
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [F,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t351 : ShortTree := (PR 0 0)
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [T,F] t351 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t351
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [F] t342 = true := checkShortTree_node_of h343_ok t344_ok t351_ok
private def t352 : ShortTree := (PR 0 0)
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [T] t352 = true := rfl
private def t341 : ShortTree := SN none t342 t352
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1082 0 F [] t341 = true := checkShortTree_node_of rfl t342_ok t352_ok
private theorem st_1082_ok : ∃ st mv, certSigmaS1Tbl.get 1082 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1082) (mv := MF 0 F (LS (SW 1899 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def st_1083 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 0)
private def h355 : HereWit := (HS (SW 1838 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h355_ok : checkHereWit certSigmaS1Tbl st_1083 0 [F] h355 = true := rfl
private def h357 : HereWit := (HS (SW 1841 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_1083 0 [F,F] h357 = true := rfl
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F,F,F] t358 = true := rfl
private def h360 : HereWit := (DF 0)
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_1083 0 [T,F,F] h360 = true := rfl
private def t361 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F,T,F,F] t361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1869 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T,T,F,F] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T,F,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F,F] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def h364 : HereWit := (DF 0)
private theorem h364_ok : checkHereWit certSigmaS1Tbl st_1083 0 [T,F] h364 = true := rfl
private def h366 : HereWit := (DF 0)
private theorem h366_ok : checkHereWit certSigmaS1Tbl st_1083 0 [F,T,F] h366 = true := rfl
private def t367 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F,F,T,F] t367 = true := rfl
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T,F,T,F] t368 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t368
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F,T,F] t365 = true := checkShortTree_node_of h366_ok t367_ok t368_ok
private def t369 : ShortTree := (PR 0 0)
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T,T,F] t369 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t369
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T,F] t363 = true := checkShortTree_node_of h364_ok t365_ok t369_ok
private def t354 : ShortTree := SN (some h355) t356 t363
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [F] t354 = true := checkShortTree_node_of h355_ok t356_ok t363_ok
private def t370 : ShortTree := (PR 0 0)
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [T] t370 = true := rfl
private def t353 : ShortTree := SN none t354 t370
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1083 0 F [] t353 = true := checkShortTree_node_of rfl t354_ok t370_ok
private theorem st_1083_ok : ∃ st mv, certSigmaS1Tbl.get 1083 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1083) (mv := MF 0 F (LS (SW 1901 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t353) rfl (checkSigmaMove_freeze_of rfl rfl t353_ok)

private def st_1084 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T] [T,T,F,F,T,T])] 0)
private def h373 : HereWit := (DF 0)
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_1084 0 [F] h373 = true := rfl
private def h375 : HereWit := (DF 0)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_1084 0 [F,F] h375 = true := rfl
private def t376 : ShortTree := PF
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [F,F,F] t376 = true := rfl
private def t377 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [F,F,T] t377 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [F,F] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t378 : ShortTree := (PL 0 0)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [F,T] t378 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t378
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [F] t372 = true := checkShortTree_node_of h373_ok t374_ok t378_ok
private def t379 : ShortTree := (PL 0 0)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [T] t379 = true := rfl
private def t371 : ShortTree := SN none t372 t379
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1084 0 T [] t371 = true := checkShortTree_node_of rfl t372_ok t379_ok
private theorem st_1084_ok : ∃ st mv, certSigmaS1Tbl.get 1084 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1084) (mv := MF 0 T (LS (SW 1902 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t371) rfl (checkSigmaMove_freeze_of rfl rfl t371_ok)

private def st_1085 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 0)
private def t380 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1904 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1085 0 T [] t380 = true := rfl
private theorem st_1085_ok : ∃ st mv, certSigmaS1Tbl.get 1085 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1085) (mv := MF 0 T (LS (SW 1903 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t380) rfl (checkSigmaMove_freeze_of rfl rfl t380_ok)

private def st_1086 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 0)
private def h383 : HereWit := (DF 0)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_1086 0 [F] h383 = true := rfl
private def h385 : HereWit := (DF 0)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_1086 0 [F,F] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [F,F,F] t386 = true := rfl
private def h388 : HereWit := (DF 0)
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1086 0 [T,F,F] h388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [F,T,F,F] t389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1888 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1896 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [T,T,F,F] t390 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [T,F,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [F,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t391 : ShortTree := (PR 0 0)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [T,F] t391 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t391
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [F] t382 = true := checkShortTree_node_of h383_ok t384_ok t391_ok
private def t392 : ShortTree := (PR 0 0)
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [T] t392 = true := rfl
private def t381 : ShortTree := SN none t382 t392
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1086 0 F [] t381 = true := checkShortTree_node_of rfl t382_ok t392_ok
private theorem st_1086_ok : ∃ st mv, certSigmaS1Tbl.get 1086 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1086) (mv := MF 0 F (LS (SW 1905 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t381) rfl (checkSigmaMove_freeze_of rfl rfl t381_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 1906 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1087 sl4 = true := rfl

private def st_1088 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T])] 0)
private def t394 : ShortTree := (PL 0 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [F] t394 = true := rfl
private def h396 : HereWit := (DF 0)
private theorem h396_ok : checkHereWit certSigmaS1Tbl st_1088 0 [T] h396 = true := rfl
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_1088 0 [T,F] h398 = true := rfl
private def h400 : HereWit := (DF 0)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_1088 0 [T,F,F] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,F,F] t401 = true := rfl
private def h403 : HereWit := (DF 0)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_1088 0 [T,F,F,T] h403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1908 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,F,T,F] t404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,F,T,T] t405 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,F,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t406 : ShortTree := (PL 0 0)
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F,T] t406 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t406
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,F] t397 = true := checkShortTree_node_of h398_ok t399_ok t406_ok
private def t407 : ShortTree := (PL 0 0)
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T,T] t407 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t407
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [T] t395 = true := checkShortTree_node_of h396_ok t397_ok t407_ok
private def t393 : ShortTree := SN none t394 t395
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1088 0 T [] t393 = true := checkShortTree_node_of rfl t394_ok t395_ok
private theorem st_1088_ok : ∃ st mv, certSigmaS1Tbl.get 1088 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1088) (mv := MF 0 T (LS (SW 1907 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t393) rfl (checkSigmaMove_freeze_of rfl rfl t393_ok)

private def st_1089 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h410 : HereWit := (DF 0)
private theorem h410_ok : checkHereWit certSigmaS1Tbl st_1089 0 [F] h410 = true := rfl
private def h412 : HereWit := (DF 0)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_1089 0 [F,F] h412 = true := rfl
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,F,F] t413 = true := rfl
private def h415 : HereWit := (DF 0)
private theorem h415_ok : checkHereWit certSigmaS1Tbl st_1089 0 [F,F,T] h415 = true := rfl
private def t416 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1870 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,F,T,F] t416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,F,T,T] t417 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,F,T] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t418 : ShortTree := (PL 0 0)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F,T] t418 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t418
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [F] t409 = true := checkShortTree_node_of h410_ok t411_ok t418_ok
private def t419 : ShortTree := (PL 0 0)
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [T] t419 = true := rfl
private def t408 : ShortTree := SN none t409 t419
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1089 0 T [] t408 = true := checkShortTree_node_of rfl t409_ok t419_ok
private theorem st_1089_ok : ∃ st mv, certSigmaS1Tbl.get 1089 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1089) (mv := MF 0 T (LS (SW 1909 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def st_1090 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def h422 : HereWit := (DF 0)
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_1090 0 [F] h422 = true := rfl
private def h424 : HereWit := (DF 0)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_1090 0 [F,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [F,F,F] t425 = true := rfl
private def h427 : HereWit := (DF 0)
private theorem h427_ok : checkHereWit certSigmaS1Tbl st_1090 0 [T,F,F] h427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (HS (SW 1900 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF))) PF)
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [F,T,F,F] t428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1890 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [T,T,F,F] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [T,F,F] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t430 : ShortTree := (PR 0 0)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [T,F] t430 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t430
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [F] t421 = true := checkShortTree_node_of h422_ok t423_ok t430_ok
private def t431 : ShortTree := (PR 0 0)
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [T] t431 = true := rfl
private def t420 : ShortTree := SN none t421 t431
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1090 0 F [] t420 = true := checkShortTree_node_of rfl t421_ok t431_ok
private theorem st_1090_ok : ∃ st mv, certSigmaS1Tbl.get 1090 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1090) (mv := MF 0 F (LS (SW 1910 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 1911 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1091 sl5 = true := rfl

private def st_1092 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T])] 0)
private def t432 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1884 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1092 0 F [] t432 = true := rfl
private theorem st_1092_ok : ∃ st mv, certSigmaS1Tbl.get 1092 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1092) (mv := MF 0 F (LS (SW 1912 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t432) rfl (checkSigmaMove_freeze_of rfl rfl t432_ok)

private def st_1093 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t433 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1908 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1093 0 F [] t433 = true := rfl
private theorem st_1093_ok : ∃ st mv, certSigmaS1Tbl.get 1093 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1093) (mv := MF 0 F (LS (SW 1913 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t433) rfl (checkSigmaMove_freeze_of rfl rfl t433_ok)

private def st_1094 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T])] 0)
private def t434 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1854 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1094 0 F [] t434 = true := rfl
private theorem st_1094_ok : ∃ st mv, certSigmaS1Tbl.get 1094 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1094) (mv := MF 0 F (LS (SW 1914 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t434) rfl (checkSigmaMove_freeze_of rfl rfl t434_ok)

private def st_1095 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T])] 0)
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_1095 0 [F] h437 = true := rfl
private def t438 : ShortTree := (PR 0 0)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [F,F] t438 = true := rfl
private def h440 : HereWit := (DF 0)
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_1095 0 [T,F] h440 = true := rfl
private def h442 : HereWit := (DF 0)
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_1095 0 [F,T,F] h442 = true := rfl
private def h444 : HereWit := (HS (SW 1848 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_1095 0 [F,F,T,F] h444 = true := rfl
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [F,F,F,T,F] t445 = true := rfl
private def t446 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1873 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [T,F,F,T,F] t446 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [F,F,T,F] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t447 : ShortTree := PF
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [T,F,T,F] t447 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t447
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [F,T,F] t441 = true := checkShortTree_node_of h442_ok t443_ok t447_ok
private def t448 : ShortTree := (PR 0 0)
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [T,T,F] t448 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t448
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [T,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t448_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t449 : ShortTree := (PR 0 0)
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [T] t449 = true := rfl
private def t435 : ShortTree := SN none t436 t449
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1095 0 F [] t435 = true := checkShortTree_node_of rfl t436_ok t449_ok
private theorem st_1095_ok : ∃ st mv, certSigmaS1Tbl.get 1095 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1095) (mv := MF 0 F (LS (SW 1915 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t435) rfl (checkSigmaMove_freeze_of rfl rfl t435_ok)

private def st_1096 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h452 : HereWit := (HS (SW 1839 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_1096 0 [F] h452 = true := rfl
private def t453 : ShortTree := (PR 0 0)
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [F,F] t453 = true := rfl
private def h455 : HereWit := (DF 0)
private theorem h455_ok : checkHereWit certSigmaS1Tbl st_1096 0 [T,F] h455 = true := rfl
private def h457 : HereWit := (DF 0)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_1096 0 [F,T,F] h457 = true := rfl
private def h459 : HereWit := (DF 0)
private theorem h459_ok : checkHereWit certSigmaS1Tbl st_1096 0 [F,F,T,F] h459 = true := rfl
private def t460 : ShortTree := PF
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [F,F,F,T,F] t460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1893 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [T,F,F,T,F] t461 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t461
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [F,F,T,F] t458 = true := checkShortTree_node_of h459_ok t460_ok t461_ok
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [T,F,T,F] t462 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t462
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [F,T,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t462_ok
private def t463 : ShortTree := (PR 0 0)
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [T,T,F] t463 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t463
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [T,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t463_ok
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [F] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t464 : ShortTree := (PR 0 0)
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [T] t464 = true := rfl
private def t450 : ShortTree := SN none t451 t464
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1096 0 F [] t450 = true := checkShortTree_node_of rfl t451_ok t464_ok
private theorem st_1096_ok : ∃ st mv, certSigmaS1Tbl.get 1096 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1096) (mv := MF 0 F (LS (SW 1916 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t450) rfl (checkSigmaMove_freeze_of rfl rfl t450_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1917 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1097 sl6 = true := rfl

private def st_1098 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t465 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1904 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1098 0 F [] t465 = true := rfl
private theorem st_1098_ok : ∃ st mv, certSigmaS1Tbl.get 1098 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1098) (mv := MF 0 F (LS (SW 1918 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t465) rfl (checkSigmaMove_freeze_of rfl rfl t465_ok)

private def st_1099 : SState := (SS [(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 1)
private def lst_1099 : SState := ⟨st_1099.frags, setBit4 st_1099.lmask 1⟩
private def d466_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 7 d466_tl = true := rfl
private def d467 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d467_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 6) d467 = true := rfl
private def d466_l6 : List DesubTree := d467 :: d466_tl
private theorem d466_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 6 d466_l6 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d468 : DesubTree := (DL 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 5) d468 = true := rfl
private def d466_l5 : List DesubTree := d468 :: d466_l6
private theorem d466_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 5 d466_l5 = true := checkDesubChildren_cons_of d468_ok d466_l6_ok
private def d469 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 4) d469 = true := rfl
private def d466_l4 : List DesubTree := d469 :: d466_l5
private theorem d466_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 4 d466_l4 = true := checkDesubChildren_cons_of d469_ok d466_l5_ok
private def d470 : DesubTree := (DL 0)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 3) d470 = true := rfl
private def d466_l3 : List DesubTree := d470 :: d466_l4
private theorem d466_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 3 d466_l3 = true := checkDesubChildren_cons_of d470_ok d466_l4_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 2) d471 = true := rfl
private def d466_l2 : List DesubTree := d471 :: d466_l3
private theorem d466_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 2 d466_l2 = true := checkDesubChildren_cons_of d471_ok d466_l3_ok
private def d472 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d472_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 1) d472 = true := rfl
private def d466_l1 : List DesubTree := d472 :: d466_l2
private theorem d466_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 1 d466_l1 = true := checkDesubChildren_cons_of d472_ok d466_l2_ok
private def d473 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d473_ok : checkDesubTree certSigmaS1Tbl lst_1099 (A0.setS 0 0) d473 = true := rfl
private def d466_l0 : List DesubTree := d473 :: d466_l1
private theorem d466_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1099 A0 0 T 0 d466_l0 = true := checkDesubChildren_cons_of d473_ok d466_l1_ok
private def d466 : DesubTree := BS 0 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS1Tbl lst_1099 A0 d466 = true := checkDesubTree_branchS_of rfl d466_l0_ok
private def h476 : HereWit := (DF 4)
private theorem h476_ok : checkHereWit certSigmaS1Tbl st_1099 1 [F] h476 = true := rfl
private def h478 : HereWit := (HS (SW 1100 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h478_ok : checkHereWit certSigmaS1Tbl st_1099 1 [F,F] h478 = true := rfl
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,F] t479 = true := rfl
private def h481 : HereWit := (DF 4)
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_1099 1 [F,F,T] h481 = true := rfl
private def h483 : HereWit := (HS (SW 1101 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h483_ok : checkHereWit certSigmaS1Tbl st_1099 1 [F,F,T,F] h483 = true := rfl
private def t484 : ShortTree := (SN (some (HS (SW 1102 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,T,F,F] t484 = true := rfl
private def t485 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,T,F,T] t485 = true := rfl
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,T,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t486 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)) PF) PF)
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,T,T] t486 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t486
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t486_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t487 : ShortTree := (PL 4 1)
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F,T] t487 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t487
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [F] t475 = true := checkShortTree_node_of h476_ok t477_ok t487_ok
private def t488 : ShortTree := (PL 4 1)
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [T] t488 = true := rfl
private def t474 : ShortTree := SN none t475 t488
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1099 1 T [] t474 = true := checkShortTree_node_of rfl t475_ok t488_ok
private theorem st_1099_ok : ∃ st mv, certSigmaS1Tbl.get 1099 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1099) (mv := MF 1 T (LD d466) t474) rfl (checkSigmaMove_freeze_of rfl d466_ok t474_ok)

private def st_1100 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [T] [T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,F,F,T]] [T] [T]),(SF [1,1] [[T,T]] [T] [T])] 0)
private def t489 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1100 0 F [] t489 = true := rfl
private theorem st_1100_ok : ∃ st mv, certSigmaS1Tbl.get 1100 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1100) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1101 sl7 = true := rfl

private def st_1103 : SState := (SS [(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F]] [] [])] 1)
private def lst_1103 : SState := ⟨st_1103.frags, setBit4 st_1103.lmask 1⟩
private def d490_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d490_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 8 d490_tl = true := rfl
private def d491 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d491_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 7) d491 = true := rfl
private def d490_l7 : List DesubTree := d491 :: d490_tl
private theorem d490_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 7 d490_l7 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d492 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 6) d492 = true := rfl
private def d490_l6 : List DesubTree := d492 :: d490_l7
private theorem d490_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 6 d490_l6 = true := checkDesubChildren_cons_of d492_ok d490_l7_ok
private def d493 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d493_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 5) d493 = true := rfl
private def d490_l5 : List DesubTree := d493 :: d490_l6
private theorem d490_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 5 d490_l5 = true := checkDesubChildren_cons_of d493_ok d490_l6_ok
private def d494 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)])
private theorem d494_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 4) d494 = true := rfl
private def d490_l4 : List DesubTree := d494 :: d490_l5
private theorem d490_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 4 d490_l4 = true := checkDesubChildren_cons_of d494_ok d490_l5_ok
private def d495 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 3) d495 = true := rfl
private def d490_l3 : List DesubTree := d495 :: d490_l4
private theorem d490_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 3 d490_l3 = true := checkDesubChildren_cons_of d495_ok d490_l4_ok
private def d496_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d496_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 6 d496_tl = true := rfl
private def d497 : DesubTree := (DG 1 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 5) d497 = true := rfl
private def d496_l5 : List DesubTree := d497 :: d496_tl
private theorem d496_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 5 d496_l5 = true := checkDesubChildren_cons_of d497_ok d496_tl_ok
private def d498 : DesubTree := (DG 1 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 4) d498 = true := rfl
private def d496_l4 : List DesubTree := d498 :: d496_l5
private theorem d496_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 4 d496_l4 = true := checkDesubChildren_cons_of d498_ok d496_l5_ok
private def d499 : DesubTree := (DG 1 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 3) d499 = true := rfl
private def d496_l3 : List DesubTree := d499 :: d496_l4
private theorem d496_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 3 d496_l3 = true := checkDesubChildren_cons_of d499_ok d496_l4_ok
private def d500 : DesubTree := (DG 1 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 2) d500 = true := rfl
private def d496_l2 : List DesubTree := d500 :: d496_l3
private theorem d496_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 2 d496_l2 = true := checkDesubChildren_cons_of d500_ok d496_l3_ok
private def d501 : DesubTree := (DG 1 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 1) d501 = true := rfl
private def d496_l1 : List DesubTree := d501 :: d496_l2
private theorem d496_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 1 d496_l1 = true := checkDesubChildren_cons_of d501_ok d496_l2_ok
private def d502 : DesubTree := (DG 1 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 2).setS 1 0) d502 = true := rfl
private def d496_l0 : List DesubTree := d502 :: d496_l1
private theorem d496_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 2) 1 T 0 d496_l0 = true := checkDesubChildren_cons_of d502_ok d496_l1_ok
private def d496 : DesubTree := BS 1 d496_l0
private theorem d496_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 2) d496 = true := checkDesubTree_branchS_of rfl d496_l0_ok
private def d490_l2 : List DesubTree := d496 :: d490_l3
private theorem d490_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 2 d490_l2 = true := checkDesubChildren_cons_of d496_ok d490_l3_ok
private def d503_tl : List DesubTree := [(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 1),(DG 0 0),(DG 1 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d503_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 1) 1 T 4 d503_tl = true := rfl
private def d504 : DesubTree := (BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 1),(DG 0 0),(DG 1 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 1).setS 1 3) d504 = true := rfl
private def d503_l3 : List DesubTree := d504 :: d503_tl
private theorem d503_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 1) 1 T 3 d503_l3 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (DG 1 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 1).setS 1 2) d505 = true := rfl
private def d503_l2 : List DesubTree := d505 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 1) 1 T 2 d503_l2 = true := checkDesubChildren_cons_of d505_ok d503_l3_ok
private def d506 : DesubTree := (DG 1 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 1).setS 1 1) d506 = true := rfl
private def d503_l1 : List DesubTree := d506 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 1) 1 T 1 d503_l1 = true := checkDesubChildren_cons_of d506_ok d503_l2_ok
private def d507 : DesubTree := (DG 1 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl lst_1103 ((A0.setP 0 1).setS 1 0) d507 = true := rfl
private def d503_l0 : List DesubTree := d507 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1103 (A0.setP 0 1) 1 T 0 d503_l0 = true := checkDesubChildren_cons_of d507_ok d503_l1_ok
private def d503 : DesubTree := BS 1 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 1) d503 = true := checkDesubTree_branchS_of rfl d503_l0_ok
private def d490_l1 : List DesubTree := d503 :: d490_l2
private theorem d490_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 1 d490_l1 = true := checkDesubChildren_cons_of d503_ok d490_l2_ok
private def d508 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d508_ok : checkDesubTree certSigmaS1Tbl lst_1103 (A0.setP 0 0) d508 = true := rfl
private def d490_l0 : List DesubTree := d508 :: d490_l1
private theorem d490_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1103 A0 0 F 0 d490_l0 = true := checkDesubChildren_cons_of d508_ok d490_l1_ok
private def d490 : DesubTree := BP 0 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS1Tbl lst_1103 A0 d490 = true := checkDesubTree_branchP_of rfl d490_l0_ok
private def h511 : HereWit := (DF 4)
private theorem h511_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F] h511 = true := rfl
private def t512 : ShortTree := (PR 4 1)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F] t512 = true := rfl
private def h514 : HereWit := (HS (SW 1104 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h514_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T,F] h514 = true := rfl
private def t515 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HS (SW 1105 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1106 0 2 0 0 [3,0,1,2,4,5,7,6])))) PF))) (PR 4 1)) PF))) PF)
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T,F] t515 = true := rfl
private def h517 : HereWit := (HS (SW 1107 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h517_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T,T,F] h517 = true := rfl
private def h519 : HereWit := (DF 4)
private theorem h519_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,T,T,F] h519 = true := rfl
private def t520 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 1108 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1109 0 2 0 0 [3,0,1,2,4,5,7,6])))) PF) PF)) PF)))
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,T,T,F] t520 = true := rfl
private def t521 : ShortTree := (SN (some (HS (SW 1110 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,T,T,F] t521 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t521
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T,T,F] t518 = true := checkShortTree_node_of h519_ok t520_ok t521_ok
private def t522 : ShortTree := PF
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T,T,F] t522 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t522
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t522_ok
private def t513 : ShortTree := SN (some h514) t515 t516
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F] t513 = true := checkShortTree_node_of h514_ok t515_ok t516_ok
private def t510 : ShortTree := SN (some h511) t512 t513
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F] t510 = true := checkShortTree_node_of h511_ok t512_ok t513_ok
private def h524 : HereWit := (HS (SW 641 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h524_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T] h524 = true := rfl
private def h526 : HereWit := (HS (SW 1111 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h526_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,T] h526 = true := rfl
private def h528 : HereWit := (DF 4)
private theorem h528_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,F,T] h528 = true := rfl
private def t529 : ShortTree := PF
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,F,T] t529 = true := rfl
private def h531 : HereWit := (DF 4)
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T,F,F,T] h531 = true := rfl
private def t532 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (HS (SW 1112 0 2 0 0 [3,0,1,2,4,5,7,6]))))) PF) PF))) PF)
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T,F,F,T] t532 = true := rfl
private def h534 : HereWit := (HS (SW 1113 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h534_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T,T,F,F,T] h534 = true := rfl
private def h536 : HereWit := (HS (SW 1114 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,T,T,F,F,T] h536 = true := rfl
private def t537 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HS (SW 1115 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF)) PF)))
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,T,T,F,F,T] t537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 1))) PF) PF)
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,T,T,F,F,T] t538 = true := rfl
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T,T,F,F,T] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t539 : ShortTree := PF
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T,T,F,F,T] t539 = true := rfl
private def t533 : ShortTree := SN (some h534) t535 t539
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T,F,F,T] t533 = true := checkShortTree_node_of h534_ok t535_ok t539_ok
private def t530 : ShortTree := SN (some h531) t532 t533
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,F,T] t530 = true := checkShortTree_node_of h531_ok t532_ok t533_ok
private def t527 : ShortTree := SN (some h528) t529 t530
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,T] t527 = true := checkShortTree_node_of h528_ok t529_ok t530_ok
private def t540 : ShortTree := (PR 4 1)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,T] t540 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t540
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t540_ok
private def h542 : HereWit := (DF 4)
private theorem h542_ok : checkHereWit certSigmaS1Tbl st_1103 1 [T,T] h542 = true := rfl
private def h544 : HereWit := (HS (SW 1116 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h544_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,T,T] h544 = true := rfl
private def h546 : HereWit := (DF 4)
private theorem h546_ok : checkHereWit certSigmaS1Tbl st_1103 1 [F,F,T,T] h546 = true := rfl
private def t547 : ShortTree := PF
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,F,T,T] t547 = true := rfl
private def t548 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF))
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,F,T,T] t548 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t548
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,F,T,T] t545 = true := checkShortTree_node_of h546_ok t547_ok t548_ok
private def t549 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 1117 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF))) PF) PF)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,F,T,T] t549 = true := rfl
private def t543 : ShortTree := SN (some h544) t545 t549
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [F,T,T] t543 = true := checkShortTree_node_of h544_ok t545_ok t549_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T,T] t550 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t550
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T,T] t541 = true := checkShortTree_node_of h542_ok t543_ok t550_ok
private def t523 : ShortTree := SN (some h524) t525 t541
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [T] t523 = true := checkShortTree_node_of h524_ok t525_ok t541_ok
private def t509 : ShortTree := SN none t510 t523
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1103 1 F [] t509 = true := checkShortTree_node_of rfl t510_ok t523_ok
private theorem st_1103_ok : ∃ st mv, certSigmaS1Tbl.get 1103 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1103) (mv := MF 1 F (LD d490) t509) rfl (checkSigmaMove_freeze_of rfl d490_ok t509_ok)

private def st_1104 : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,F]] [] [])] 0)
private def lst_1104 : SState := ⟨st_1104.frags, setBit4 st_1104.lmask 0⟩
private def d551_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1104 A0 0 T 2 d551_tl = true := rfl
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl lst_1104 (A0.setS 0 1) d552 = true := rfl
private def d551_l1 : List DesubTree := d552 :: d551_tl
private theorem d551_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1104 A0 0 T 1 d551_l1 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (DL 0)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl lst_1104 (A0.setS 0 0) d553 = true := rfl
private def d551_l0 : List DesubTree := d553 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1104 A0 0 T 0 d551_l0 = true := checkDesubChildren_cons_of d553_ok d551_l1_ok
private def d551 : DesubTree := BS 0 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS1Tbl lst_1104 A0 d551 = true := checkDesubTree_branchS_of rfl d551_l0_ok
private def t555 : ShortTree := (SN (some (DF 1)) (PR 1 1) (PR 0 0))
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [F] t555 = true := rfl
private def h557 : HereWit := (DF 2)
private theorem h557_ok : checkHereWit certSigmaS1Tbl st_1104 0 [T] h557 = true := rfl
private def h559 : HereWit := (HS (SW 1919 1 0 0 0 [0,1,3,2,4]))
private theorem h559_ok : checkHereWit certSigmaS1Tbl st_1104 0 [F,T] h559 = true := rfl
private def h561 : HereWit := (DF 0)
private theorem h561_ok : checkHereWit certSigmaS1Tbl st_1104 0 [F,F,T] h561 = true := rfl
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [F,F,F,T] t562 = true := rfl
private def h564 : HereWit := (DF 0)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_1104 0 [T,F,F,T] h564 = true := rfl
private def t565 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 2)))) PF) PF))) PF)
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [F,T,F,F,T] t565 = true := rfl
private def t566 : ShortTree := (SN (some (DF 2)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 1 1))) PF) PF)) PF)
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [T,T,F,F,T] t566 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t566
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [T,F,F,T] t563 = true := checkShortTree_node_of h564_ok t565_ok t566_ok
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [F,F,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def t567 : ShortTree := (PR 1 1)
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [T,F,T] t567 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t567
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [F,T] t558 = true := checkShortTree_node_of h559_ok t560_ok t567_ok
private def t568 : ShortTree := (PR 0 0)
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [T,T] t568 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t568
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [T] t556 = true := checkShortTree_node_of h557_ok t558_ok t568_ok
private def t554 : ShortTree := SN none t555 t556
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1104 0 F [] t554 = true := checkShortTree_node_of rfl t555_ok t556_ok
private theorem st_1104_ok : ∃ st mv, certSigmaS1Tbl.get 1104 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1104) (mv := MF 0 F (LD d551) t554) rfl (checkSigmaMove_freeze_of rfl d551_ok t554_ok)

private def st_1105 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] [])] 0)
private def t569 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1105 0 F [] t569 = true := rfl
private theorem st_1105_ok : ∃ st mv, certSigmaS1Tbl.get 1105 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1105) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t569) rfl (checkSigmaMove_freeze_of rfl rfl t569_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 1 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1106 sl8 = true := rfl

private def st_1107 : SState := (SS [(SF [0] [] [T,T,F] [T,T,F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F] [T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,T,F]] [] [])] 0)
private def t570 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1107 0 F [] t570 = true := rfl
private theorem st_1107_ok : ∃ st mv, certSigmaS1Tbl.get 1107 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1107) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t570) rfl (checkSigmaMove_freeze_of rfl rfl t570_ok)

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 1 1) (PR 0 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) (PR 0 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1108 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 1 1) (PR 0 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) (PR 0 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 1 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1109 sl10 = true := rfl

private def st_1111 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[F,T]] [] [])] 0)
private def t572 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [F] t572 = true := rfl
private def h574 : HereWit := (DF 0)
private theorem h574_ok : checkHereWit certSigmaS1Tbl st_1111 0 [T] h574 = true := rfl
private def h576 : HereWit := (HS (SW 1919 1 0 0 0 [1,0,3,4,2]))
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_1111 0 [T,F] h576 = true := rfl
private def h578 : HereWit := (DF 0)
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_1111 0 [T,F,F] h578 = true := rfl
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,F,F] t579 = true := rfl
private def h581 : HereWit := (DF 1)
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_1111 0 [T,F,F,T] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 2)) PF))) PF) PF)))
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,F,T,F] t582 = true := rfl
private def t583 : ShortTree := (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,F,T,T] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t584 : ShortTree := (PL 0 0)
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F,T] t584 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t584
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t584_ok
private def t585 : ShortTree := (PL 0 0)
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T,T] t585 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t585
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [T] t573 = true := checkShortTree_node_of h574_ok t575_ok t585_ok
private def t571 : ShortTree := SN none t572 t573
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_1111 0 T [] t571 = true := checkShortTree_node_of rfl t572_ok t573_ok
private theorem st_1111_ok : ∃ st mv, certSigmaS1Tbl.get 1111 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1111) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def st_1112 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [])] 0)
private def t586 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (PR 1 1)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_1112 0 F [] t586 = true := rfl
private theorem st_1112_ok : ∃ st mv, certSigmaS1Tbl.get 1112 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1112) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t586) rfl (checkSigmaMove_freeze_of rfl rfl t586_ok)

private def st_1113 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T,T,F,F,T]] [] [])] 0)
private def t587 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1113 0 F [] t587 = true := rfl
private theorem st_1113_ok : ∃ st mv, certSigmaS1Tbl.get 1113 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1113) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t587) rfl (checkSigmaMove_freeze_of rfl rfl t587_ok)

private def st_1114 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] [])] 0)
private def t588 : ShortTree := (SN none (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (PL 1 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_1114 0 T [] t588 = true := rfl
private theorem st_1114_ok : ∃ st mv, certSigmaS1Tbl.get 1114 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1114) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t588) rfl (checkSigmaMove_freeze_of rfl rfl t588_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1115 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1116 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1117 sl13 = true := rfl

private def st_1118 : SState := (SS [(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F]] [] [])] 1)
private def lst_1118 : SState := ⟨st_1118.frags, setBit4 st_1118.lmask 1⟩
private def d589_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d589_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 8 d589_tl = true := rfl
private def d590 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d590_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 7) d590 = true := rfl
private def d589_l7 : List DesubTree := d590 :: d589_tl
private theorem d589_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 7 d589_l7 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d591 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 6) d591 = true := rfl
private def d589_l6 : List DesubTree := d591 :: d589_l7
private theorem d589_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 6 d589_l6 = true := checkDesubChildren_cons_of d591_ok d589_l7_ok
private def d592 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d592_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 5) d592 = true := rfl
private def d589_l5 : List DesubTree := d592 :: d589_l6
private theorem d589_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 5 d589_l5 = true := checkDesubChildren_cons_of d592_ok d589_l6_ok
private def d593 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 4) d593 = true := rfl
private def d589_l4 : List DesubTree := d593 :: d589_l5
private theorem d589_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 4 d589_l4 = true := checkDesubChildren_cons_of d593_ok d589_l5_ok
private def d594 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d594_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 3) d594 = true := rfl
private def d589_l3 : List DesubTree := d594 :: d589_l4
private theorem d589_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 3 d589_l3 = true := checkDesubChildren_cons_of d594_ok d589_l4_ok
private def d595_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d595_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 6 d595_tl = true := rfl
private def d596 : DesubTree := (DG 1 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 5) d596 = true := rfl
private def d595_l5 : List DesubTree := d596 :: d595_tl
private theorem d595_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 5 d595_l5 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d597 : DesubTree := (DG 1 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 4) d597 = true := rfl
private def d595_l4 : List DesubTree := d597 :: d595_l5
private theorem d595_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 4 d595_l4 = true := checkDesubChildren_cons_of d597_ok d595_l5_ok
private def d598 : DesubTree := (DG 1 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 3) d598 = true := rfl
private def d595_l3 : List DesubTree := d598 :: d595_l4
private theorem d595_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 3 d595_l3 = true := checkDesubChildren_cons_of d598_ok d595_l4_ok
private def d599 : DesubTree := (DG 1 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 2) d599 = true := rfl
private def d595_l2 : List DesubTree := d599 :: d595_l3
private theorem d595_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 2 d595_l2 = true := checkDesubChildren_cons_of d599_ok d595_l3_ok
private def d600 : DesubTree := (DG 1 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 1) d600 = true := rfl
private def d595_l1 : List DesubTree := d600 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 1 d595_l1 = true := checkDesubChildren_cons_of d600_ok d595_l2_ok
private def d601 : DesubTree := (DG 1 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl lst_1118 ((A0.setP 0 2).setS 1 0) d601 = true := rfl
private def d595_l0 : List DesubTree := d601 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1118 (A0.setP 0 2) 1 T 0 d595_l0 = true := checkDesubChildren_cons_of d601_ok d595_l1_ok
private def d595 : DesubTree := BS 1 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 2) d595 = true := checkDesubTree_branchS_of rfl d595_l0_ok
private def d589_l2 : List DesubTree := d595 :: d589_l3
private theorem d589_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 2 d589_l2 = true := checkDesubChildren_cons_of d595_ok d589_l3_ok
private def d602 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d602_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 1) d602 = true := rfl
private def d589_l1 : List DesubTree := d602 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 1 d589_l1 = true := checkDesubChildren_cons_of d602_ok d589_l2_ok
private def d603 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d603_ok : checkDesubTree certSigmaS1Tbl lst_1118 (A0.setP 0 0) d603 = true := rfl
private def d589_l0 : List DesubTree := d603 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1118 A0 0 F 0 d589_l0 = true := checkDesubChildren_cons_of d603_ok d589_l1_ok
private def d589 : DesubTree := BP 0 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS1Tbl lst_1118 A0 d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private def t605 : ShortTree := (PR 4 1)
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F] t605 = true := rfl
private def h607 : HereWit := (HS (SW 642 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_1118 1 [T] h607 = true := rfl
private def h609 : HereWit := (DF 4)
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_1118 1 [F,T] h609 = true := rfl
private def t610 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HS (SW 1119 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1120 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) PF)) PF))) (PR 4 1)) PF)))
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,F,T] t610 = true := rfl
private def t611 : ShortTree := (PR 4 1)
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,F,T] t611 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def h613 : HereWit := (HS (SW 1121 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_1118 1 [T,T] h613 = true := rfl
private def h615 : HereWit := (DF 4)
private theorem h615_ok : checkHereWit certSigmaS1Tbl st_1118 1 [F,T,T] h615 = true := rfl
private def h617 : HereWit := (DF 4)
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_1118 1 [F,F,T,T] h617 = true := rfl
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,F,F,T,T] t618 = true := rfl
private def h620 : HereWit := (HS (SW 1122 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h620_ok : checkHereWit certSigmaS1Tbl st_1118 1 [T,F,F,T,T] h620 = true := rfl
private def t621 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,T,F,F,T,T] t621 = true := rfl
private def t622 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1123 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,T,F,F,T,T] t622 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t622
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,F,F,T,T] t619 = true := checkShortTree_node_of h620_ok t621_ok t622_ok
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,F,T,T] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t623 : ShortTree := (SN (some (HS (SW 1124 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF))) PF) PF)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,F,T,T] t623 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t623
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [F,T,T] t614 = true := checkShortTree_node_of h615_ok t616_ok t623_ok
private def t624 : ShortTree := PF
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,T,T] t624 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t624
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T,T] t612 = true := checkShortTree_node_of h613_ok t614_ok t624_ok
private def t606 : ShortTree := SN (some h607) t608 t612
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [T] t606 = true := checkShortTree_node_of h607_ok t608_ok t612_ok
private def t604 : ShortTree := SN none t605 t606
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1118 1 F [] t604 = true := checkShortTree_node_of rfl t605_ok t606_ok
private theorem st_1118_ok : ∃ st mv, certSigmaS1Tbl.get 1118 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1118) (mv := MF 1 F (LD d589) t604) rfl (checkSigmaMove_freeze_of rfl d589_ok t604_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 1 1) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1119 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1121 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1123 sl16 = true := rfl

private def st_1125 : SState := (SS [(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T]] [] [])] 1)
private def lst_1125 : SState := ⟨st_1125.frags, setBit4 st_1125.lmask 1⟩
private def d625_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d625_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 8 d625_tl = true := rfl
private def d626 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d626_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 7) d626 = true := rfl
private def d625_l7 : List DesubTree := d626 :: d625_tl
private theorem d625_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 7 d625_l7 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d627 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d627_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 6) d627 = true := rfl
private def d625_l6 : List DesubTree := d627 :: d625_l7
private theorem d625_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 6 d625_l6 = true := checkDesubChildren_cons_of d627_ok d625_l7_ok
private def d628 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d628_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 5) d628 = true := rfl
private def d625_l5 : List DesubTree := d628 :: d625_l6
private theorem d625_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 5 d625_l5 = true := checkDesubChildren_cons_of d628_ok d625_l6_ok
private def d629 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)])
private theorem d629_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 4) d629 = true := rfl
private def d625_l4 : List DesubTree := d629 :: d625_l5
private theorem d625_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 4 d625_l4 = true := checkDesubChildren_cons_of d629_ok d625_l5_ok
private def d630_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d630_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 5 d630_tl = true := rfl
private def d631 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d631_ok : checkDesubTree certSigmaS1Tbl lst_1125 ((A0.setP 0 3).setS 1 4) d631 = true := rfl
private def d630_l4 : List DesubTree := d631 :: d630_tl
private theorem d630_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 4 d630_l4 = true := checkDesubChildren_cons_of d631_ok d630_tl_ok
private def d632 : DesubTree := (DG 1 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl lst_1125 ((A0.setP 0 3).setS 1 3) d632 = true := rfl
private def d630_l3 : List DesubTree := d632 :: d630_l4
private theorem d630_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 3 d630_l3 = true := checkDesubChildren_cons_of d632_ok d630_l4_ok
private def d633 : DesubTree := (DG 1 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl lst_1125 ((A0.setP 0 3).setS 1 2) d633 = true := rfl
private def d630_l2 : List DesubTree := d633 :: d630_l3
private theorem d630_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 2 d630_l2 = true := checkDesubChildren_cons_of d633_ok d630_l3_ok
private def d634 : DesubTree := (DG 1 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl lst_1125 ((A0.setP 0 3).setS 1 1) d634 = true := rfl
private def d630_l1 : List DesubTree := d634 :: d630_l2
private theorem d630_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 1 d630_l1 = true := checkDesubChildren_cons_of d634_ok d630_l2_ok
private def d635 : DesubTree := (DG 1 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl lst_1125 ((A0.setP 0 3).setS 1 0) d635 = true := rfl
private def d630_l0 : List DesubTree := d635 :: d630_l1
private theorem d630_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1125 (A0.setP 0 3) 1 T 0 d630_l0 = true := checkDesubChildren_cons_of d635_ok d630_l1_ok
private def d630 : DesubTree := BS 1 d630_l0
private theorem d630_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 3) d630 = true := checkDesubTree_branchS_of rfl d630_l0_ok
private def d625_l3 : List DesubTree := d630 :: d625_l4
private theorem d625_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 3 d625_l3 = true := checkDesubChildren_cons_of d630_ok d625_l4_ok
private def d636 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d636_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 2) d636 = true := rfl
private def d625_l2 : List DesubTree := d636 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 2 d625_l2 = true := checkDesubChildren_cons_of d636_ok d625_l3_ok
private def d637 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d637_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 1) d637 = true := rfl
private def d625_l1 : List DesubTree := d637 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 1 d625_l1 = true := checkDesubChildren_cons_of d637_ok d625_l2_ok
private def d638 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d638_ok : checkDesubTree certSigmaS1Tbl lst_1125 (A0.setP 0 0) d638 = true := rfl
private def d625_l0 : List DesubTree := d638 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1125 A0 0 F 0 d625_l0 = true := checkDesubChildren_cons_of d638_ok d625_l1_ok
private def d625 : DesubTree := BP 0 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS1Tbl lst_1125 A0 d625 = true := checkDesubTree_branchP_of rfl d625_l0_ok
private def h641 : HereWit := (HS (SW 639 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F] h641 = true := rfl
private def h643 : HereWit := (HS (SW 640 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h643_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,F] h643 = true := rfl
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,F] t644 = true := rfl
private def h646 : HereWit := (HS (SW 1126 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,F,T] h646 = true := rfl
private def h648 : HereWit := (DF 4)
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,F,T,F] h648 = true := rfl
private def t649 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 1127 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,T,F,F] t649 = true := rfl
private def t650 : ShortTree := (SN (some (HS (SW 1128 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 1129 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF) PF))) PF) PF))
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,T,F,T] t650 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t650
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,T,F] t647 = true := checkShortTree_node_of h648_ok t649_ok t650_ok
private def t651 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 1130 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,T,T] t651 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t651
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t651_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def h653 : HereWit := (DF 4)
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,T] h653 = true := rfl
private def t654 : ShortTree := (PL 4 1)
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,F] t654 = true := rfl
private def h656 : HereWit := (DF 4)
private theorem h656_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,T,T] h656 = true := rfl
private def h658 : HereWit := (DF 4)
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_1125 1 [F,T,T,F] h658 = true := rfl
private def t659 : ShortTree := (SN (some (HS (SW 1131 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 1132 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF) PF)) PF) PF)))
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,T,F,F] t659 = true := rfl
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,T,F,T] t660 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,T,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,T,T] t661 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t661
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t661_ok
private def t652 : ShortTree := SN (some h653) t654 t655
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F,T] t652 = true := checkShortTree_node_of h653_ok t654_ok t655_ok
private def t640 : ShortTree := SN (some h641) t642 t652
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [F] t640 = true := checkShortTree_node_of h641_ok t642_ok t652_ok
private def h663 : HereWit := (DF 4)
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_1125 1 [T] h663 = true := rfl
private def h665 : HereWit := (HS (SW 1133 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_1125 1 [T,F] h665 = true := rfl
private def h667 : HereWit := (HS (SW 1134 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_1125 1 [T,F,F] h667 = true := rfl
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,F] t668 = true := rfl
private def h670 : HereWit := (DF 4)
private theorem h670_ok : checkHereWit certSigmaS1Tbl st_1125 1 [T,F,F,T] h670 = true := rfl
private def h672 : HereWit := (HS (SW 1135 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_1125 1 [T,F,F,T,F] h672 = true := rfl
private def t673 : ShortTree := (SN (some (HS (SW 1136 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)))
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,T,F,F] t673 = true := rfl
private def t674 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,T,F,T] t674 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t674
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,T,F] t671 = true := checkShortTree_node_of h672_ok t673_ok t674_ok
private def t675 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,T,T] t675 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t675
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F,T] t669 = true := checkShortTree_node_of h670_ok t671_ok t675_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,F] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t676 : ShortTree := (PL 4 1)
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F,T] t676 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t676
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t676_ok
private def t677 : ShortTree := (PL 4 1)
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T,T] t677 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t677
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [T] t662 = true := checkShortTree_node_of h663_ok t664_ok t677_ok
private def t639 : ShortTree := SN none t640 t662
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_1125 1 T [] t639 = true := checkShortTree_node_of rfl t640_ok t662_ok
private theorem st_1125_ok : ∃ st mv, certSigmaS1Tbl.get 1125 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1125) (mv := MF 1 T (LD d625) t639) rfl (checkSigmaMove_freeze_of rfl d625_ok t639_ok)

private def st_1126 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t678 : ShortTree := (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1126 0 F [] t678 = true := rfl
private theorem st_1126_ok : ∃ st mv, certSigmaS1Tbl.get 1126 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1126) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t678) rfl (checkSigmaMove_freeze_of rfl rfl t678_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 2)) (PR 0 0) (PR 2 1))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1127 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1128 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1129 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1130 sl20 = true := rfl

private def st_1131 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t680 : ShortTree := (PL 0 0)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [F] t680 = true := rfl
private def h682 : HereWit := (DF 2)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_1131 0 [T] h682 = true := rfl
private def h684 : HereWit := (HS (SW 1920 1 0 0 0 [1,0,3,4,2]))
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_1131 0 [T,F] h684 = true := rfl
private def h686 : HereWit := (DF 0)
private theorem h686_ok : checkHereWit certSigmaS1Tbl st_1131 0 [T,F,F] h686 = true := rfl
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,F,F] t687 = true := rfl
private def h689 : HereWit := (DF 1)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_1131 0 [T,F,F,T] h689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 2 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,F,T,F] t690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,F,T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,F] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t692 : ShortTree := (PL 2 1)
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F,T] t692 = true := rfl
private def t683 : ShortTree := SN (some h684) t685 t692
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,F] t683 = true := checkShortTree_node_of h684_ok t685_ok t692_ok
private def t693 : ShortTree := (PL 2 1)
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T,T] t693 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t693
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [T] t681 = true := checkShortTree_node_of h682_ok t683_ok t693_ok
private def t679 : ShortTree := SN none t680 t681
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_1131 0 T [] t679 = true := checkShortTree_node_of rfl t680_ok t681_ok
private theorem st_1131_ok : ∃ st mv, certSigmaS1Tbl.get 1131 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1131) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t679) rfl (checkSigmaMove_freeze_of rfl rfl t679_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1132 sl21 = true := rfl

private def st_1133 : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,1] [[T,F]] [] [])] 0)
private def lst_1133 : SState := ⟨st_1133.frags, setBit4 st_1133.lmask 0⟩
private def d694_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d694_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1133 A0 0 T 2 d694_tl = true := rfl
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl lst_1133 (A0.setS 0 1) d695 = true := rfl
private def d694_l1 : List DesubTree := d695 :: d694_tl
private theorem d694_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1133 A0 0 T 1 d694_l1 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl lst_1133 (A0.setS 0 0) d696 = true := rfl
private def d694_l0 : List DesubTree := d696 :: d694_l1
private theorem d694_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1133 A0 0 T 0 d694_l0 = true := checkDesubChildren_cons_of d696_ok d694_l1_ok
private def d694 : DesubTree := BS 0 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS1Tbl lst_1133 A0 d694 = true := checkDesubTree_branchS_of rfl d694_l0_ok
private def t697 : ShortTree := (SN none (SN (some (HS (SW 1208 1 0 0 0 [0,1,2,3,4]))) (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1920 1 0 0 0 [0,1,2,3,4]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 0 0) (PL 1 1)))
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1133 0 T [] t697 = true := rfl
private theorem st_1133_ok : ∃ st mv, certSigmaS1Tbl.get 1133 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1133) (mv := MF 0 T (LD d694) t697) rfl (checkSigmaMove_freeze_of rfl d694_ok t697_ok)

private def st_1134 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,1] [[T,F,F]] [] [])] 0)
private def t699 : ShortTree := (PL 0 0)
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [F] t699 = true := rfl
private def h701 : HereWit := (DF 1)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_1134 0 [T] h701 = true := rfl
private def h703 : HereWit := (DF 0)
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_1134 0 [T,F] h703 = true := rfl
private def h705 : HereWit := (DF 0)
private theorem h705_ok : checkHereWit certSigmaS1Tbl st_1134 0 [T,F,F] h705 = true := rfl
private def t706 : ShortTree := PF
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,F,F] t706 = true := rfl
private def h708 : HereWit := (DF 1)
private theorem h708_ok : checkHereWit certSigmaS1Tbl st_1134 0 [T,F,F,T] h708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,F,T,F] t709 = true := rfl
private def t710 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,F,T,T] t710 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,F,T] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t704 : ShortTree := SN (some h705) t706 t707
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,F] t704 = true := checkShortTree_node_of h705_ok t706_ok t707_ok
private def t711 : ShortTree := (PL 1 1)
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F,T] t711 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t711
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t711_ok
private def t712 : ShortTree := (PL 1 1)
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T,T] t712 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t712
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [T] t700 = true := checkShortTree_node_of h701_ok t702_ok t712_ok
private def t698 : ShortTree := SN none t699 t700
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_1134 0 T [] t698 = true := checkShortTree_node_of rfl t699_ok t700_ok
private theorem st_1134_ok : ∃ st mv, certSigmaS1Tbl.get 1134 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1134) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])) t698) rfl (checkSigmaMove_freeze_of rfl rfl t698_ok)

private def st_1135 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,1] [[T,F,F,T,F]] [] [])] 0)
private def t713 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 0 0) (PL 1 1)))
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_1135 0 T [] t713 = true := rfl
private theorem st_1135_ok : ∃ st mv, certSigmaS1Tbl.get 1135 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1135) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)])) t713) rfl (checkSigmaMove_freeze_of rfl rfl t713_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 1)) (PL 1 1))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1136 sl22 = true := rfl

private def st_1137 : SState := (SS [(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 1)
private def lst_1137 : SState := ⟨st_1137.frags, setBit4 st_1137.lmask 1⟩
private def d714_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d714_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 9 d714_tl = true := rfl
private def d715 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d715_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 8) d715 = true := rfl
private def d714_l8 : List DesubTree := d715 :: d714_tl
private theorem d714_l8_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 8 d714_l8 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 7) d716 = true := rfl
private def d714_l7 : List DesubTree := d716 :: d714_l8
private theorem d714_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 7 d714_l7 = true := checkDesubChildren_cons_of d716_ok d714_l8_ok
private def d717 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d717_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 6) d717 = true := rfl
private def d714_l6 : List DesubTree := d717 :: d714_l7
private theorem d714_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 6 d714_l6 = true := checkDesubChildren_cons_of d717_ok d714_l7_ok
private def d718 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d718_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 5) d718 = true := rfl
private def d714_l5 : List DesubTree := d718 :: d714_l6
private theorem d714_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 5 d714_l5 = true := checkDesubChildren_cons_of d718_ok d714_l6_ok
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 4) d719 = true := rfl
private def d714_l4 : List DesubTree := d719 :: d714_l5
private theorem d714_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 4 d714_l4 = true := checkDesubChildren_cons_of d719_ok d714_l5_ok
private def d720 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d720_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 3) d720 = true := rfl
private def d714_l3 : List DesubTree := d720 :: d714_l4
private theorem d714_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 3 d714_l3 = true := checkDesubChildren_cons_of d720_ok d714_l4_ok
private def d721 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d721_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 2) d721 = true := rfl
private def d714_l2 : List DesubTree := d721 :: d714_l3
private theorem d714_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 2 d714_l2 = true := checkDesubChildren_cons_of d721_ok d714_l3_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 1) d722 = true := rfl
private def d714_l1 : List DesubTree := d722 :: d714_l2
private theorem d714_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 1 d714_l1 = true := checkDesubChildren_cons_of d722_ok d714_l2_ok
private def d723 : DesubTree := (DL 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl lst_1137 (A0.setS 0 0) d723 = true := rfl
private def d714_l0 : List DesubTree := d723 :: d714_l1
private theorem d714_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1137 A0 0 T 0 d714_l0 = true := checkDesubChildren_cons_of d723_ok d714_l1_ok
private def d714 : DesubTree := BS 0 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS1Tbl lst_1137 A0 d714 = true := checkDesubTree_branchS_of rfl d714_l0_ok
private def t725 : ShortTree := (PR 4 1)
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F] t725 = true := rfl
private def h727 : HereWit := (HS (SW 1138 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h727_ok : checkHereWit certSigmaS1Tbl st_1137 1 [T] h727 = true := rfl
private def h729 : HereWit := (DF 4)
private theorem h729_ok : checkHereWit certSigmaS1Tbl st_1137 1 [F,T] h729 = true := rfl
private def t730 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HS (SW 1139 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HS (SW 1140 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) PF)) PF))) (PR 4 1)) PF)))
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F,F,T] t730 = true := rfl
private def t731 : ShortTree := (PR 1 2)
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T,F,T] t731 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F,T] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def h733 : HereWit := (HS (SW 1141 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h733_ok : checkHereWit certSigmaS1Tbl st_1137 1 [T,T] h733 = true := rfl
private def h735 : HereWit := (DF 4)
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_1137 1 [F,T,T] h735 = true := rfl
private def h737 : HereWit := (DF 1)
private theorem h737_ok : checkHereWit certSigmaS1Tbl st_1137 1 [F,F,T,T] h737 = true := rfl
private def t738 : ShortTree := PF
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F,F,F,T,T] t738 = true := rfl
private def t739 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF))
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T,F,F,T,T] t739 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F,F,T,T] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t740 : ShortTree := (SN (some (HS (SW 1142 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) PF)) PF))) PF) PF)
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T,F,T,T] t740 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t740
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [F,T,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t740_ok
private def t741 : ShortTree := PF
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T,T,T] t741 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t741
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T,T] t732 = true := checkShortTree_node_of h733_ok t734_ok t741_ok
private def t726 : ShortTree := SN (some h727) t728 t732
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [T] t726 = true := checkShortTree_node_of h727_ok t728_ok t732_ok
private def t724 : ShortTree := SN none t725 t726
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_1137 1 F [] t724 = true := checkShortTree_node_of rfl t725_ok t726_ok
private theorem st_1137_ok : ∃ st mv, certSigmaS1Tbl.get 1137 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1137) (mv := MF 1 F (LD d714) t724) rfl (checkSigmaMove_freeze_of rfl d714_ok t724_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1138 sl23 = true := rfl

private def st_1139 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] [])] 0)
private def t742 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (PR 2 1))) (PR 0 0)) (PR 0 0)))
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_1139 0 F [] t742 = true := rfl
private theorem st_1139_ok : ∃ st mv, certSigmaS1Tbl.get 1139 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1139) (mv := MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t742) rfl (checkSigmaMove_freeze_of rfl rfl t742_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1140 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1142 sl25 = true := rfl

private def st_1143 : SState := (SS [(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1143 : SState := ⟨st_1143.frags, setBit4 st_1143.lmask 1⟩
private def d743_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d743_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 9 d743_tl = true := rfl
private def d744 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d744_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 8) d744 = true := rfl
private def d743_l8 : List DesubTree := d744 :: d743_tl
private theorem d743_l8_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 8 d743_l8 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 7) d745 = true := rfl
private def d743_l7 : List DesubTree := d745 :: d743_l8
private theorem d743_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 7 d743_l7 = true := checkDesubChildren_cons_of d745_ok d743_l8_ok
private def d746 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d746_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 6) d746 = true := rfl
private def d743_l6 : List DesubTree := d746 :: d743_l7
private theorem d743_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 6 d743_l6 = true := checkDesubChildren_cons_of d746_ok d743_l7_ok
private def d747 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d747_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 5) d747 = true := rfl
private def d743_l5 : List DesubTree := d747 :: d743_l6
private theorem d743_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 5 d743_l5 = true := checkDesubChildren_cons_of d747_ok d743_l6_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 4) d748 = true := rfl
private def d743_l4 : List DesubTree := d748 :: d743_l5
private theorem d743_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 4 d743_l4 = true := checkDesubChildren_cons_of d748_ok d743_l5_ok
private def d749 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d749_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 3) d749 = true := rfl
private def d743_l3 : List DesubTree := d749 :: d743_l4
private theorem d743_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 3 d743_l3 = true := checkDesubChildren_cons_of d749_ok d743_l4_ok
private def d750 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d750_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 2) d750 = true := rfl
private def d743_l2 : List DesubTree := d750 :: d743_l3
private theorem d743_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 2 d743_l2 = true := checkDesubChildren_cons_of d750_ok d743_l3_ok
private def d751 : DesubTree := (DL 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 1) d751 = true := rfl
private def d743_l1 : List DesubTree := d751 :: d743_l2
private theorem d743_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 1 d743_l1 = true := checkDesubChildren_cons_of d751_ok d743_l2_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl lst_1143 (A0.setS 0 0) d752 = true := rfl
private def d743_l0 : List DesubTree := d752 :: d743_l1
private theorem d743_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1143 A0 0 T 0 d743_l0 = true := checkDesubChildren_cons_of d752_ok d743_l1_ok
private def d743 : DesubTree := BS 0 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS1Tbl lst_1143 A0 d743 = true := checkDesubTree_branchS_of rfl d743_l0_ok
private def t753 : ShortTree := (SN none (PR 4 1) (SN (some (HS (SW 1144 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HS (SW 1145 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (PR 5 1) (PR 4 1)) PF))) (PR 1 2)) (PR 5 1)))
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_1143 1 F [] t753 = true := rfl
private theorem st_1143_ok : ∃ st mv, certSigmaS1Tbl.get 1143 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1143) (mv := MF 1 F (LD d743) t753) rfl (checkSigmaMove_freeze_of rfl d743_ok t753_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1144 sl26 = true := rfl

private def st_1145 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 0)
private def t754 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (PR 2 1))) (PR 0 0)) (PR 0 0)))
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_1145 0 F [] t754 = true := rfl
private theorem st_1145_ok : ∃ st mv, certSigmaS1Tbl.get 1145 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1145) (mv := MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t754) rfl (checkSigmaMove_freeze_of rfl rfl t754_ok)

private def st_1146 : SState := (SS [(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1146 : SState := ⟨st_1146.frags, setBit4 st_1146.lmask 1⟩
private def d755_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BP 0 [(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d755_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 6 d755_tl = true := rfl
private def d756 : DesubTree := (DL 3)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 5) d756 = true := rfl
private def d755_l5 : List DesubTree := d756 :: d755_tl
private theorem d755_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 5 d755_l5 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d757 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d757_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 4) d757 = true := rfl
private def d755_l4 : List DesubTree := d757 :: d755_l5
private theorem d755_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 4 d755_l4 = true := checkDesubChildren_cons_of d757_ok d755_l5_ok
private def d758 : DesubTree := (DL 3)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 3) d758 = true := rfl
private def d755_l3 : List DesubTree := d758 :: d755_l4
private theorem d755_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 3 d755_l3 = true := checkDesubChildren_cons_of d758_ok d755_l4_ok
private def d759 : DesubTree := (DL 3)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 2) d759 = true := rfl
private def d755_l2 : List DesubTree := d759 :: d755_l3
private theorem d755_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 2 d755_l2 = true := checkDesubChildren_cons_of d759_ok d755_l3_ok
private def d760 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d760_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 1) d760 = true := rfl
private def d755_l1 : List DesubTree := d760 :: d755_l2
private theorem d755_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 1 d755_l1 = true := checkDesubChildren_cons_of d760_ok d755_l2_ok
private def d761 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d761_ok : checkDesubTree certSigmaS1Tbl lst_1146 (A0.setS 1 0) d761 = true := rfl
private def d755_l0 : List DesubTree := d761 :: d755_l1
private theorem d755_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1146 A0 1 T 0 d755_l0 = true := checkDesubChildren_cons_of d761_ok d755_l1_ok
private def d755 : DesubTree := BS 1 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS1Tbl lst_1146 A0 d755 = true := checkDesubTree_branchS_of rfl d755_l0_ok
private def h764 : HereWit := (HS (SW 2708 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_1146 1 [F] h764 = true := rfl
private def t765 : ShortTree := (PR 1 2)
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,F] t765 = true := rfl
private def h767 : HereWit := (DF 5)
private theorem h767_ok : checkHereWit certSigmaS1Tbl st_1146 1 [T,F] h767 = true := rfl
private def h769 : HereWit := (DF 1)
private theorem h769_ok : checkHereWit certSigmaS1Tbl st_1146 1 [F,T,F] h769 = true := rfl
private def t770 : ShortTree := (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 5 1) (PR 1 2)) PF)))
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,F,T,F] t770 = true := rfl
private def t771 : ShortTree := PF
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,F,T,F] t771 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,T,F] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t772 : ShortTree := (PR 5 1)
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,T,F] t772 = true := rfl
private def t766 : ShortTree := SN (some h767) t768 t772
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,F] t766 = true := checkShortTree_node_of h767_ok t768_ok t772_ok
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def h774 : HereWit := (DF 4)
private theorem h774_ok : checkHereWit certSigmaS1Tbl st_1146 1 [T] h774 = true := rfl
private def h776 : HereWit := (DF 1)
private theorem h776_ok : checkHereWit certSigmaS1Tbl st_1146 1 [F,T] h776 = true := rfl
private def h778 : HereWit := (DF 4)
private theorem h778_ok : checkHereWit certSigmaS1Tbl st_1146 1 [F,F,T] h778 = true := rfl
private def t779 : ShortTree := PF
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,F,F,T] t779 = true := rfl
private def h781 : HereWit := (HD (BP 0 [(DR 3),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 3)]))
private theorem h781_ok : checkHereWit certSigmaS1Tbl st_1146 1 [T,F,F,T] h781 = true := rfl
private def h783 : HereWit := (DF 1)
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_1146 1 [F,T,F,F,T] h783 = true := rfl
private def t784 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))) (PR 5 1) (SL (DF 1)))) PF) PF)))
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,F,T,F,F,T] t784 = true := rfl
private def t785 : ShortTree := PF
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,F,T,F,F,T] t785 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,T,F,F,T] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t786 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,T,F,F,T] t786 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t786
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,F,F,T] t780 = true := checkShortTree_node_of h781_ok t782_ok t786_ok
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t787 : ShortTree := (PR 1 2)
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,F,T] t787 = true := rfl
private def t775 : ShortTree := SN (some h776) t777 t787
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [F,T] t775 = true := checkShortTree_node_of h776_ok t777_ok t787_ok
private def t788 : ShortTree := (PR 4 1)
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T,T] t788 = true := rfl
private def t773 : ShortTree := SN (some h774) t775 t788
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [T] t773 = true := checkShortTree_node_of h774_ok t775_ok t788_ok
private def t762 : ShortTree := SN none t763 t773
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_1146 1 F [] t762 = true := checkShortTree_node_of rfl t763_ok t773_ok
private theorem st_1146_ok : ∃ st mv, certSigmaS1Tbl.get 1146 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1146) (mv := MF 1 F (LD d755) t762) rfl (checkSigmaMove_freeze_of rfl d755_ok t762_ok)

private def st_1147 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def h791 : HereWit := (HS (SW 1921 1 0 0 0 [1,0,3,4,2]))
private theorem h791_ok : checkHereWit certSigmaS1Tbl st_1147 0 [F] h791 = true := rfl
private def h793 : HereWit := (DF 0)
private theorem h793_ok : checkHereWit certSigmaS1Tbl st_1147 0 [F,F] h793 = true := rfl
private def t794 : ShortTree := PF
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,F,F] t794 = true := rfl
private def h796 : HereWit := (DF 1)
private theorem h796_ok : checkHereWit certSigmaS1Tbl st_1147 0 [F,F,T] h796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 2)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,F,T,F] t797 = true := rfl
private def t798 : ShortTree := (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,F,T,T] t798 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t798
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,F,T] t795 = true := checkShortTree_node_of h796_ok t797_ok t798_ok
private def t792 : ShortTree := SN (some h793) t794 t795
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t795_ok
private def t799 : ShortTree := (PL 0 0)
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F,T] t799 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t799
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [F] t790 = true := checkShortTree_node_of h791_ok t792_ok t799_ok
private def t800 : ShortTree := (PL 0 0)
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [T] t800 = true := rfl
private def t789 : ShortTree := SN none t790 t800
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_1147 0 T [] t789 = true := checkShortTree_node_of rfl t790_ok t800_ok
private theorem st_1147_ok : ∃ st mv, certSigmaS1Tbl.get 1147 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1147) (mv := MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t789) rfl (checkSigmaMove_freeze_of rfl rfl t789_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1148 sl27 = true := rfl

private def st_1149 : SState := (SS [(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1149 : SState := ⟨st_1149.frags, setBit4 st_1149.lmask 1⟩
private def d801_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d801_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 6 d801_tl = true := rfl
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 5) d802 = true := rfl
private def d801_l5 : List DesubTree := d802 :: d801_tl
private theorem d801_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 5 d801_l5 = true := checkDesubChildren_cons_of d802_ok d801_tl_ok
private def d803 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d803_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 4) d803 = true := rfl
private def d801_l4 : List DesubTree := d803 :: d801_l5
private theorem d801_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 4 d801_l4 = true := checkDesubChildren_cons_of d803_ok d801_l5_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 3) d804 = true := rfl
private def d801_l3 : List DesubTree := d804 :: d801_l4
private theorem d801_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 3 d801_l3 = true := checkDesubChildren_cons_of d804_ok d801_l4_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 2) d805 = true := rfl
private def d801_l2 : List DesubTree := d805 :: d801_l3
private theorem d801_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 2 d801_l2 = true := checkDesubChildren_cons_of d805_ok d801_l3_ok
private def d806 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d806_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 1) d806 = true := rfl
private def d801_l1 : List DesubTree := d806 :: d801_l2
private theorem d801_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 1 d801_l1 = true := checkDesubChildren_cons_of d806_ok d801_l2_ok
private def d807 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d807_ok : checkDesubTree certSigmaS1Tbl lst_1149 (A0.setS 0 0) d807 = true := rfl
private def d801_l0 : List DesubTree := d807 :: d801_l1
private theorem d801_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1149 A0 0 T 0 d801_l0 = true := checkDesubChildren_cons_of d807_ok d801_l1_ok
private def d801 : DesubTree := BS 0 d801_l0
private theorem d801_ok : checkDesubTree certSigmaS1Tbl lst_1149 A0 d801 = true := checkDesubTree_branchS_of rfl d801_l0_ok
private def t809 : ShortTree := (SN (some (HS (SW 1150 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (HS (SW 1151 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 1)) PF))) PF) (PR 1 2)))
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [F] t809 = true := rfl
private def h811 : HereWit := (DF 1)
private theorem h811_ok : checkHereWit certSigmaS1Tbl st_1149 1 [T] h811 = true := rfl
private def h813 : HereWit := (DF 4)
private theorem h813_ok : checkHereWit certSigmaS1Tbl st_1149 1 [F,T] h813 = true := rfl
private def h815 : HereWit := (DF 4)
private theorem h815_ok : checkHereWit certSigmaS1Tbl st_1149 1 [F,F,T] h815 = true := rfl
private def t816 : ShortTree := PF
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [F,F,F,T] t816 = true := rfl
private def h818 : HereWit := (HS (SW 1152 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h818_ok : checkHereWit certSigmaS1Tbl st_1149 1 [T,F,F,T] h818 = true := rfl
private def t819 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (HS (SW 1153 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [F,T,F,F,T] t819 = true := rfl
private def t820 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (DF 4)) PF) (PR 4 1))) PF) PF)) PF)
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [T,T,F,F,T] t820 = true := rfl
private def t817 : ShortTree := SN (some h818) t819 t820
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [T,F,F,T] t817 = true := checkShortTree_node_of h818_ok t819_ok t820_ok
private def t814 : ShortTree := SN (some h815) t816 t817
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [F,F,T] t814 = true := checkShortTree_node_of h815_ok t816_ok t817_ok
private def t821 : ShortTree := (PR 4 1)
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [T,F,T] t821 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t821
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [F,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t821_ok
private def t822 : ShortTree := (PR 1 2)
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [T,T] t822 = true := rfl
private def t810 : ShortTree := SN (some h811) t812 t822
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [T] t810 = true := checkShortTree_node_of h811_ok t812_ok t822_ok
private def t808 : ShortTree := SN none t809 t810
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_1149 1 F [] t808 = true := checkShortTree_node_of rfl t809_ok t810_ok
private theorem st_1149_ok : ∃ st mv, certSigmaS1Tbl.get 1149 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1149) (mv := MF 1 F (LD d801) t808) rfl (checkSigmaMove_freeze_of rfl d801_ok t808_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 1) (PR 0 0)) (PR 2 1)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1150 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1151 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1152 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1153 sl31 = true := rfl

theorem sigmaS1P11_ok :
    ∀ i, 1048 ≤ i → i < 1154 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1098
  · 
    by_cases h1 : i < 1073
    · 
      by_cases h2 : i < 1060
      · 
        by_cases h3 : i < 1054
        · 
          by_cases h4 : i < 1051
          · 
            by_cases h5 : i < 1049
            · exact (by omega : 1048 = i) ▸ st_1048_ok
            · 
              by_cases h6 : i < 1050
              · exact (by omega : 1049 = i) ▸ st_1049_ok
              · exact (by omega : 1050 = i) ▸ st_1050_ok
          · 
            by_cases h7 : i < 1052
            · exact (by omega : 1051 = i) ▸ st_1051_ok
            · 
              by_cases h8 : i < 1053
              · exact (by omega : 1052 = i) ▸ st_1052_ok
              · exact (by omega : 1053 = i) ▸ st_1053_ok
        · 
          by_cases h9 : i < 1057
          · 
            by_cases h10 : i < 1055
            · exact (by omega : 1054 = i) ▸ st_1054_ok
            · 
              by_cases h11 : i < 1056
              · exact (by omega : 1055 = i) ▸ st_1055_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1057; omega)
          · 
            by_cases h12 : i < 1058
            · exact (by omega : 1057 = i) ▸ st_1057_ok
            · 
              by_cases h13 : i < 1059
              · exact (by omega : 1058 = i) ▸ st_1058_ok
              · exact (by omega : 1059 = i) ▸ st_1059_ok
      · 
        by_cases h14 : i < 1066
        · 
          by_cases h15 : i < 1063
          · 
            by_cases h16 : i < 1061
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1061; omega)
            · 
              by_cases h17 : i < 1062
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1062; omega)
              · exact (by omega : 1062 = i) ▸ st_1062_ok
          · 
            by_cases h18 : i < 1064
            · exact (by omega : 1063 = i) ▸ st_1063_ok
            · 
              by_cases h19 : i < 1065
              · exact (by omega : 1064 = i) ▸ st_1064_ok
              · exact (by omega : 1065 = i) ▸ st_1065_ok
        · 
          by_cases h20 : i < 1069
          · 
            by_cases h21 : i < 1067
            · exact (by omega : 1066 = i) ▸ st_1066_ok
            · 
              by_cases h22 : i < 1068
              · exact (by omega : 1067 = i) ▸ st_1067_ok
              · exact (by omega : 1068 = i) ▸ st_1068_ok
          · 
            by_cases h23 : i < 1071
            · 
              by_cases h24 : i < 1070
              · exact (by omega : 1069 = i) ▸ st_1069_ok
              · exact (by omega : 1070 = i) ▸ st_1070_ok
            · 
              by_cases h25 : i < 1072
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1072; omega)
              · exact (by omega : 1072 = i) ▸ st_1072_ok
    · 
      by_cases h26 : i < 1085
      · 
        by_cases h27 : i < 1079
        · 
          by_cases h28 : i < 1076
          · 
            by_cases h29 : i < 1074
            · exact (by omega : 1073 = i) ▸ st_1073_ok
            · 
              by_cases h30 : i < 1075
              · exact (by omega : 1074 = i) ▸ st_1074_ok
              · exact (by omega : 1075 = i) ▸ st_1075_ok
          · 
            by_cases h31 : i < 1077
            · exact (by omega : 1076 = i) ▸ st_1076_ok
            · 
              by_cases h32 : i < 1078
              · exact (by omega : 1077 = i) ▸ st_1077_ok
              · exact (by omega : 1078 = i) ▸ st_1078_ok
        · 
          by_cases h33 : i < 1082
          · 
            by_cases h34 : i < 1080
            · exact (by omega : 1079 = i) ▸ st_1079_ok
            · 
              by_cases h35 : i < 1081
              · exact (by omega : 1080 = i) ▸ st_1080_ok
              · exact (by omega : 1081 = i) ▸ st_1081_ok
          · 
            by_cases h36 : i < 1083
            · exact (by omega : 1082 = i) ▸ st_1082_ok
            · 
              by_cases h37 : i < 1084
              · exact (by omega : 1083 = i) ▸ st_1083_ok
              · exact (by omega : 1084 = i) ▸ st_1084_ok
      · 
        by_cases h38 : i < 1091
        · 
          by_cases h39 : i < 1088
          · 
            by_cases h40 : i < 1086
            · exact (by omega : 1085 = i) ▸ st_1085_ok
            · 
              by_cases h41 : i < 1087
              · exact (by omega : 1086 = i) ▸ st_1086_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1088; omega)
          · 
            by_cases h42 : i < 1089
            · exact (by omega : 1088 = i) ▸ st_1088_ok
            · 
              by_cases h43 : i < 1090
              · exact (by omega : 1089 = i) ▸ st_1089_ok
              · exact (by omega : 1090 = i) ▸ st_1090_ok
        · 
          by_cases h44 : i < 1094
          · 
            by_cases h45 : i < 1092
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1092; omega)
            · 
              by_cases h46 : i < 1093
              · exact (by omega : 1092 = i) ▸ st_1092_ok
              · exact (by omega : 1093 = i) ▸ st_1093_ok
          · 
            by_cases h47 : i < 1096
            · 
              by_cases h48 : i < 1095
              · exact (by omega : 1094 = i) ▸ st_1094_ok
              · exact (by omega : 1095 = i) ▸ st_1095_ok
            · 
              by_cases h49 : i < 1097
              · exact (by omega : 1096 = i) ▸ st_1096_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1098; omega)
  · 
    by_cases h50 : i < 1128
    · 
      by_cases h51 : i < 1112
      · 
        by_cases h52 : i < 1105
        · 
          by_cases h53 : i < 1101
          · 
            by_cases h54 : i < 1099
            · exact (by omega : 1098 = i) ▸ st_1098_ok
            · 
              by_cases h55 : i < 1100
              · exact (by omega : 1099 = i) ▸ st_1099_ok
              · exact (by omega : 1100 = i) ▸ st_1100_ok
          · 
            by_cases h56 : i < 1103
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1103; omega)
            · 
              by_cases h57 : i < 1104
              · exact (by omega : 1103 = i) ▸ st_1103_ok
              · exact (by omega : 1104 = i) ▸ st_1104_ok
        · 
          by_cases h58 : i < 1108
          · 
            by_cases h59 : i < 1106
            · exact (by omega : 1105 = i) ▸ st_1105_ok
            · 
              by_cases h60 : i < 1107
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1107; omega)
              · exact (by omega : 1107 = i) ▸ st_1107_ok
          · 
            by_cases h61 : i < 1109
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1109; omega)
            · 
              by_cases h62 : i < 1111
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1111; omega)
              · exact (by omega : 1111 = i) ▸ st_1111_ok
      · 
        by_cases h63 : i < 1118
        · 
          by_cases h64 : i < 1115
          · 
            by_cases h65 : i < 1113
            · exact (by omega : 1112 = i) ▸ st_1112_ok
            · 
              by_cases h66 : i < 1114
              · exact (by omega : 1113 = i) ▸ st_1113_ok
              · exact (by omega : 1114 = i) ▸ st_1114_ok
          · 
            by_cases h67 : i < 1116
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1116; omega)
            · 
              by_cases h68 : i < 1117
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1117; omega)
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1118; omega)
        · 
          by_cases h69 : i < 1123
          · 
            by_cases h70 : i < 1119
            · exact (by omega : 1118 = i) ▸ st_1118_ok
            · 
              by_cases h71 : i < 1121
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1121; omega)
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1123; omega)
          · 
            by_cases h72 : i < 1126
            · 
              by_cases h73 : i < 1125
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1125; omega)
              · exact (by omega : 1125 = i) ▸ st_1125_ok
            · 
              by_cases h74 : i < 1127
              · exact (by omega : 1126 = i) ▸ st_1126_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1128; omega)
    · 
      by_cases h75 : i < 1140
      · 
        by_cases h76 : i < 1134
        · 
          by_cases h77 : i < 1131
          · 
            by_cases h78 : i < 1129
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1129; omega)
            · 
              by_cases h79 : i < 1130
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1130; omega)
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1131; omega)
          · 
            by_cases h80 : i < 1132
            · exact (by omega : 1131 = i) ▸ st_1131_ok
            · 
              by_cases h81 : i < 1133
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1133; omega)
              · exact (by omega : 1133 = i) ▸ st_1133_ok
        · 
          by_cases h82 : i < 1137
          · 
            by_cases h83 : i < 1135
            · exact (by omega : 1134 = i) ▸ st_1134_ok
            · 
              by_cases h84 : i < 1136
              · exact (by omega : 1135 = i) ▸ st_1135_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1137; omega)
          · 
            by_cases h85 : i < 1138
            · exact (by omega : 1137 = i) ▸ st_1137_ok
            · 
              by_cases h86 : i < 1139
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1139; omega)
              · exact (by omega : 1139 = i) ▸ st_1139_ok
      · 
        by_cases h87 : i < 1147
        · 
          by_cases h88 : i < 1144
          · 
            by_cases h89 : i < 1142
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1142; omega)
            · 
              by_cases h90 : i < 1143
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1143; omega)
              · exact (by omega : 1143 = i) ▸ st_1143_ok
          · 
            by_cases h91 : i < 1145
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1145; omega)
            · 
              by_cases h92 : i < 1146
              · exact (by omega : 1145 = i) ▸ st_1145_ok
              · exact (by omega : 1146 = i) ▸ st_1146_ok
        · 
          by_cases h93 : i < 1150
          · 
            by_cases h94 : i < 1148
            · exact (by omega : 1147 = i) ▸ st_1147_ok
            · 
              by_cases h95 : i < 1149
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1149; omega)
              · exact (by omega : 1149 = i) ▸ st_1149_ok
          · 
            by_cases h96 : i < 1152
            · 
              by_cases h97 : i < 1151
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1151; omega)
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1152; omega)
            · 
              by_cases h98 : i < 1153
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1153; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1154; omega)

end SigmaS1P11

end XYXAvoid
