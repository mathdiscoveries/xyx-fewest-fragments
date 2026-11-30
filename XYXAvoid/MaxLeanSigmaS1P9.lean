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
# Pure-Kernel `W_sigma` Verification Part 9 for `S1` (states 705..878)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P9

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

private def st_705 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F])] 0)
private def t1 : ShortTree := (PL 0 0)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_705 0 T [F] t1 = true := rfl
private def h3 : HereWit := (HS (SW 1325 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_705 0 [T] h3 = true := rfl
private def h5 : HereWit := (DF 0)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_705 0 [T,F] h5 = true := rfl
private def h7 : HereWit := (DF 0)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_705 0 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,F,F] t8 = true := rfl
private def h10 : HereWit := (DF 0)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_705 0 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,F,T,F] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,F,T,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PL 0 0)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PL 0 0)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_705 0 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_705 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_705_ok : ∃ st mv, certSigmaS1Tbl.get 705 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_705) (mv := MF 0 T (LS (SW 1324 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 1326 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 706 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 1327 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 707 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1328 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 708 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 1329 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 709 sl3 = true := rfl

private def st_710 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F])] 0)
private def t16 : ShortTree := (PR 0 0)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_710 0 F [F] t16 = true := rfl
private def h18 : HereWit := (DF 0)
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_710 0 [T] h18 = true := rfl
private def h20 : HereWit := (DF 0)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_710 0 [F,T] h20 = true := rfl
private def h22 : HereWit := (DF 0)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_710 0 [F,F,T] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_710 0 F [F,F,F,T] t23 = true := rfl
private def h25 : HereWit := (HS (SW 1331 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_710 0 [T,F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_710 0 F [F,T,F,F,T] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1332 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_710 0 F [T,T,F,F,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_710 0 F [T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_710 0 F [F,F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := (PR 0 0)
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_710 0 F [T,F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_710 0 F [F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := (PR 0 0)
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_710 0 F [T,T] t29 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t29
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_710 0 F [T] t17 = true := checkShortTree_node_of h18_ok t19_ok t29_ok
private def t15 : ShortTree := SN none t16 t17
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_710 0 F [] t15 = true := checkShortTree_node_of rfl t16_ok t17_ok
private theorem st_710_ok : ∃ st mv, certSigmaS1Tbl.get 710 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_710) (mv := MF 0 F (LS (SW 1330 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def st_711 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F])] 0)
private def t31 : ShortTree := (PL 0 0)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_711 0 T [F] t31 = true := rfl
private def h33 : HereWit := (DF 0)
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_711 0 [T] h33 = true := rfl
private def h35 : HereWit := (HS (SW 1303 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_711 0 [T,F] h35 = true := rfl
private def h37 : HereWit := (DF 0)
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_711 0 [T,F,F] h37 = true := rfl
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,F,F] t38 = true := rfl
private def h40 : HereWit := (DF 0)
private theorem h40_ok : checkHereWit certSigmaS1Tbl st_711 0 [T,F,F,T] h40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1334 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,F,T,F] t41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,F,T,T] t42 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t42
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,F,T] t39 = true := checkShortTree_node_of h40_ok t41_ok t42_ok
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t43 : ShortTree := (PL 0 0)
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F,T] t43 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t43
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t43_ok
private def t44 : ShortTree := (PL 0 0)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T,T] t44 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t44
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_711 0 T [T] t32 = true := checkShortTree_node_of h33_ok t34_ok t44_ok
private def t30 : ShortTree := SN none t31 t32
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_711 0 T [] t30 = true := checkShortTree_node_of rfl t31_ok t32_ok
private theorem st_711_ok : ∃ st mv, certSigmaS1Tbl.get 711 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_711) (mv := MF 0 T (LS (SW 1333 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_712 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F])] 0)
private def t46 : ShortTree := (PL 0 0)
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_712 0 T [F] t46 = true := rfl
private def h48 : HereWit := (HS (SW 1336 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_712 0 [T] h48 = true := rfl
private def h50 : HereWit := (DF 0)
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_712 0 [T,F] h50 = true := rfl
private def h52 : HereWit := (DF 0)
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_712 0 [T,F,F] h52 = true := rfl
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,F,F] t53 = true := rfl
private def h55 : HereWit := (DF 0)
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_712 0 [T,F,F,T] h55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1337 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,F,T,F] t56 = true := rfl
private def t57 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,F,T,T] t57 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,F,T] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t58 : ShortTree := (PL 0 0)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F,T] t58 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t58
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t58_ok
private def t59 : ShortTree := (PL 0 0)
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T,T] t59 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t59
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_712 0 T [T] t47 = true := checkShortTree_node_of h48_ok t49_ok t59_ok
private def t45 : ShortTree := SN none t46 t47
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_712 0 T [] t45 = true := checkShortTree_node_of rfl t46_ok t47_ok
private theorem st_712_ok : ∃ st mv, certSigmaS1Tbl.get 712 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_712) (mv := MF 0 T (LS (SW 1335 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 1338 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 713 sl4 = true := rfl

private def st_714 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F])] 0)
private def h62 : HereWit := (DF 0)
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_714 0 [F] h62 = true := rfl
private def t63 : ShortTree := (PR 0 0)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_714 0 F [F,F] t63 = true := rfl
private def h65 : HereWit := (DF 0)
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_714 0 [T,F] h65 = true := rfl
private def t66 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1308 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1319 1 2 0 0 [2,0,4,3,5,6,1])))) PF))) (PR 0 0)) PF))) PF)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_714 0 F [F,T,F] t66 = true := rfl
private def t67 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1340 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_714 0 F [T,T,F] t67 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_714 0 F [T,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t61 : ShortTree := SN (some h62) t63 t64
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_714 0 F [F] t61 = true := checkShortTree_node_of h62_ok t63_ok t64_ok
private def t68 : ShortTree := (PR 0 0)
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_714 0 F [T] t68 = true := rfl
private def t60 : ShortTree := SN none t61 t68
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_714 0 F [] t60 = true := checkShortTree_node_of rfl t61_ok t68_ok
private theorem st_714_ok : ∃ st mv, certSigmaS1Tbl.get 714 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_714) (mv := MF 0 F (LS (SW 1339 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t60) rfl (checkSigmaMove_freeze_of rfl rfl t60_ok)

private def st_715 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F])] 0)
private def t70 : ShortTree := (PL 0 0)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_715 0 T [F] t70 = true := rfl
private def h72 : HereWit := (DF 0)
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_715 0 [T] h72 = true := rfl
private def t73 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1342 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_715 0 T [T,F] t73 = true := rfl
private def h75 : HereWit := (DF 0)
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_715 0 [T,T] h75 = true := rfl
private def t76 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1343 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1344 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_715 0 T [T,T,F] t76 = true := rfl
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_715 0 T [T,T,T] t77 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_715 0 T [T,T] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_715 0 T [T] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t69 : ShortTree := SN none t70 t71
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_715 0 T [] t69 = true := checkShortTree_node_of rfl t70_ok t71_ok
private theorem st_715_ok : ∃ st mv, certSigmaS1Tbl.get 715 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_715) (mv := MF 0 T (LS (SW 1341 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t69) rfl (checkSigmaMove_freeze_of rfl rfl t69_ok)

private def st_716 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F])] 0)
private def h80 : HereWit := (DF 0)
private theorem h80_ok : checkHereWit certSigmaS1Tbl st_716 0 [F] h80 = true := rfl
private def t81 : ShortTree := (PR 0 0)
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_716 0 F [F,F] t81 = true := rfl
private def h83 : HereWit := (DF 0)
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_716 0 [T,F] h83 = true := rfl
private def t84 : ShortTree := (PR 0 0)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_716 0 F [F,T,F] t84 = true := rfl
private def h86 : HereWit := (DF 0)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_716 0 [T,T,F] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1334 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_716 0 F [F,T,T,F] t87 = true := rfl
private def t88 : ShortTree := PF
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_716 0 F [T,T,T,F] t88 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_716 0 F [T,T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_716 0 F [T,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t79 : ShortTree := SN (some h80) t81 t82
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_716 0 F [F] t79 = true := checkShortTree_node_of h80_ok t81_ok t82_ok
private def t89 : ShortTree := (PR 0 0)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_716 0 F [T] t89 = true := rfl
private def t78 : ShortTree := SN none t79 t89
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_716 0 F [] t78 = true := checkShortTree_node_of rfl t79_ok t89_ok
private theorem st_716_ok : ∃ st mv, certSigmaS1Tbl.get 716 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_716) (mv := MF 0 F (LS (SW 1345 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t78) rfl (checkSigmaMove_freeze_of rfl rfl t78_ok)

private def st_717 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F])] 0)
private def t91 : ShortTree := (PR 0 0)
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_717 0 F [F] t91 = true := rfl
private def h93 : HereWit := (DF 0)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_717 0 [T] h93 = true := rfl
private def t94 : ShortTree := (PR 0 0)
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_717 0 F [F,T] t94 = true := rfl
private def h96 : HereWit := (DF 0)
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_717 0 [T,T] h96 = true := rfl
private def h98 : HereWit := (DF 0)
private theorem h98_ok : checkHereWit certSigmaS1Tbl st_717 0 [F,T,T] h98 = true := rfl
private def h100 : HereWit := (DF 0)
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_717 0 [F,F,T,T] h100 = true := rfl
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_717 0 F [F,F,F,T,T] t101 = true := rfl
private def t102 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1347 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_717 0 F [T,F,F,T,T] t102 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_717 0 F [F,F,T,T] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def t103 : ShortTree := (PR 0 0)
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_717 0 F [T,F,T,T] t103 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t103
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_717 0 F [F,T,T] t97 = true := checkShortTree_node_of h98_ok t99_ok t103_ok
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_717 0 F [T,T,T] t104 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t104
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_717 0 F [T,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t104_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_717 0 F [T] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t90 : ShortTree := SN none t91 t92
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_717 0 F [] t90 = true := checkShortTree_node_of rfl t91_ok t92_ok
private theorem st_717_ok : ∃ st mv, certSigmaS1Tbl.get 717 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_717) (mv := MF 0 F (LS (SW 1346 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t90) rfl (checkSigmaMove_freeze_of rfl rfl t90_ok)

private def st_718 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h107 : HereWit := (DF 0)
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_718 0 [F] h107 = true := rfl
private def t108 : ShortTree := (PR 0 0)
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_718 0 F [F,F] t108 = true := rfl
private def h110 : HereWit := (DF 0)
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_718 0 [T,F] h110 = true := rfl
private def t111 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1320 1 2 0 0 [0,2,3,4,5,1,6])))) PF))) (PR 0 0)) PF))) PF)
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_718 0 F [F,T,F] t111 = true := rfl
private def t112 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1340 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_718 0 F [T,T,F] t112 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t112
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_718 0 F [T,F] t109 = true := checkShortTree_node_of h110_ok t111_ok t112_ok
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_718 0 F [F] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t113 : ShortTree := (PR 0 0)
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_718 0 F [T] t113 = true := rfl
private def t105 : ShortTree := SN none t106 t113
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_718 0 F [] t105 = true := checkShortTree_node_of rfl t106_ok t113_ok
private theorem st_718_ok : ∃ st mv, certSigmaS1Tbl.get 718 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_718) (mv := MF 0 F (LS (SW 1348 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t105) rfl (checkSigmaMove_freeze_of rfl rfl t105_ok)

private def st_719 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F])] 0)
private def t114 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1350 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_719 0 F [] t114 = true := rfl
private theorem st_719_ok : ∃ st mv, certSigmaS1Tbl.get 719 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_719) (mv := MF 0 F (LS (SW 1349 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t114) rfl (checkSigmaMove_freeze_of rfl rfl t114_ok)

private def st_720 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t116 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1309 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF) (PR 0 0)))
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_720 0 F [F] t116 = true := rfl
private def t117 : ShortTree := (PR 0 0)
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_720 0 F [T] t117 = true := rfl
private def t115 : ShortTree := SN none t116 t117
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_720 0 F [] t115 = true := checkShortTree_node_of rfl t116_ok t117_ok
private theorem st_720_ok : ∃ st mv, certSigmaS1Tbl.get 720 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_720) (mv := MF 0 F (LS (SW 1351 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t115) rfl (checkSigmaMove_freeze_of rfl rfl t115_ok)

private def st_721 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t119 : ShortTree := (PL 0 0)
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_721 0 T [F] t119 = true := rfl
private def h121 : HereWit := (DF 0)
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_721 0 [T] h121 = true := rfl
private def t122 : ShortTree := (PL 0 0)
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_721 0 T [T,F] t122 = true := rfl
private def h124 : HereWit := (DF 0)
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_721 0 [T,T] h124 = true := rfl
private def t125 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1353 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1354 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_721 0 T [T,T,F] t125 = true := rfl
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_721 0 T [T,T,T] t126 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_721 0 T [T,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_721 0 T [T] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def t118 : ShortTree := SN none t119 t120
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_721 0 T [] t118 = true := checkShortTree_node_of rfl t119_ok t120_ok
private theorem st_721_ok : ∃ st mv, certSigmaS1Tbl.get 721 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_721) (mv := MF 0 T (LS (SW 1352 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t118) rfl (checkSigmaMove_freeze_of rfl rfl t118_ok)

private def st_722 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F] [F,T])] 0)
private def h129 : HereWit := (DF 0)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_722 0 [F] h129 = true := rfl
private def t130 : ShortTree := (PR 0 0)
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_722 0 F [F,F] t130 = true := rfl
private def h132 : HereWit := (DF 0)
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_722 0 [T,F] h132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1316 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_722 0 F [F,T,F] t133 = true := rfl
private def h135 : HereWit := (HS (SW 1322 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h135_ok : checkHereWit certSigmaS1Tbl st_722 0 [T,T,F] h135 = true := rfl
private def h137 : HereWit := (HS (SW 1325 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h137_ok : checkHereWit certSigmaS1Tbl st_722 0 [F,T,T,F] h137 = true := rfl
private def t138 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1336 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_722 0 F [F,F,T,T,F] t138 = true := rfl
private def t139 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 1 1))) PF) PF)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_722 0 F [T,F,T,T,F] t139 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t139
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_722 0 F [F,T,T,F] t136 = true := checkShortTree_node_of h137_ok t138_ok t139_ok
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_722 0 F [T,T,T,F] t140 = true := rfl
private def t134 : ShortTree := SN (some h135) t136 t140
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_722 0 F [T,T,F] t134 = true := checkShortTree_node_of h135_ok t136_ok t140_ok
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_722 0 F [T,F] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_722 0 F [F] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t141 : ShortTree := (PR 1 1)
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_722 0 F [T] t141 = true := rfl
private def t127 : ShortTree := SN none t128 t141
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_722 0 F [] t127 = true := checkShortTree_node_of rfl t128_ok t141_ok
private theorem st_722_ok : ∃ st mv, certSigmaS1Tbl.get 722 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_722) (mv := MF 0 F (LS (SW 1355 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t127) rfl (checkSigmaMove_freeze_of rfl rfl t127_ok)

private def st_723 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F] [F,F,T])] 0)
private def t143 : ShortTree := (PR 0 0)
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F] t143 = true := rfl
private def h145 : HereWit := (DF 0)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_723 0 [T] h145 = true := rfl
private def t146 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (HS (SW 1357 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F,T] t146 = true := rfl
private def h148 : HereWit := (HS (SW 1358 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h148_ok : checkHereWit certSigmaS1Tbl st_723 0 [T,T] h148 = true := rfl
private def h150 : HereWit := (HS (SW 1359 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h150_ok : checkHereWit certSigmaS1Tbl st_723 0 [F,T,T] h150 = true := rfl
private def h152 : HereWit := (DF 0)
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_723 0 [F,F,T,T] h152 = true := rfl
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F,F,F,T,T] t153 = true := rfl
private def h155 : HereWit := (DF 0)
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_723 0 [T,F,F,T,T] h155 = true := rfl
private def t156 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F,T,F,F,T,T] t156 = true := rfl
private def t157 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1360 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 1)))) PF) PF)) PF)
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T,T,F,F,T,T] t157 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t157
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T,F,F,T,T] t154 = true := checkShortTree_node_of h155_ok t156_ok t157_ok
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F,F,T,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t158 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) PF) (PR 1 1))) PF) PF)
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T,F,T,T] t158 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t158
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_723 0 F [F,T,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t158_ok
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T,T,T] t159 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t159
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t159_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_723 0 F [T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t142 : ShortTree := SN none t143 t144
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_723 0 F [] t142 = true := checkShortTree_node_of rfl t143_ok t144_ok
private theorem st_723_ok : ∃ st mv, certSigmaS1Tbl.get 723 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_723) (mv := MF 0 F (LS (SW 1356 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def st_724 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T])] 0)
private def h162 : HereWit := (DF 0)
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_724 0 [F] h162 = true := rfl
private def t163 : ShortTree := (PR 0 0)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_724 0 F [F,F] t163 = true := rfl
private def h165 : HereWit := (DF 0)
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_724 0 [T,F] h165 = true := rfl
private def t166 : ShortTree := (PR 0 0)
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_724 0 F [F,T,F] t166 = true := rfl
private def h168 : HereWit := (DF 0)
private theorem h168_ok : checkHereWit certSigmaS1Tbl st_724 0 [T,T,F] h168 = true := rfl
private def t169 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (HS (SW 1331 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_724 0 F [F,T,T,F] t169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_724 0 F [T,T,T,F] t170 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_724 0 F [T,T,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_724 0 F [T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_724 0 F [F] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t171 : ShortTree := (PR 0 0)
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_724 0 F [T] t171 = true := rfl
private def t160 : ShortTree := SN none t161 t171
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_724 0 F [] t160 = true := checkShortTree_node_of rfl t161_ok t171_ok
private theorem st_724_ok : ∃ st mv, certSigmaS1Tbl.get 724 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_724) (mv := MF 0 F (LS (SW 1361 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t160) rfl (checkSigmaMove_freeze_of rfl rfl t160_ok)

private def st_725 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T])] 0)
private def t173 : ShortTree := (PL 0 0)
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_725 0 T [F] t173 = true := rfl
private def h175 : HereWit := (DF 0)
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_725 0 [T] h175 = true := rfl
private def t176 : ShortTree := (PL 0 0)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,F] t176 = true := rfl
private def h178 : HereWit := (DF 0)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_725 0 [T,T] h178 = true := rfl
private def h180 : HereWit := (DF 0)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_725 0 [T,T,F] h180 = true := rfl
private def h182 : HereWit := (DF 0)
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_725 0 [T,T,F,F] h182 = true := rfl
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,F,F] t183 = true := rfl
private def h185 : HereWit := (DF 0)
private theorem h185_ok : checkHereWit certSigmaS1Tbl st_725 0 [T,T,F,F,T] h185 = true := rfl
private def t186 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1363 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF)))
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,F,T,F] t186 = true := rfl
private def t187 : ShortTree := (SN (some (HS (SW 1364 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,F,T,T] t187 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t187
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,F,T] t184 = true := checkShortTree_node_of h185_ok t186_ok t187_ok
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,F] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F,T] t188 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t188
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t188_ok
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T,T] t189 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t189
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t189_ok
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_725 0 T [T] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t172 : ShortTree := SN none t173 t174
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_725 0 T [] t172 = true := checkShortTree_node_of rfl t173_ok t174_ok
private theorem st_725_ok : ∃ st mv, certSigmaS1Tbl.get 725 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_725) (mv := MF 0 T (LS (SW 1362 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t172) rfl (checkSigmaMove_freeze_of rfl rfl t172_ok)

private def st_726 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T])] 0)
private def t191 : ShortTree := (PL 0 0)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_726 0 T [F] t191 = true := rfl
private def h193 : HereWit := (DF 0)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_726 0 [T] h193 = true := rfl
private def t194 : ShortTree := (PL 0 0)
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,F] t194 = true := rfl
private def h196 : HereWit := (DF 0)
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_726 0 [T,T] h196 = true := rfl
private def h198 : HereWit := (HS (SW 1323 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_726 0 [T,T,F] h198 = true := rfl
private def h200 : HereWit := (DF 0)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_726 0 [T,T,F,F] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,F,F,F] t201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1350 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,F,F,T] t202 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,F,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,F,T] t203 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t203
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t203_ok
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T,T] t204 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t204
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t204_ok
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_726 0 T [T] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t190 : ShortTree := SN none t191 t192
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_726 0 T [] t190 = true := checkShortTree_node_of rfl t191_ok t192_ok
private theorem st_726_ok : ∃ st mv, certSigmaS1Tbl.get 726 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_726) (mv := MF 0 T (LS (SW 1365 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t190) rfl (checkSigmaMove_freeze_of rfl rfl t190_ok)

private def st_727 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T])] 0)
private def t206 : ShortTree := (PL 0 0)
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_727 0 T [F] t206 = true := rfl
private def h208 : HereWit := (DF 0)
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_727 0 [T] h208 = true := rfl
private def t209 : ShortTree := (PL 0 0)
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,F] t209 = true := rfl
private def h211 : HereWit := (HS (SW 1367 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_727 0 [T,T] h211 = true := rfl
private def h213 : HereWit := (DF 0)
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_727 0 [T,T,F] h213 = true := rfl
private def h215 : HereWit := (DF 0)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_727 0 [T,T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,F,F,F] t216 = true := rfl
private def t217 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1368 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,F,F,T] t217 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,F,T] t218 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t218
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t218_ok
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T,T] t219 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t219
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T,T] t210 = true := checkShortTree_node_of h211_ok t212_ok t219_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_727 0 T [T] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t205 : ShortTree := SN none t206 t207
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_727 0 T [] t205 = true := checkShortTree_node_of rfl t206_ok t207_ok
private theorem st_727_ok : ∃ st mv, certSigmaS1Tbl.get 727 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_727) (mv := MF 0 T (LS (SW 1366 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t205) rfl (checkSigmaMove_freeze_of rfl rfl t205_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 1369 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (PL 0 0))) PF) PF))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 728 sl5 = true := rfl

private def st_729 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def t220 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1371 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) (PL 0 0))) PF) PF)))
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_729 0 T [] t220 = true := rfl
private theorem st_729_ok : ∃ st mv, certSigmaS1Tbl.get 729 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_729) (mv := MF 0 T (LS (SW 1370 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t220) rfl (checkSigmaMove_freeze_of rfl rfl t220_ok)

private def st_730 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def t221 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1373 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_730 0 F [] t221 = true := rfl
private theorem st_730_ok : ∃ st mv, certSigmaS1Tbl.get 730 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_730) (mv := MF 0 F (LS (SW 1372 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t221) rfl (checkSigmaMove_freeze_of rfl rfl t221_ok)

private def st_731 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 0)
private def h224 : HereWit := (DF 0)
private theorem h224_ok : checkHereWit certSigmaS1Tbl st_731 0 [F] h224 = true := rfl
private def t225 : ShortTree := (PL 0 0)
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_731 0 T [F,F] t225 = true := rfl
private def h227 : HereWit := (DF 1)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_731 0 [F,T] h227 = true := rfl
private def t228 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1343 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1353 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_731 0 T [F,T,F] t228 = true := rfl
private def t229 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_731 0 T [F,T,T] t229 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_731 0 T [F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_731 0 T [F] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def t230 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1373 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF)) PF) PF))) PF) PF))
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_731 0 T [T] t230 = true := rfl
private def t222 : ShortTree := SN none t223 t230
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_731 0 T [] t222 = true := checkShortTree_node_of rfl t223_ok t230_ok
private theorem st_731_ok : ∃ st mv, certSigmaS1Tbl.get 731 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_731) (mv := MF 0 T (LS (SW 1374 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t222) rfl (checkSigmaMove_freeze_of rfl rfl t222_ok)

private def st_732 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 0)
private def h233 : HereWit := (DF 0)
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_732 0 [F] h233 = true := rfl
private def t234 : ShortTree := (PL 0 0)
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_732 0 T [F,F] t234 = true := rfl
private def h236 : HereWit := (DF 0)
private theorem h236_ok : checkHereWit certSigmaS1Tbl st_732 0 [F,T] h236 = true := rfl
private def t237 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1376 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1377 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_732 0 T [F,T,F] t237 = true := rfl
private def t238 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_732 0 T [F,T,T] t238 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t238
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_732 0 T [F,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t238_ok
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_732 0 T [F] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t239 : ShortTree := (PL 0 0)
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_732 0 T [T] t239 = true := rfl
private def t231 : ShortTree := SN none t232 t239
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_732 0 T [] t231 = true := checkShortTree_node_of rfl t232_ok t239_ok
private theorem st_732_ok : ∃ st mv, certSigmaS1Tbl.get 732 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_732) (mv := MF 0 T (LS (SW 1375 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t231) rfl (checkSigmaMove_freeze_of rfl rfl t231_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 733 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 1379 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 734 sl7 = true := rfl

private def st_735 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T])] 0)
private def t240 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1354 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0))
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_735 0 T [] t240 = true := rfl
private theorem st_735_ok : ∃ st mv, certSigmaS1Tbl.get 735 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_735) (mv := MF 0 T (LS (SW 1380 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t240) rfl (checkSigmaMove_freeze_of rfl rfl t240_ok)

private def st_736 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T])] 0)
private def t242 : ShortTree := (PR 0 0)
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_736 0 F [F] t242 = true := rfl
private def h244 : HereWit := (DF 0)
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_736 0 [T] h244 = true := rfl
private def h246 : HereWit := (HS (SW 1357 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h246_ok : checkHereWit certSigmaS1Tbl st_736 0 [F,T] h246 = true := rfl
private def h248 : HereWit := (DF 0)
private theorem h248_ok : checkHereWit certSigmaS1Tbl st_736 0 [F,F,T] h248 = true := rfl
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_736 0 F [F,F,F,T] t249 = true := rfl
private def h251 : HereWit := (DF 0)
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_736 0 [T,F,F,T] h251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_736 0 F [F,T,F,F,T] t252 = true := rfl
private def t253 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1382 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_736 0 F [T,T,F,F,T] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_736 0 F [T,F,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_736 0 F [F,F,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t254 : ShortTree := (PR 0 0)
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_736 0 F [T,F,T] t254 = true := rfl
private def t245 : ShortTree := SN (some h246) t247 t254
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_736 0 F [F,T] t245 = true := checkShortTree_node_of h246_ok t247_ok t254_ok
private def t255 : ShortTree := (PR 0 0)
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_736 0 F [T,T] t255 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t255
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_736 0 F [T] t243 = true := checkShortTree_node_of h244_ok t245_ok t255_ok
private def t241 : ShortTree := SN none t242 t243
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_736 0 F [] t241 = true := checkShortTree_node_of rfl t242_ok t243_ok
private theorem st_736_ok : ∃ st mv, certSigmaS1Tbl.get 736 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_736) (mv := MF 0 F (LS (SW 1381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t241) rfl (checkSigmaMove_freeze_of rfl rfl t241_ok)

private def st_737 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h258 : HereWit := (DF 0)
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_737 0 [F] h258 = true := rfl
private def t259 : ShortTree := (PR 0 0)
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_737 0 F [F,F] t259 = true := rfl
private def h261 : HereWit := (DF 0)
private theorem h261_ok : checkHereWit certSigmaS1Tbl st_737 0 [T,F] h261 = true := rfl
private def t262 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_737 0 F [F,T,F] t262 = true := rfl
private def t263 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1342 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_737 0 F [T,T,F] t263 = true := rfl
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_737 0 F [T,F] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_737 0 F [F] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t264 : ShortTree := (PR 0 0)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_737 0 F [T] t264 = true := rfl
private def t256 : ShortTree := SN none t257 t264
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_737 0 F [] t256 = true := checkShortTree_node_of rfl t257_ok t264_ok
private theorem st_737_ok : ∃ st mv, certSigmaS1Tbl.get 737 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_737) (mv := MF 0 F (LS (SW 1383 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t256) rfl (checkSigmaMove_freeze_of rfl rfl t256_ok)

private def st_738 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def t266 : ShortTree := (PR 0 0)
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_738 0 F [F] t266 = true := rfl
private def h268 : HereWit := (DF 0)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_738 0 [T] h268 = true := rfl
private def t269 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_738 0 F [F,T] t269 = true := rfl
private def t270 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1385 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1386 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_738 0 F [T,T] t270 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_738 0 F [T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t265 : ShortTree := SN none t266 t267
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_738 0 F [] t265 = true := checkShortTree_node_of rfl t266_ok t267_ok
private theorem st_738_ok : ∃ st mv, certSigmaS1Tbl.get 738 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_738) (mv := MF 0 F (LS (SW 1384 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t265) rfl (checkSigmaMove_freeze_of rfl rfl t265_ok)

private def st_739 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T])] 0)
private def t271 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1317 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_739 0 T [] t271 = true := rfl
private theorem st_739_ok : ∃ st mv, certSigmaS1Tbl.get 739 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_739) (mv := MF 0 T (LS (SW 1387 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t271) rfl (checkSigmaMove_freeze_of rfl rfl t271_ok)

private def st_740 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T])] 0)
private def t272 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1382 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_740 0 T [] t272 = true := rfl
private theorem st_740_ok : ∃ st mv, certSigmaS1Tbl.get 740 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_740) (mv := MF 0 T (LS (SW 1388 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t272) rfl (checkSigmaMove_freeze_of rfl rfl t272_ok)

private def st_741 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T])] 0)
private def t273 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1332 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_741 0 T [] t273 = true := rfl
private theorem st_741_ok : ∃ st mv, certSigmaS1Tbl.get 741 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_741) (mv := MF 0 T (LS (SW 1389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t273) rfl (checkSigmaMove_freeze_of rfl rfl t273_ok)

private def st_742 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def t274 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1391 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_742 0 T [] t274 = true := rfl
private theorem st_742_ok : ∃ st mv, certSigmaS1Tbl.get 742 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_742) (mv := MF 0 T (LS (SW 1390 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t274) rfl (checkSigmaMove_freeze_of rfl rfl t274_ok)

private def st_743 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T]),(SF [0,0] [[F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F] [F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F] [F,T,T])] 0)
private def h277 : HereWit := (DF 0)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_743 0 [F] h277 = true := rfl
private def t278 : ShortTree := (PL 0 0)
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,F] t278 = true := rfl
private def h280 : HereWit := (HS (SW 1358 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h280_ok : checkHereWit certSigmaS1Tbl st_743 0 [F,T] h280 = true := rfl
private def h282 : HereWit := (HS (SW 1305 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h282_ok : checkHereWit certSigmaS1Tbl st_743 0 [F,T,F] h282 = true := rfl
private def h284 : HereWit := (DF 0)
private theorem h284_ok : checkHereWit certSigmaS1Tbl st_743 0 [F,T,F,F] h284 = true := rfl
private def t285 : ShortTree := PF
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,F,F,F] t285 = true := rfl
private def t286 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,F,F,T] t286 = true := rfl
private def t283 : ShortTree := SN (some h284) t285 t286
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,F,F] t283 = true := checkShortTree_node_of h284_ok t285_ok t286_ok
private def t287 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,F,T] t287 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t287
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t287_ok
private def t288 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1367 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T,T] t288 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t288
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F,T] t279 = true := checkShortTree_node_of h280_ok t281_ok t288_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_743 0 T [F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t289 : ShortTree := (PL 0 0)
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_743 0 T [T] t289 = true := rfl
private def t275 : ShortTree := SN none t276 t289
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_743 0 T [] t275 = true := checkShortTree_node_of rfl t276_ok t289_ok
private theorem st_743_ok : ∃ st mv, certSigmaS1Tbl.get 743 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_743) (mv := MF 0 T (LS (SW 1392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t275) rfl (checkSigmaMove_freeze_of rfl rfl t275_ok)

private def st_744 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T]),(SF [0,0] [[F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T])] 0)
private def h292 : HereWit := (DF 0)
private theorem h292_ok : checkHereWit certSigmaS1Tbl st_744 0 [F] h292 = true := rfl
private def t293 : ShortTree := (PL 0 0)
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,F] t293 = true := rfl
private def h295 : HereWit := (HS (SW 1359 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_744 0 [F,T] h295 = true := rfl
private def h297 : HereWit := (DF 0)
private theorem h297_ok : checkHereWit certSigmaS1Tbl st_744 0 [F,T,F] h297 = true := rfl
private def h299 : HereWit := (DF 0)
private theorem h299_ok : checkHereWit certSigmaS1Tbl st_744 0 [F,T,F,F] h299 = true := rfl
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,F,F,F] t300 = true := rfl
private def t301 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,F,F,T] t301 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,F,F] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t302 : ShortTree := (PL 0 0)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,F,T] t302 = true := rfl
private def t296 : ShortTree := SN (some h297) t298 t302
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,F] t296 = true := checkShortTree_node_of h297_ok t298_ok t302_ok
private def t303 : ShortTree := (PL 0 0)
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T,T] t303 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t303
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t303_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_744 0 T [F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t304 : ShortTree := (PL 0 0)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_744 0 T [T] t304 = true := rfl
private def t290 : ShortTree := SN none t291 t304
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_744 0 T [] t290 = true := checkShortTree_node_of rfl t291_ok t304_ok
private theorem st_744_ok : ∃ st mv, certSigmaS1Tbl.get 744 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_744) (mv := MF 0 T (LS (SW 1393 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t290) rfl (checkSigmaMove_freeze_of rfl rfl t290_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 1394 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 745 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 1395 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 746 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 1396 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 747 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 1397 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 748 sl11 = true := rfl

private def st_749 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T])] 0)
private def h307 : HereWit := (DF 0)
private theorem h307_ok : checkHereWit certSigmaS1Tbl st_749 0 [F] h307 = true := rfl
private def t308 : ShortTree := (PL 0 0)
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,F] t308 = true := rfl
private def h310 : HereWit := (DF 0)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_749 0 [F,T] h310 = true := rfl
private def h312 : HereWit := (DF 0)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_749 0 [F,T,F] h312 = true := rfl
private def h314 : HereWit := (DF 0)
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_749 0 [F,T,F,F] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,F,F] t315 = true := rfl
private def h317 : HereWit := (HS (SW 1364 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_749 0 [F,T,F,F,T] h317 = true := rfl
private def t318 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1391 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,F,T,F] t318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,F,T,T] t319 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,F,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t320 : ShortTree := (PL 0 0)
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F,T] t320 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t320
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t320_ok
private def t321 : ShortTree := (PL 0 0)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T,T] t321 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t321
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t321_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_749 0 T [F] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t322 : ShortTree := (PL 0 0)
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_749 0 T [T] t322 = true := rfl
private def t305 : ShortTree := SN none t306 t322
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_749 0 T [] t305 = true := checkShortTree_node_of rfl t306_ok t322_ok
private theorem st_749_ok : ∃ st mv, certSigmaS1Tbl.get 749 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_749) (mv := MF 0 T (LS (SW 1398 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t305) rfl (checkSigmaMove_freeze_of rfl rfl t305_ok)

private def st_750 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T])] 0)
private def h325 : HereWit := (DF 0)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_750 0 [F] h325 = true := rfl
private def t326 : ShortTree := (PL 0 0)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,F] t326 = true := rfl
private def h328 : HereWit := (DF 0)
private theorem h328_ok : checkHereWit certSigmaS1Tbl st_750 0 [F,T] h328 = true := rfl
private def h330 : HereWit := (HS (SW 1306 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h330_ok : checkHereWit certSigmaS1Tbl st_750 0 [F,T,F] h330 = true := rfl
private def h332 : HereWit := (DF 0)
private theorem h332_ok : checkHereWit certSigmaS1Tbl st_750 0 [F,T,F,F] h332 = true := rfl
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,F,F] t333 = true := rfl
private def h335 : HereWit := (DF 0)
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_750 0 [F,T,F,F,T] h335 = true := rfl
private def t336 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1347 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,F,T,F] t336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,F,T,T] t337 = true := rfl
private def t334 : ShortTree := SN (some h335) t336 t337
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,F,T] t334 = true := checkShortTree_node_of h335_ok t336_ok t337_ok
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t338 : ShortTree := (PL 0 0)
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F,T] t338 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t338
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t338_ok
private def t339 : ShortTree := (PL 0 0)
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T,T] t339 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t339
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F,T] t327 = true := checkShortTree_node_of h328_ok t329_ok t339_ok
private def t324 : ShortTree := SN (some h325) t326 t327
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_750 0 T [F] t324 = true := checkShortTree_node_of h325_ok t326_ok t327_ok
private def t340 : ShortTree := (PL 0 0)
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_750 0 T [T] t340 = true := rfl
private def t323 : ShortTree := SN none t324 t340
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_750 0 T [] t323 = true := checkShortTree_node_of rfl t324_ok t340_ok
private theorem st_750_ok : ∃ st mv, certSigmaS1Tbl.get 750 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_750) (mv := MF 0 T (LS (SW 1399 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_751 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T])] 0)
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_751 0 [F] h343 = true := rfl
private def t344 : ShortTree := (PL 0 0)
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,F] t344 = true := rfl
private def h346 : HereWit := (HS (SW 1360 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_751 0 [F,T] h346 = true := rfl
private def h348 : HereWit := (DF 0)
private theorem h348_ok : checkHereWit certSigmaS1Tbl st_751 0 [F,T,F] h348 = true := rfl
private def h350 : HereWit := (DF 0)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_751 0 [F,T,F,F] h350 = true := rfl
private def t351 : ShortTree := PF
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,F,F] t351 = true := rfl
private def h353 : HereWit := (DF 0)
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_751 0 [F,T,F,F,T] h353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1401 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,F,T,F] t354 = true := rfl
private def t355 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,F,T,T] t355 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,F,T] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t356 : ShortTree := (PL 0 0)
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F,T] t356 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t356
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t356_ok
private def t357 : ShortTree := (PL 0 0)
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T,T] t357 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t357
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t357_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_751 0 T [F] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t358 : ShortTree := (PL 0 0)
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_751 0 T [T] t358 = true := rfl
private def t341 : ShortTree := SN none t342 t358
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_751 0 T [] t341 = true := checkShortTree_node_of rfl t342_ok t358_ok
private theorem st_751_ok : ∃ st mv, certSigmaS1Tbl.get 751 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_751) (mv := MF 0 T (LS (SW 1400 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 1402 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 752 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 1403 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 753 sl13 = true := rfl

private def st_754 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T])] 0)
private def t359 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1363 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1371 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_754 0 F [] t359 = true := rfl
private theorem st_754_ok : ∃ st mv, certSigmaS1Tbl.get 754 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_754) (mv := MF 0 F (LS (SW 1404 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t359) rfl (checkSigmaMove_freeze_of rfl rfl t359_ok)

private def st_755 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T])] 0)
private def h362 : HereWit := (DF 0)
private theorem h362_ok : checkHereWit certSigmaS1Tbl st_755 0 [F] h362 = true := rfl
private def t363 : ShortTree := (PL 0 0)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_755 0 T [F,F] t363 = true := rfl
private def h365 : HereWit := (DF 0)
private theorem h365_ok : checkHereWit certSigmaS1Tbl st_755 0 [F,T] h365 = true := rfl
private def t366 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_755 0 T [F,T,F] t366 = true := rfl
private def t367 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1311 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_755 0 T [F,T,T] t367 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_755 0 T [F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_755 0 T [F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t368 : ShortTree := (PL 0 0)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_755 0 T [T] t368 = true := rfl
private def t360 : ShortTree := SN none t361 t368
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_755 0 T [] t360 = true := checkShortTree_node_of rfl t361_ok t368_ok
private theorem st_755_ok : ∃ st mv, certSigmaS1Tbl.get 755 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_755) (mv := MF 0 T (LS (SW 1405 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t360) rfl (checkSigmaMove_freeze_of rfl rfl t360_ok)

private def st_756 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T])] 0)
private def h371 : HereWit := (DF 0)
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_756 0 [F] h371 = true := rfl
private def t372 : ShortTree := (PL 0 0)
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_756 0 T [F,F] t372 = true := rfl
private def h374 : HereWit := (DF 0)
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_756 0 [F,T] h374 = true := rfl
private def t375 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1385 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) PF) PF)))
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_756 0 T [F,T,F] t375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1376 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1407 1 2 0 0 [2,0,4,3,5,6,1]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_756 0 T [F,T,T] t376 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_756 0 T [F,T] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t370 : ShortTree := SN (some h371) t372 t373
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_756 0 T [F] t370 = true := checkShortTree_node_of h371_ok t372_ok t373_ok
private def t377 : ShortTree := (PL 0 0)
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_756 0 T [T] t377 = true := rfl
private def t369 : ShortTree := SN none t370 t377
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_756 0 T [] t369 = true := checkShortTree_node_of rfl t370_ok t377_ok
private theorem st_756_ok : ∃ st mv, certSigmaS1Tbl.get 756 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_756) (mv := MF 0 T (LS (SW 1406 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t369) rfl (checkSigmaMove_freeze_of rfl rfl t369_ok)

private def st_757 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T])] 0)
private def h380 : HereWit := (DF 0)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_757 0 [F] h380 = true := rfl
private def t381 : ShortTree := (PR 0 0)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_757 0 F [F,F] t381 = true := rfl
private def h383 : HereWit := (DF 0)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_757 0 [T,F] h383 = true := rfl
private def t384 : ShortTree := (PR 0 0)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_757 0 F [F,T,F] t384 = true := rfl
private def h386 : HereWit := (DF 0)
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_757 0 [T,T,F] h386 = true := rfl
private def t387 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1337 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_757 0 F [F,T,T,F] t387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_757 0 F [T,T,T,F] t388 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_757 0 F [T,T,F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_757 0 F [T,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_757 0 F [F] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t389 : ShortTree := (PR 0 0)
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_757 0 F [T] t389 = true := rfl
private def t378 : ShortTree := SN none t379 t389
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_757 0 F [] t378 = true := checkShortTree_node_of rfl t379_ok t389_ok
private theorem st_757_ok : ∃ st mv, certSigmaS1Tbl.get 757 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_757) (mv := MF 0 F (LS (SW 1408 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t378) rfl (checkSigmaMove_freeze_of rfl rfl t378_ok)

private def st_758 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T])] 0)
private def t391 : ShortTree := (PR 0 0)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_758 0 F [F] t391 = true := rfl
private def h393 : HereWit := (DF 0)
private theorem h393_ok : checkHereWit certSigmaS1Tbl st_758 0 [T] h393 = true := rfl
private def t394 : ShortTree := (PR 0 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_758 0 F [F,T] t394 = true := rfl
private def h396 : HereWit := (DF 0)
private theorem h396_ok : checkHereWit certSigmaS1Tbl st_758 0 [T,T] h396 = true := rfl
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_758 0 [F,T,T] h398 = true := rfl
private def h400 : HereWit := (DF 0)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_758 0 [F,F,T,T] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_758 0 F [F,F,F,T,T] t401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1401 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_758 0 F [T,F,F,T,T] t402 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_758 0 F [F,F,T,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t403 : ShortTree := (PR 0 0)
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_758 0 F [T,F,T,T] t403 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t403
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_758 0 F [F,T,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t403_ok
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_758 0 F [T,T,T] t404 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t404
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_758 0 F [T,T] t395 = true := checkShortTree_node_of h396_ok t397_ok t404_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_758 0 F [T] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t390 : ShortTree := SN none t391 t392
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_758 0 F [] t390 = true := checkShortTree_node_of rfl t391_ok t392_ok
private theorem st_758_ok : ∃ st mv, certSigmaS1Tbl.get 758 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_758) (mv := MF 0 F (LS (SW 1409 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t390) rfl (checkSigmaMove_freeze_of rfl rfl t390_ok)

private def st_759 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h407 : HereWit := (DF 0)
private theorem h407_ok : checkHereWit certSigmaS1Tbl st_759 0 [F] h407 = true := rfl
private def t408 : ShortTree := (PL 0 0)
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_759 0 T [F,F] t408 = true := rfl
private def h410 : HereWit := (DF 0)
private theorem h410_ok : checkHereWit certSigmaS1Tbl st_759 0 [F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1344 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_759 0 T [F,T,F] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_759 0 T [F,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_759 0 T [F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_759 0 T [F] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PL 0 0)
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_759 0 T [T] t413 = true := rfl
private def t405 : ShortTree := SN none t406 t413
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_759 0 T [] t405 = true := checkShortTree_node_of rfl t406_ok t413_ok
private theorem st_759_ok : ∃ st mv, certSigmaS1Tbl.get 759 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_759) (mv := MF 0 T (LS (SW 1410 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def st_760 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h416 : HereWit := (DF 0)
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_760 0 [F] h416 = true := rfl
private def t417 : ShortTree := (PL 0 0)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_760 0 T [F,F] t417 = true := rfl
private def h419 : HereWit := (DF 0)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_760 0 [F,T] h419 = true := rfl
private def t420 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1407 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1386 1 2 0 0 [0,2,3,4,5,1,6])))) PF) PF))) PF) PF)))
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_760 0 T [F,T,F] t420 = true := rfl
private def t421 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_760 0 T [F,T,T] t421 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t421
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_760 0 T [F,T] t418 = true := checkShortTree_node_of h419_ok t420_ok t421_ok
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_760 0 T [F] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t422 : ShortTree := (PL 0 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_760 0 T [T] t422 = true := rfl
private def t414 : ShortTree := SN none t415 t422
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_760 0 T [] t414 = true := checkShortTree_node_of rfl t415_ok t422_ok
private theorem st_760_ok : ∃ st mv, certSigmaS1Tbl.get 760 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_760) (mv := MF 0 T (LS (SW 1411 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def st_761 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T])] 0)
private def t423 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1368 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_761 0 F [] t423 = true := rfl
private theorem st_761_ok : ∃ st mv, certSigmaS1Tbl.get 761 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_761) (mv := MF 0 F (LS (SW 1412 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t423) rfl (checkSigmaMove_freeze_of rfl rfl t423_ok)

private def st_762 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T])] 0)
private def t425 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1312 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_762 0 T [F] t425 = true := rfl
private def t426 : ShortTree := (PL 0 0)
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_762 0 T [T] t426 = true := rfl
private def t424 : ShortTree := SN none t425 t426
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_762 0 T [] t424 = true := checkShortTree_node_of rfl t425_ok t426_ok
private theorem st_762_ok : ∃ st mv, certSigmaS1Tbl.get 762 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_762) (mv := MF 0 T (LS (SW 1413 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t424) rfl (checkSigmaMove_freeze_of rfl rfl t424_ok)

private def st_763 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T])] 0)
private def t428 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1377 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_763 0 T [F] t428 = true := rfl
private def t429 : ShortTree := (PL 0 0)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_763 0 T [T] t429 = true := rfl
private def t427 : ShortTree := SN none t428 t429
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_763 0 T [] t427 = true := checkShortTree_node_of rfl t428_ok t429_ok
private theorem st_763_ok : ∃ st mv, certSigmaS1Tbl.get 763 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_763) (mv := MF 0 T (LS (SW 1414 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t427) rfl (checkSigmaMove_freeze_of rfl rfl t427_ok)

private def st_764 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t431 : ShortTree := (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 765 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 766 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 767 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 5)) (PR 5 1) (PR 0 2)) PF))) PF) (PR 5 1)))
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_764 1 F [F] t431 = true := rfl
private def h433 : HereWit := (HS (SW 768 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_764 1 [T] h433 = true := rfl
private def h435 : HereWit := (HS (SW 769 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h435_ok : checkHereWit certSigmaS1Tbl st_764 1 [F,T] h435 = true := rfl
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_764 1 [F,F,T] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_764 1 F [F,F,F,T] t438 = true := rfl
private def h440 : HereWit := (HS (SW 770 0 2 3 0 [3,0,1,2,4,5,6,8,7]))
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_764 1 [T,F,F,T] h440 = true := rfl
private def t441 : ShortTree := (SN (some (HS (SW 771 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 772 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 773 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PR 5 1) (SL (HS (SW 774 0 2 3 0 [3,0,1,2,4,5,6,8,7]))))) PF) PF))) PF)
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_764 1 F [F,T,F,F,T] t441 = true := rfl
private def t442 : ShortTree := (SN (some (HS (SW 775 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 5)) (PR 5 1) (SN (some (HS (SW 776 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 777 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 778 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SN (some (HS (SW 779 0 2 3 0 [3,0,1,2,4,5,6,8,7]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)) PF)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_764 1 F [T,T,F,F,T] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_764 1 F [T,F,F,T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_764 1 F [F,F,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := (PR 0 2)
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_764 1 F [T,F,T] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_764 1 F [F,T] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t444 : ShortTree := (PR 5 1)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_764 1 F [T,T] t444 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t444
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_764 1 F [T] t432 = true := checkShortTree_node_of h433_ok t434_ok t444_ok
private def t430 : ShortTree := SN none t431 t432
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_764 1 F [] t430 = true := checkShortTree_node_of rfl t431_ok t432_ok
private theorem st_764_ok : ∃ st mv, certSigmaS1Tbl.get 764 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_764) (mv := MF 1 F (LS (SW 1415 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t430) rfl (checkSigmaMove_freeze_of rfl rfl t430_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LS (SW 1416 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1417 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1)))),
  (MF 0 F (LS (SW 1418 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 765 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 F (LS (SW 1419 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1))),
  (MF 0 F (LS (SW 1420 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 768 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 F (LS (SW 1421 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1422 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1)))),
  (MF 0 F (LS (SW 1423 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 770 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 F (LS (SW 1424 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 773 sl17 = true := rfl

private def st_774 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 0)
private def t445 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1426 1 2 0 0 [0,2,1,3,5,4,6]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_774 0 F [] t445 = true := rfl
private theorem st_774_ok : ∃ st mv, certSigmaS1Tbl.get 774 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_774) (mv := MF 0 F (LS (SW 1425 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def st_775 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 0)
private def t447 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1)))
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_775 0 F [F] t447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 3 1) (SL (HS (SW 1426 1 2 0 0 [2,0,3,1,5,6,4]))))) PF) PF))) PF) (PR 1 1))) (PR 0 0)) (PR 0 0))
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_775 0 F [T] t448 = true := rfl
private def t446 : ShortTree := SN none t447 t448
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_775 0 F [] t446 = true := checkShortTree_node_of rfl t447_ok t448_ok
private theorem st_775_ok : ∃ st mv, certSigmaS1Tbl.get 775 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_775) (mv := MF 0 F (LS (SW 1427 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t446) rfl (checkSigmaMove_freeze_of rfl rfl t446_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LS (SW 1428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 1 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1429 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 1 1))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 776 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 F (LS (SW 1430 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1431 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 778 sl19 = true := rfl

private def st_780 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t450 : ShortTree := (SN (some (HS (SW 781 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 782 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (HS (SW 783 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 5)) (PR 2 2) (PR 5 2)) PF))) PF) (PR 2 2)))
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_780 3 F [F] t450 = true := rfl
private def h452 : HereWit := (DF 2)
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_780 3 [T] h452 = true := rfl
private def h454 : HereWit := (DF 5)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_780 3 [F,T] h454 = true := rfl
private def h456 : HereWit := (HS (SW 784 1 2 0 0 [7,5,4,3,8,6,0,1,2]))
private theorem h456_ok : checkHereWit certSigmaS1Tbl st_780 3 [F,F,T] h456 = true := rfl
private def t457 : ShortTree := PF
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_780 3 F [F,F,F,T] t457 = true := rfl
private def h459 : HereWit := (HS (SW 785 1 2 0 0 [7,5,4,3,8,6,0,1,2]))
private theorem h459_ok : checkHereWit certSigmaS1Tbl st_780 3 [T,F,F,T] h459 = true := rfl
private def t460 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 786 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (HS (SW 787 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 788 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (HS (SW 789 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_780 3 F [F,T,F,F,T] t460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 790 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 791 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF (SN (some (DF 5)) (SN (some (DF 2)) (SL (HS (SW 792 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF) (PR 5 2))) PF) PF)) PF)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_780 3 F [T,T,F,F,T] t461 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t461
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_780 3 F [T,F,F,T] t458 = true := checkShortTree_node_of h459_ok t460_ok t461_ok
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_780 3 F [F,F,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t462 : ShortTree := (PR 5 2)
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_780 3 F [T,F,T] t462 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t462
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_780 3 F [F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t462_ok
private def t463 : ShortTree := (PR 2 2)
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_780 3 F [T,T] t463 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t463
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_780 3 F [T] t451 = true := checkShortTree_node_of h452_ok t453_ok t463_ok
private def t449 : ShortTree := SN none t450 t451
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_780 3 F [] t449 = true := checkShortTree_node_of rfl t450_ok t451_ok
private theorem st_780_ok : ∃ st mv, certSigmaS1Tbl.get 780 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_780) (mv := MF 3 F (LS (SW 1432 0 3 1 2 [2,0,1,6,7,8,3,5,4])) t449) rfl (checkSigmaMove_freeze_of rfl rfl t449_ok)

private def sl20 : List SigmaMove := [
  (MF 2 F (LS (SW 1433 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (PR 3 2) (PR 5 0)) (PR 8 1))),
  (MF 2 F (LS (SW 1434 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (PR 3 2) (PR 5 0)) (SN (some (DF 5)) (SN (some (DF 3)) (PR 8 1) (PR 3 2)) (PR 5 0)))),
  (MF 0 F (LS (SW 1435 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0))),
  (MF 2 F (LS (SW 1436 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (PR 3 2) (PR 5 0)) (SN (some (DF 5)) (SN (some (DF 3)) (PR 8 1) (PR 3 2)) (PR 5 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 781 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 F (LS (SW 1437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 785 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 2 T (LS (SW 1438 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF))) (PL 5 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0))),
  (MF 0 F (LS (SW 1439 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 786 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 2 F (LS (SW 1440 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (PR 8 1) (SN (some (DF 5)) (SN (some (DF 3)) (PR 5 0) (PR 3 2)) (PR 5 0)))),
  (MF 2 F (LS (SW 1441 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 0) (PR 3 2)) PF))) PF) (PR 5 0))) (PR 5 0))),
  (MF 0 F (LS (SW 1442 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 788 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 0 F (LS (SW 1443 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1))),
  (MF 2 F (LS (SW 1444 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (PR 5 0) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 8 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (PR 5 0) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 5 0))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 791 sl24 = true := rfl

private def st_793 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 1)
private def t465 : ShortTree := (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 794 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 795 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 796 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 5)) (PR 5 1) (PR 0 2)) PF))) PF) (PR 5 1)))
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_793 1 F [F] t465 = true := rfl
private def h467 : HereWit := (HS (SW 797 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_793 1 [T] h467 = true := rfl
private def h469 : HereWit := (HS (SW 798 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_793 1 [F,T] h469 = true := rfl
private def h471 : HereWit := (DF 0)
private theorem h471_ok : checkHereWit certSigmaS1Tbl st_793 1 [F,F,T] h471 = true := rfl
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_793 1 F [F,F,F,T] t472 = true := rfl
private def h474 : HereWit := (HS (SW 799 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h474_ok : checkHereWit certSigmaS1Tbl st_793 1 [T,F,F,T] h474 = true := rfl
private def t475 : ShortTree := (SN (some (HS (SW 800 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 801 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 802 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PR 5 1) (SL (HS (SW 803 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF))) PF)
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_793 1 F [F,T,F,F,T] t475 = true := rfl
private def t476 : ShortTree := (SN (some (HS (SW 804 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 5)) (PR 5 1) (SN (some (HS (SW 805 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 806 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 807 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 808 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)) PF)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_793 1 F [T,T,F,F,T] t476 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_793 1 F [T,F,F,T] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_793 1 F [F,F,T] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t477 : ShortTree := (PR 0 2)
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_793 1 F [T,F,T] t477 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t477
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_793 1 F [F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t477_ok
private def t478 : ShortTree := (PR 5 1)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_793 1 F [T,T] t478 = true := rfl
private def t466 : ShortTree := SN (some h467) t468 t478
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_793 1 F [T] t466 = true := checkShortTree_node_of h467_ok t468_ok t478_ok
private def t464 : ShortTree := SN none t465 t466
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_793 1 F [] t464 = true := checkShortTree_node_of rfl t465_ok t466_ok
private theorem st_793_ok : ∃ st mv, certSigmaS1Tbl.get 793 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_793) (mv := MF 1 F (LS (SW 1445 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t464) rfl (checkSigmaMove_freeze_of rfl rfl t464_ok)

private def sl25 : List SigmaMove := [
  (MF 0 F (LS (SW 1446 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1447 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1)))),
  (MF 0 F (LS (SW 1448 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 794 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LS (SW 1449 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1))),
  (MF 0 F (LS (SW 1450 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 797 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 F (LS (SW 1451 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1452 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1)))),
  (MF 0 F (LS (SW 1453 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 799 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 F (LS (SW 1454 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 802 sl28 = true := rfl

private def st_803 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def t479 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1456 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_803 0 F [] t479 = true := rfl
private theorem st_803_ok : ∃ st mv, certSigmaS1Tbl.get 803 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_803) (mv := MF 0 F (LS (SW 1455 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t479) rfl (checkSigmaMove_freeze_of rfl rfl t479_ok)

private def st_804 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 0)
private def t481 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1)))
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_804 0 F [F] t481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 3 1) (SL (HS (SW 1456 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) PF) (PR 1 1))) (PR 0 0)) (PR 0 0))
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_804 0 F [T] t482 = true := rfl
private def t480 : ShortTree := SN none t481 t482
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_804 0 F [] t480 = true := checkShortTree_node_of rfl t481_ok t482_ok
private theorem st_804_ok : ∃ st mv, certSigmaS1Tbl.get 804 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_804) (mv := MF 0 F (LS (SW 1457 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t480) rfl (checkSigmaMove_freeze_of rfl rfl t480_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LS (SW 1458 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 1 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1459 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 1 1))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 805 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 F (LS (SW 1460 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1461 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 807 sl30 = true := rfl

private def st_809 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 1)
private def t484 : ShortTree := (SN (some (HS (SW 1463 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1464 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (HS (SW 1465 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 5)) (PR 2 2) (PR 5 2)) PF))) PF) (PR 2 2)))
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_809 3 F [F] t484 = true := rfl
private def h486 : HereWit := (DF 2)
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_809 3 [T] h486 = true := rfl
private def h488 : HereWit := (DF 5)
private theorem h488_ok : checkHereWit certSigmaS1Tbl st_809 3 [F,T] h488 = true := rfl
private def h490 : HereWit := (HS (SW 1466 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h490_ok : checkHereWit certSigmaS1Tbl st_809 3 [F,F,T] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_809 3 F [F,F,F,T] t491 = true := rfl
private def h493 : HereWit := (HS (SW 1467 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_809 3 [T,F,F,T] h493 = true := rfl
private def t494 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1468 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (HS (SW 1469 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1470 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (HS (SW 1471 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_809 3 F [F,T,F,F,T] t494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1472 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1473 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 5)) (SN (some (DF 2)) (SL (HS (SW 1474 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) (PR 5 2))) PF) PF)) PF)
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_809 3 F [T,T,F,F,T] t495 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_809 3 F [T,F,F,T] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_809 3 F [F,F,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t496 : ShortTree := (PR 5 2)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_809 3 F [T,F,T] t496 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t496
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_809 3 F [F,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t496_ok
private def t497 : ShortTree := (PR 2 2)
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_809 3 F [T,T] t497 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t497
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_809 3 F [T] t485 = true := checkShortTree_node_of h486_ok t487_ok t497_ok
private def t483 : ShortTree := SN none t484 t485
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_809 3 F [] t483 = true := checkShortTree_node_of rfl t484_ok t485_ok
private theorem st_809_ok : ∃ st mv, certSigmaS1Tbl.get 809 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_809) (mv := MF 3 F (LS (SW 1462 0 3 1 2 [2,0,1,3,5,4,6,8,7])) t483) rfl (checkSigmaMove_freeze_of rfl rfl t483_ok)

private def st_810 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T] [T,F])] 0)
private def t499 : ShortTree := (PL 8 0)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_810 2 T [F] t499 = true := rfl
private def h501 : HereWit := (DF 8)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_810 2 [T] h501 = true := rfl
private def h503 : HereWit := (DF 8)
private theorem h503_ok : checkHereWit certSigmaS1Tbl st_810 2 [T,F] h503 = true := rfl
private def h505 : HereWit := (DF 3)
private theorem h505_ok : checkHereWit certSigmaS1Tbl st_810 2 [T,F,F] h505 = true := rfl
private def t506 : ShortTree := PF
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,F,F] t506 = true := rfl
private def h508 : HereWit := (HS (SW 1476 0 1 0 0 [0,1,3,2,4,5,6,7]))
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_810 2 [T,F,F,T] h508 = true := rfl
private def t509 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF)))
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,F,T,F] t509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 1477 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SL (DF 3)) (SL (DF 8)))) PF) PF)) PF) PF)
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,F,T,T] t510 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,F,T] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t504 : ShortTree := SN (some h505) t506 t507
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,F] t504 = true := checkShortTree_node_of h505_ok t506_ok t507_ok
private def t511 : ShortTree := (PL 3 1)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F,T] t511 = true := rfl
private def t502 : ShortTree := SN (some h503) t504 t511
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t511_ok
private def t512 : ShortTree := (PL 3 1)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T,T] t512 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t512
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_810 2 T [T] t500 = true := checkShortTree_node_of h501_ok t502_ok t512_ok
private def t498 : ShortTree := SN none t499 t500
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_810 2 T [] t498 = true := checkShortTree_node_of rfl t499_ok t500_ok
private theorem st_810_ok : ∃ st mv, certSigmaS1Tbl.get 810 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_810) (mv := MF 2 T (LS (SW 1475 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def st_811 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F])] 0)
private def t514 : ShortTree := (PR 1 1)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_811 0 F [F] t514 = true := rfl
private def h516 : HereWit := (HS (SW 1479 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h516_ok : checkHereWit certSigmaS1Tbl st_811 0 [T] h516 = true := rfl
private def h518 : HereWit := (DF 0)
private theorem h518_ok : checkHereWit certSigmaS1Tbl st_811 0 [F,T] h518 = true := rfl
private def h520 : HereWit := (DF 0)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_811 0 [F,F,T] h520 = true := rfl
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_811 0 F [F,F,F,T] t521 = true := rfl
private def h523 : HereWit := (DF 0)
private theorem h523_ok : checkHereWit certSigmaS1Tbl st_811 0 [T,F,F,T] h523 = true := rfl
private def t524 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_811 0 F [F,T,F,F,T] t524 = true := rfl
private def t525 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1480 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_811 0 F [T,T,F,F,T] t525 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_811 0 F [T,F,F,T] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_811 0 F [F,F,T] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t526 : ShortTree := (PR 1 1)
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_811 0 F [T,F,T] t526 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t526
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_811 0 F [F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t526_ok
private def t527 : ShortTree := (PR 0 0)
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_811 0 F [T,T] t527 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t527
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_811 0 F [T] t515 = true := checkShortTree_node_of h516_ok t517_ok t527_ok
private def t513 : ShortTree := SN none t514 t515
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_811 0 F [] t513 = true := checkShortTree_node_of rfl t514_ok t515_ok
private theorem st_811_ok : ∃ st mv, certSigmaS1Tbl.get 811 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_811) (mv := MF 0 F (LS (SW 1478 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def sl31 : List SigmaMove := [
  (MF 0 F (LS (SW 1481 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 812 sl31 = true := rfl

private def st_813 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T])] 0)
private def h530 : HereWit := (DF 8)
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_813 2 [F] h530 = true := rfl
private def h532 : HereWit := (DF 3)
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_813 2 [F,F] h532 = true := rfl
private def t533 : ShortTree := PF
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,F] t533 = true := rfl
private def h535 : HereWit := (DF 8)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_813 2 [F,F,T] h535 = true := rfl
private def h537 : HereWit := (DF 8)
private theorem h537_ok : checkHereWit certSigmaS1Tbl st_813 2 [F,F,T,F] h537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 1483 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 1484 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,T,F,F] t538 = true := rfl
private def t539 : ShortTree := (PL 8 0)
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,T,F,T] t539 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,T,F] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t540 : ShortTree := (PL 8 0)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,T,T] t540 = true := rfl
private def t534 : ShortTree := SN (some h535) t536 t540
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t540_ok
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t541 : ShortTree := (PL 8 0)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F,T] t541 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t541
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_813 2 T [F] t529 = true := checkShortTree_node_of h530_ok t531_ok t541_ok
private def t542 : ShortTree := (PL 8 0)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_813 2 T [T] t542 = true := rfl
private def t528 : ShortTree := SN none t529 t542
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_813 2 T [] t528 = true := checkShortTree_node_of rfl t529_ok t542_ok
private theorem st_813_ok : ∃ st mv, certSigmaS1Tbl.get 813 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_813) (mv := MF 2 T (LS (SW 1482 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t528) rfl (checkSigmaMove_freeze_of rfl rfl t528_ok)

private def sl32 : List SigmaMove := [
  (MF 0 F (LS (SW 1485 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 814 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 2 T (LS (SW 1486 2 0 1 0 [8,0,3,1,2,4,7,5,6])) (SN none (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))),
  (MF 0 F (LS (SW 1487 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 815 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 2 F (LS (SW 1488 2 0 1 0 [8,0,3,1,2,4,7,5,6])) (SN none (SN (some (DF 8)) (PR 3 2) (PR 8 0)) (SN (some (DF 8)) (SN (some (DF 3)) (PR 8 0) (PR 3 2)) (PR 8 0)))),
  (MF 2 F (LS (SW 1489 2 0 1 0 [8,0,3,1,2,4,7,5,6])) (SN none (SN (some (DF 8)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 8 0) (PR 3 2)) PF))) PF) (PR 8 0))) (PR 8 0))),
  (MF 0 F (LS (SW 1490 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 817 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 0 F (LS (SW 1491 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 820 sl35 = true := rfl

private def st_821 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def t543 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 1493 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_821 2 T [] t543 = true := rfl
private theorem st_821_ok : ∃ st mv, certSigmaS1Tbl.get 821 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_821) (mv := MF 2 T (LS (SW 1492 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_822 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 1)
private def t545 : ShortTree := (SN (some (HS (SW 823 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 824 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (HS (SW 825 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 2)) PF))) PF) (PR 1 2)))
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_822 2 F [F] t545 = true := rfl
private def h547 : HereWit := (DF 1)
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_822 2 [T] h547 = true := rfl
private def h549 : HereWit := (DF 4)
private theorem h549_ok : checkHereWit certSigmaS1Tbl st_822 2 [F,T] h549 = true := rfl
private def h551 : HereWit := (HS (SW 826 1 0 3 0 [7,4,3,5,6,0,1,2,8]))
private theorem h551_ok : checkHereWit certSigmaS1Tbl st_822 2 [F,F,T] h551 = true := rfl
private def t552 : ShortTree := PF
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_822 2 F [F,F,F,T] t552 = true := rfl
private def h554 : HereWit := (HS (SW 827 1 0 3 0 [7,4,3,5,6,0,1,2,8]))
private theorem h554_ok : checkHereWit certSigmaS1Tbl st_822 2 [T,F,F,T] h554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 828 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (HS (SW 829 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 830 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (HS (SW 831 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_822 2 F [F,T,F,F,T] t555 = true := rfl
private def t556 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 832 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 833 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (HS (SW 834 1 0 3 0 [7,4,3,5,6,0,1,2,8]))) PF) (PR 4 2))) PF) PF)) PF)
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_822 2 F [T,T,F,F,T] t556 = true := rfl
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_822 2 F [T,F,F,T] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t550 : ShortTree := SN (some h551) t552 t553
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_822 2 F [F,F,T] t550 = true := checkShortTree_node_of h551_ok t552_ok t553_ok
private def t557 : ShortTree := (PR 4 2)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_822 2 F [T,F,T] t557 = true := rfl
private def t548 : ShortTree := SN (some h549) t550 t557
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_822 2 F [F,T] t548 = true := checkShortTree_node_of h549_ok t550_ok t557_ok
private def t558 : ShortTree := (PR 1 2)
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_822 2 F [T,T] t558 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t558
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_822 2 F [T] t546 = true := checkShortTree_node_of h547_ok t548_ok t558_ok
private def t544 : ShortTree := SN none t545 t546
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_822 2 F [] t544 = true := checkShortTree_node_of rfl t545_ok t546_ok
private theorem st_822_ok : ∃ st mv, certSigmaS1Tbl.get 822 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_822) (mv := MF 2 F (LS (SW 1494 0 2 1 3 [1,0,2,6,7,8,3,4,5])) t544) rfl (checkSigmaMove_freeze_of rfl rfl t544_ok)

private def sl36 : List SigmaMove := [
  (MF 1 F (LS (SW 1495 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 6 1))),
  (MF 1 F (LS (SW 1496 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (SN (some (DF 4)) (SN (some (DF 2)) (PR 6 1) (PR 2 2)) (PR 4 0)))),
  (MF 1 F (LS (SW 1497 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (PR 4 0))) PF) (PR 4 0))) (PR 4 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 823 sl36 = true := rfl

private def sl37 : List SigmaMove := [
  (MF 1 F (LS (SW 1498 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (SN (some (DF 4)) (SN (some (DF 2)) (PR 6 1) (PR 2 2)) (PR 4 0)))),
  (MF 1 F (LS (SW 1499 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 4 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 826 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 1 T (LS (SW 1500 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))),
  (MF 1 F (LS (SW 1501 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 828 sl38 = true := rfl

private def sl39 : List SigmaMove := [
  (MF 1 F (LS (SW 1502 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (PR 6 1) (SN (some (DF 4)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) (PR 4 0)))),
  (MF 1 F (LS (SW 1503 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 4 0))),
  (MF 1 F (LS (SW 1504 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 830 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 1 F (LS (SW 1505 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (SN (some (DF 4)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) (PR 4 0)))),
  (MF 1 F (LS (SW 1506 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (PR 4 0) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0))))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 833 sl40 = true := rfl

private def st_835 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 1)
private def t560 : ShortTree := (SN (some (HS (SW 836 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 837 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (HS (SW 838 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 1)) PF))) PF) (PR 1 2)))
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_835 2 F [F] t560 = true := rfl
private def h562 : HereWit := (DF 1)
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_835 2 [T] h562 = true := rfl
private def h564 : HereWit := (DF 4)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_835 2 [F,T] h564 = true := rfl
private def h566 : HereWit := (HS (SW 839 1 0 3 0 [4,3,0,1,2,5,7,6,8]))
private theorem h566_ok : checkHereWit certSigmaS1Tbl st_835 2 [F,F,T] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_835 2 F [F,F,F,T] t567 = true := rfl
private def h569 : HereWit := (HS (SW 840 1 0 3 0 [4,3,0,1,2,5,7,6,8]))
private theorem h569_ok : checkHereWit certSigmaS1Tbl st_835 2 [T,F,F,T] h569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 841 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (HS (SW 842 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 843 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (HS (SW 844 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_835 2 F [F,T,F,F,T] t570 = true := rfl
private def t571 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 845 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 846 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (HS (SW 847 1 0 3 0 [4,3,0,1,2,5,7,6,8]))) PF) (PR 4 1))) PF) PF)) PF)
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_835 2 F [T,T,F,F,T] t571 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t571
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_835 2 F [T,F,F,T] t568 = true := checkShortTree_node_of h569_ok t570_ok t571_ok
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_835 2 F [F,F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t572 : ShortTree := (PR 4 1)
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_835 2 F [T,F,T] t572 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t572
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_835 2 F [F,T] t563 = true := checkShortTree_node_of h564_ok t565_ok t572_ok
private def t573 : ShortTree := (PR 1 2)
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_835 2 F [T,T] t573 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t573
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_835 2 F [T] t561 = true := checkShortTree_node_of h562_ok t563_ok t573_ok
private def t559 : ShortTree := SN none t560 t561
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_835 2 F [] t559 = true := checkShortTree_node_of rfl t560_ok t561_ok
private theorem st_835_ok : ∃ st mv, certSigmaS1Tbl.get 835 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_835) (mv := MF 2 F (LS (SW 1507 0 2 1 3 [1,0,2,3,4,5,6,8,7])) t559) rfl (checkSigmaMove_freeze_of rfl rfl t559_ok)

private def sl41 : List SigmaMove := [
  (MF 1 F (LS (SW 1508 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (PR 3 1))),
  (MF 1 F (LS (SW 1509 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 3 1) (PR 2 1)) (PR 1 0)))),
  (MF 1 F (LS (SW 1510 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 2 1) (PR 1 0))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS1Tbl 836 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 1 F (LS (SW 1511 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 3 1) (PR 2 1)) (PR 1 0)))),
  (MF 1 F (LS (SW 1512 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 2 1)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS1Tbl 839 sl42 = true := rfl

private def sl43 : List SigmaMove := [
  (MF 1 T (LS (SW 1513 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (PL 1 0))) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))),
  (MF 1 F (LS (SW 1514 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (PR 1 0)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS1Tbl 841 sl43 = true := rfl

private def sl44 : List SigmaMove := [
  (MF 1 F (LS (SW 1515 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (PR 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 2 1)) (PR 1 0)))),
  (MF 1 F (LS (SW 1516 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 2 1)) PF))) PF) (PR 1 0))) (PR 1 0))),
  (MF 1 F (LS (SW 1517 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (PR 1 0)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS1Tbl 843 sl44 = true := rfl

private def sl45 : List SigmaMove := [
  (MF 1 F (LS (SW 1518 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 2 1)) (PR 1 0)))),
  (MF 1 F (LS (SW 1519 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 0) (PR 2 1))) PF) PF)) PF))) (PR 1 0)) (PR 1 0))))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS1Tbl 846 sl45 = true := rfl

private def st_848 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 1)
private def h576 : HereWit := (HS (SW 849 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_848 1 [F] h576 = true := rfl
private def h578 : HereWit := (HS (SW 850 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F] h578 = true := rfl
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,F] t579 = true := rfl
private def h581 : HereWit := (HS (SW 851 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F,T] h581 = true := rfl
private def h583 : HereWit := (HS (SW 852 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F,T,F] h583 = true := rfl
private def h585 : HereWit := (HS (SW 853 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h585_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F,T,F,F] h585 = true := rfl
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,F,F] t586 = true := rfl
private def h588 : HereWit := (HS (SW 854 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h588_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F,T,F,F,T] h588 = true := rfl
private def t589 : ShortTree := (SN (some (HS (SW 855 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 856 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 857 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 858 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)))
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,F,T,F] t589 = true := rfl
private def t590 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 859 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 860 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,F,T,T] t590 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,F,T] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t584 : ShortTree := SN (some h585) t586 t587
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,F] t584 = true := checkShortTree_node_of h585_ok t586_ok t587_ok
private def h592 : HereWit := (HS (SW 861 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h592_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,F,T,F,T] h592 = true := rfl
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,T,F] t593 = true := rfl
private def t594 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 862 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 863 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 864 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 865 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 866 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF))) PF) PF)
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,T,T] t594 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F,T] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t582 : ShortTree := SN (some h583) t584 t591
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,F] t582 = true := checkShortTree_node_of h583_ok t584_ok t591_ok
private def t595 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 867 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 868 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 869 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 870 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 871 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T,T] t595 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t595
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t595_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def h597 : HereWit := (HS (SW 872 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,T] h597 = true := rfl
private def t598 : ShortTree := (PL 0 1)
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,F] t598 = true := rfl
private def h600 : HereWit := (DF 0)
private theorem h600_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,T,T] h600 = true := rfl
private def h602 : HereWit := (DF 0)
private theorem h602_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,T,T,F] h602 = true := rfl
private def h604 : HereWit := (HS (SW 873 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,T,T,F,F] h604 = true := rfl
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,F,F] t605 = true := rfl
private def h607 : HereWit := (HS (SW 874 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_848 1 [F,T,T,F,F,T] h607 = true := rfl
private def t608 : ShortTree := (SN (some (HS (SW 875 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (HS (SW 876 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 877 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 878 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)))
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,F,T,F] t608 = true := rfl
private def t609 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 879 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 880 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,F,T,T] t609 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t609
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,F,T] t606 = true := checkShortTree_node_of h607_ok t608_ok t609_ok
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,F] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t610 : ShortTree := PF
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F,T] t610 = true := rfl
private def t601 : ShortTree := SN (some h602) t603 t610
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,F] t601 = true := checkShortTree_node_of h602_ok t603_ok t610_ok
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T,T] t611 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t611
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T,T] t599 = true := checkShortTree_node_of h600_ok t601_ok t611_ok
private def t596 : ShortTree := SN (some h597) t598 t599
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t599_ok
private def t575 : ShortTree := SN (some h576) t577 t596
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_848 1 T [F] t575 = true := checkShortTree_node_of h576_ok t577_ok t596_ok
private def h613 : HereWit := (DF 0)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_848 1 [T] h613 = true := rfl
private def h615 : HereWit := (DF 0)
private theorem h615_ok : checkHereWit certSigmaS1Tbl st_848 1 [T,F] h615 = true := rfl
private def h617 : HereWit := (HS (SW 881 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_848 1 [T,F,F] h617 = true := rfl
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,F] t618 = true := rfl
private def h620 : HereWit := (HS (SW 882 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h620_ok : checkHereWit certSigmaS1Tbl st_848 1 [T,F,F,T] h620 = true := rfl
private def h622 : HereWit := (HS (SW 883 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h622_ok : checkHereWit certSigmaS1Tbl st_848 1 [T,F,F,T,F] h622 = true := rfl
private def h624 : HereWit := (HS (SW 884 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h624_ok : checkHereWit certSigmaS1Tbl st_848 1 [T,F,F,T,F,F] h624 = true := rfl
private def t625 : ShortTree := PF
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,F,F,F] t625 = true := rfl
private def t626 : ShortTree := (SN (some (HS (SW 885 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 886 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 887 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 888 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 889 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,F,F,T] t626 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t626
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,F,F] t623 = true := checkShortTree_node_of h624_ok t625_ok t626_ok
private def t627 : ShortTree := (SN (some (HS (SW 890 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 891 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 892 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,F,T] t627 = true := rfl
private def t621 : ShortTree := SN (some h622) t623 t627
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,F] t621 = true := checkShortTree_node_of h622_ok t623_ok t627_ok
private def t628 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 893 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 894 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 895 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 896 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T,T] t628 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t628
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F,T] t619 = true := checkShortTree_node_of h620_ok t621_ok t628_ok
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,F] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t629 : ShortTree := (PL 0 1)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F,T] t629 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t629
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,F] t614 = true := checkShortTree_node_of h615_ok t616_ok t629_ok
private def t630 : ShortTree := (PL 0 1)
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T,T] t630 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t630
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_848 1 T [T] t612 = true := checkShortTree_node_of h613_ok t614_ok t630_ok
private def t574 : ShortTree := SN none t575 t612
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_848 1 T [] t574 = true := checkShortTree_node_of rfl t575_ok t612_ok
private theorem st_848_ok : ∃ st mv, certSigmaS1Tbl.get 848 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_848) (mv := MF 1 T (LS (SW 1520 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t574) rfl (checkSigmaMove_freeze_of rfl rfl t574_ok)

private def st_849 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T] [T,F])] 0)
private def t632 : ShortTree := (PL 0 0)
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_849 0 T [F] t632 = true := rfl
private def h634 : HereWit := (DF 0)
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_849 0 [T] h634 = true := rfl
private def h636 : HereWit := (DF 0)
private theorem h636_ok : checkHereWit certSigmaS1Tbl st_849 0 [T,F] h636 = true := rfl
private def h638 : HereWit := (HS (SW 1522 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_849 0 [T,F,F] h638 = true := rfl
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,F,F] t639 = true := rfl
private def h641 : HereWit := (DF 1)
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_849 0 [T,F,F,T] h641 = true := rfl
private def t642 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,F,T,F] t642 = true := rfl
private def t643 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1523 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,F,T,T] t643 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,F,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t644 : ShortTree := (PL 0 0)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F,T] t644 = true := rfl
private def t635 : ShortTree := SN (some h636) t637 t644
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,F] t635 = true := checkShortTree_node_of h636_ok t637_ok t644_ok
private def t645 : ShortTree := (PL 0 0)
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T,T] t645 = true := rfl
private def t633 : ShortTree := SN (some h634) t635 t645
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_849 0 T [T] t633 = true := checkShortTree_node_of h634_ok t635_ok t645_ok
private def t631 : ShortTree := SN none t632 t633
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_849 0 T [] t631 = true := checkShortTree_node_of rfl t632_ok t633_ok
private theorem st_849_ok : ∃ st mv, certSigmaS1Tbl.get 849 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_849) (mv := MF 0 T (LS (SW 1521 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t631) rfl (checkSigmaMove_freeze_of rfl rfl t631_ok)

private def st_850 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F]),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T] [T,F,F])] 0)
private def h648 : HereWit := (DF 0)
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_850 0 [F] h648 = true := rfl
private def h650 : HereWit := (DF 0)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_850 0 [F,F] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,F,F] t651 = true := rfl
private def h653 : HereWit := (HS (SW 1525 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_850 0 [T,F,F] h653 = true := rfl
private def t654 : ShortTree := (PR 0 0)
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,T,F,F] t654 = true := rfl
private def t655 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1526 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,T,F,F] t655 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t655
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,F,F] t652 = true := checkShortTree_node_of h653_ok t654_ok t655_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t656 : ShortTree := (PR 0 0)
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,F] t656 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t656
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F] t647 = true := checkShortTree_node_of h648_ok t649_ok t656_ok
private def h658 : HereWit := (DF 0)
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_850 0 [T] h658 = true := rfl
private def h660 : HereWit := (HS (SW 1527 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h660_ok : checkHereWit certSigmaS1Tbl st_850 0 [F,T] h660 = true := rfl
private def h662 : HereWit := (HS (SW 1528 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h662_ok : checkHereWit certSigmaS1Tbl st_850 0 [F,F,T] h662 = true := rfl
private def t663 : ShortTree := PF
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,F,F,T] t663 = true := rfl
private def h665 : HereWit := (DF 0)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_850 0 [T,F,F,T] h665 = true := rfl
private def t666 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,T,F,F,T] t666 = true := rfl
private def t667 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1529 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)) PF)
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,T,F,F,T] t667 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,F,F,T] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t661 : ShortTree := SN (some h662) t663 t664
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,F,T] t661 = true := checkShortTree_node_of h662_ok t663_ok t664_ok
private def t668 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF))) PF) PF)
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,F,T] t668 = true := rfl
private def t659 : ShortTree := SN (some h660) t661 t668
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_850 0 F [F,T] t659 = true := checkShortTree_node_of h660_ok t661_ok t668_ok
private def t669 : ShortTree := (PR 0 0)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T,T] t669 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t669
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_850 0 F [T] t657 = true := checkShortTree_node_of h658_ok t659_ok t669_ok
private def t646 : ShortTree := SN none t647 t657
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_850 0 F [] t646 = true := checkShortTree_node_of rfl t647_ok t657_ok
private theorem st_850_ok : ∃ st mv, certSigmaS1Tbl.get 850 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_850) (mv := MF 0 F (LS (SW 1524 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t646) rfl (checkSigmaMove_freeze_of rfl rfl t646_ok)

private def st_851 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T])] 0)
private def h672 : HereWit := (DF 0)
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_851 0 [F] h672 = true := rfl
private def h674 : HereWit := (HS (SW 1528 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_851 0 [F,F] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_851 0 T [F,F,F] t675 = true := rfl
private def t676 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_851 0 T [F,F,T] t676 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_851 0 T [F,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t677 : ShortTree := (PL 0 0)
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_851 0 T [F,T] t677 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t677
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_851 0 T [F] t671 = true := checkShortTree_node_of h672_ok t673_ok t677_ok
private def t678 : ShortTree := (PL 0 0)
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_851 0 T [T] t678 = true := rfl
private def t670 : ShortTree := SN none t671 t678
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_851 0 T [] t670 = true := checkShortTree_node_of rfl t671_ok t678_ok
private theorem st_851_ok : ∃ st mv, certSigmaS1Tbl.get 851 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_851) (mv := MF 0 T (LS (SW 1530 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t670) rfl (checkSigmaMove_freeze_of rfl rfl t670_ok)

private def st_852 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F])] 0)
private def t680 : ShortTree := (PL 0 0)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_852 0 T [F] t680 = true := rfl
private def h682 : HereWit := (DF 0)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_852 0 [T] h682 = true := rfl
private def h684 : HereWit := (DF 0)
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_852 0 [T,F] h684 = true := rfl
private def h686 : HereWit := (DF 0)
private theorem h686_ok : checkHereWit certSigmaS1Tbl st_852 0 [T,F,F] h686 = true := rfl
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,F,F] t687 = true := rfl
private def h689 : HereWit := (DF 1)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_852 0 [T,F,F,T] h689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,F,T,F] t690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1532 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,F,T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,F] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t692 : ShortTree := (PL 0 0)
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F,T] t692 = true := rfl
private def t683 : ShortTree := SN (some h684) t685 t692
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,F] t683 = true := checkShortTree_node_of h684_ok t685_ok t692_ok
private def t693 : ShortTree := (PL 0 0)
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T,T] t693 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t693
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_852 0 T [T] t681 = true := checkShortTree_node_of h682_ok t683_ok t693_ok
private def t679 : ShortTree := SN none t680 t681
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_852 0 T [] t679 = true := checkShortTree_node_of rfl t680_ok t681_ok
private theorem st_852_ok : ∃ st mv, certSigmaS1Tbl.get 852 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_852) (mv := MF 0 T (LS (SW 1531 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t679) rfl (checkSigmaMove_freeze_of rfl rfl t679_ok)

private def st_853 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F])] 0)
private def t695 : ShortTree := (PR 0 0)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_853 0 F [F] t695 = true := rfl
private def h697 : HereWit := (DF 0)
private theorem h697_ok : checkHereWit certSigmaS1Tbl st_853 0 [T] h697 = true := rfl
private def h699 : HereWit := (DF 0)
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_853 0 [F,T] h699 = true := rfl
private def h701 : HereWit := (DF 0)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_853 0 [F,F,T] h701 = true := rfl
private def t702 : ShortTree := PF
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_853 0 F [F,F,F,T] t702 = true := rfl
private def h704 : HereWit := (DF 0)
private theorem h704_ok : checkHereWit certSigmaS1Tbl st_853 0 [T,F,F,T] h704 = true := rfl
private def t705 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_853 0 F [F,T,F,F,T] t705 = true := rfl
private def t706 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1534 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1535 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) PF)) PF)
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_853 0 F [T,T,F,F,T] t706 = true := rfl
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_853 0 F [T,F,F,T] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_853 0 F [F,F,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t707 : ShortTree := (PR 0 0)
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_853 0 F [T,F,T] t707 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t707
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_853 0 F [F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t707_ok
private def t708 : ShortTree := (PR 0 0)
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_853 0 F [T,T] t708 = true := rfl
private def t696 : ShortTree := SN (some h697) t698 t708
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_853 0 F [T] t696 = true := checkShortTree_node_of h697_ok t698_ok t708_ok
private def t694 : ShortTree := SN none t695 t696
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_853 0 F [] t694 = true := checkShortTree_node_of rfl t695_ok t696_ok
private theorem st_853_ok : ∃ st mv, certSigmaS1Tbl.get 853 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_853) (mv := MF 0 F (LS (SW 1533 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t694) rfl (checkSigmaMove_freeze_of rfl rfl t694_ok)

private def sl46 : List SigmaMove := [
  (MF 0 T (LS (SW 1536 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS1Tbl 854 sl46 = true := rfl

private def st_855 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F])] 0)
private def t710 : ShortTree := (PL 0 0)
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_855 0 T [F] t710 = true := rfl
private def h712 : HereWit := (DF 0)
private theorem h712_ok : checkHereWit certSigmaS1Tbl st_855 0 [T] h712 = true := rfl
private def h714 : HereWit := (DF 0)
private theorem h714_ok : checkHereWit certSigmaS1Tbl st_855 0 [T,F] h714 = true := rfl
private def h716 : HereWit := (DF 0)
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_855 0 [T,F,F] h716 = true := rfl
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,F,F] t717 = true := rfl
private def h719 : HereWit := (DF 0)
private theorem h719_ok : checkHereWit certSigmaS1Tbl st_855 0 [T,F,F,T] h719 = true := rfl
private def t720 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1538 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,F,T,F] t720 = true := rfl
private def t721 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,F,T,T] t721 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,F,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,F] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t722 : ShortTree := (PL 0 0)
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F,T] t722 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t722
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,F] t713 = true := checkShortTree_node_of h714_ok t715_ok t722_ok
private def t723 : ShortTree := (PL 0 0)
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T,T] t723 = true := rfl
private def t711 : ShortTree := SN (some h712) t713 t723
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_855 0 T [T] t711 = true := checkShortTree_node_of h712_ok t713_ok t723_ok
private def t709 : ShortTree := SN none t710 t711
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_855 0 T [] t709 = true := checkShortTree_node_of rfl t710_ok t711_ok
private theorem st_855_ok : ∃ st mv, certSigmaS1Tbl.get 855 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_855) (mv := MF 0 T (LS (SW 1537 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t709) rfl (checkSigmaMove_freeze_of rfl rfl t709_ok)

private def st_856 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T])] 0)
private def t725 : ShortTree := (PR 0 0)
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_856 0 F [F] t725 = true := rfl
private def h727 : HereWit := (DF 0)
private theorem h727_ok : checkHereWit certSigmaS1Tbl st_856 0 [T] h727 = true := rfl
private def h729 : HereWit := (DF 0)
private theorem h729_ok : checkHereWit certSigmaS1Tbl st_856 0 [F,T] h729 = true := rfl
private def h731 : HereWit := (DF 0)
private theorem h731_ok : checkHereWit certSigmaS1Tbl st_856 0 [F,F,T] h731 = true := rfl
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_856 0 F [F,F,F,T] t732 = true := rfl
private def h734 : HereWit := (DF 0)
private theorem h734_ok : checkHereWit certSigmaS1Tbl st_856 0 [T,F,F,T] h734 = true := rfl
private def t735 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_856 0 F [F,T,F,F,T] t735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1540 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_856 0 F [T,T,F,F,T] t736 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t736
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_856 0 F [T,F,F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t736_ok
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_856 0 F [F,F,T] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t737 : ShortTree := (PR 0 0)
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_856 0 F [T,F,T] t737 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t737
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_856 0 F [F,T] t728 = true := checkShortTree_node_of h729_ok t730_ok t737_ok
private def t738 : ShortTree := (PR 0 0)
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_856 0 F [T,T] t738 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t738
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_856 0 F [T] t726 = true := checkShortTree_node_of h727_ok t728_ok t738_ok
private def t724 : ShortTree := SN none t725 t726
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_856 0 F [] t724 = true := checkShortTree_node_of rfl t725_ok t726_ok
private theorem st_856_ok : ∃ st mv, certSigmaS1Tbl.get 856 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_856) (mv := MF 0 F (LS (SW 1539 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t724) rfl (checkSigmaMove_freeze_of rfl rfl t724_ok)

private def st_857 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def t740 : ShortTree := (PR 0 0)
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_857 0 F [F] t740 = true := rfl
private def h742 : HereWit := (DF 0)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_857 0 [T] h742 = true := rfl
private def h744 : HereWit := (DF 0)
private theorem h744_ok : checkHereWit certSigmaS1Tbl st_857 0 [F,T] h744 = true := rfl
private def h746 : HereWit := (DF 0)
private theorem h746_ok : checkHereWit certSigmaS1Tbl st_857 0 [F,F,T] h746 = true := rfl
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_857 0 F [F,F,F,T] t747 = true := rfl
private def h749 : HereWit := (DF 0)
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_857 0 [T,F,F,T] h749 = true := rfl
private def t750 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_857 0 F [F,T,F,F,T] t750 = true := rfl
private def t751 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1542 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_857 0 F [T,T,F,F,T] t751 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_857 0 F [T,F,F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_857 0 F [F,F,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t752 : ShortTree := (PR 0 0)
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_857 0 F [T,F,T] t752 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t752
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_857 0 F [F,T] t743 = true := checkShortTree_node_of h744_ok t745_ok t752_ok
private def t753 : ShortTree := (PR 0 0)
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_857 0 F [T,T] t753 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t753
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_857 0 F [T] t741 = true := checkShortTree_node_of h742_ok t743_ok t753_ok
private def t739 : ShortTree := SN none t740 t741
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_857 0 F [] t739 = true := checkShortTree_node_of rfl t740_ok t741_ok
private theorem st_857_ok : ∃ st mv, certSigmaS1Tbl.get 857 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_857) (mv := MF 0 F (LS (SW 1541 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t739) rfl (checkSigmaMove_freeze_of rfl rfl t739_ok)

private def sl47 : List SigmaMove := [
  (MF 0 T (LS (SW 1543 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS1Tbl 858 sl47 = true := rfl

private def sl48 : List SigmaMove := [
  (MF 0 T (LS (SW 1544 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS1Tbl 859 sl48 = true := rfl

private def st_860 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F])] 0)
private def t754 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1546 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_860 0 T [] t754 = true := rfl
private theorem st_860_ok : ∃ st mv, certSigmaS1Tbl.get 860 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_860) (mv := MF 0 T (LS (SW 1545 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t754) rfl (checkSigmaMove_freeze_of rfl rfl t754_ok)

private def st_861 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T])] 0)
private def h757 : HereWit := (DF 0)
private theorem h757_ok : checkHereWit certSigmaS1Tbl st_861 0 [F] h757 = true := rfl
private def h759 : HereWit := (DF 0)
private theorem h759_ok : checkHereWit certSigmaS1Tbl st_861 0 [F,F] h759 = true := rfl
private def t760 : ShortTree := PF
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,F,F] t760 = true := rfl
private def h762 : HereWit := (DF 0)
private theorem h762_ok : checkHereWit certSigmaS1Tbl st_861 0 [F,F,T] h762 = true := rfl
private def t763 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1548 1 2 0 0 [2,0,4,3,5,6,1]))) PF) PF))) PF) PF)))
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,F,T,F] t763 = true := rfl
private def t764 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1549 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1550 1 2 0 0 [2,0,4,3,5,6,1])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,F,T,T] t764 = true := rfl
private def t761 : ShortTree := SN (some h762) t763 t764
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,F,T] t761 = true := checkShortTree_node_of h762_ok t763_ok t764_ok
private def t758 : ShortTree := SN (some h759) t760 t761
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,F] t758 = true := checkShortTree_node_of h759_ok t760_ok t761_ok
private def t765 : ShortTree := (PL 0 0)
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F,T] t765 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t765
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_861 0 T [F] t756 = true := checkShortTree_node_of h757_ok t758_ok t765_ok
private def t766 : ShortTree := (PL 0 0)
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_861 0 T [T] t766 = true := rfl
private def t755 : ShortTree := SN none t756 t766
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_861 0 T [] t755 = true := checkShortTree_node_of rfl t756_ok t766_ok
private theorem st_861_ok : ∃ st mv, certSigmaS1Tbl.get 861 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_861) (mv := MF 0 T (LS (SW 1547 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t755) rfl (checkSigmaMove_freeze_of rfl rfl t755_ok)

private def st_862 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F])] 0)
private def t768 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1552 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF) PF)))
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_862 0 T [F] t768 = true := rfl
private def h770 : HereWit := (DF 0)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_862 0 [T] h770 = true := rfl
private def h772 : HereWit := (DF 0)
private theorem h772_ok : checkHereWit certSigmaS1Tbl st_862 0 [T,F] h772 = true := rfl
private def h774 : HereWit := (HS (SW 1553 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h774_ok : checkHereWit certSigmaS1Tbl st_862 0 [T,F,F] h774 = true := rfl
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,F,F,F] t775 = true := rfl
private def t776 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1554 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,F,F,T] t776 = true := rfl
private def t773 : ShortTree := SN (some h774) t775 t776
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,F,F] t773 = true := checkShortTree_node_of h774_ok t775_ok t776_ok
private def t777 : ShortTree := (PL 0 0)
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,F,T] t777 = true := rfl
private def t771 : ShortTree := SN (some h772) t773 t777
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,F] t771 = true := checkShortTree_node_of h772_ok t773_ok t777_ok
private def t778 : ShortTree := (PL 0 0)
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T,T] t778 = true := rfl
private def t769 : ShortTree := SN (some h770) t771 t778
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_862 0 T [T] t769 = true := checkShortTree_node_of h770_ok t771_ok t778_ok
private def t767 : ShortTree := SN none t768 t769
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_862 0 T [] t767 = true := checkShortTree_node_of rfl t768_ok t769_ok
private theorem st_862_ok : ∃ st mv, certSigmaS1Tbl.get 862 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_862) (mv := MF 0 T (LS (SW 1551 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t767) rfl (checkSigmaMove_freeze_of rfl rfl t767_ok)

private def st_863 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T])] 0)
private def h781 : HereWit := (DF 0)
private theorem h781_ok : checkHereWit certSigmaS1Tbl st_863 0 [F] h781 = true := rfl
private def h783 : HereWit := (HS (SW 1529 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_863 0 [F,F] h783 = true := rfl
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,F,F] t784 = true := rfl
private def h786 : HereWit := (DF 0)
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_863 0 [F,F,T] h786 = true := rfl
private def t787 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1540 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,F,T,F] t787 = true := rfl
private def t788 : ShortTree := (PL 0 0)
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,F,T,T] t788 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,F,T] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t789 : ShortTree := (PL 0 0)
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F,T] t789 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t789
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_863 0 T [F] t780 = true := checkShortTree_node_of h781_ok t782_ok t789_ok
private def t790 : ShortTree := (PL 0 0)
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_863 0 T [T] t790 = true := rfl
private def t779 : ShortTree := SN none t780 t790
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_863 0 T [] t779 = true := checkShortTree_node_of rfl t780_ok t790_ok
private theorem st_863_ok : ∃ st mv, certSigmaS1Tbl.get 863 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_863) (mv := MF 0 T (LS (SW 1555 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t779) rfl (checkSigmaMove_freeze_of rfl rfl t779_ok)

private def st_864 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F])] 0)
private def t791 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1557 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_864 0 T [] t791 = true := rfl
private theorem st_864_ok : ∃ st mv, certSigmaS1Tbl.get 864 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_864) (mv := MF 0 T (LS (SW 1556 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t791) rfl (checkSigmaMove_freeze_of rfl rfl t791_ok)

private def st_865 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 0)
private def t792 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1559 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_865 0 T [] t792 = true := rfl
private theorem st_865_ok : ∃ st mv, certSigmaS1Tbl.get 865 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_865) (mv := MF 0 T (LS (SW 1558 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t792) rfl (checkSigmaMove_freeze_of rfl rfl t792_ok)

private def st_866 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 0)
private def h795 : HereWit := (DF 0)
private theorem h795_ok : checkHereWit certSigmaS1Tbl st_866 0 [F] h795 = true := rfl
private def h797 : HereWit := (DF 0)
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_866 0 [F,F] h797 = true := rfl
private def t798 : ShortTree := PF
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,F,F] t798 = true := rfl
private def h800 : HereWit := (DF 0)
private theorem h800_ok : checkHereWit certSigmaS1Tbl st_866 0 [F,F,T] h800 = true := rfl
private def t801 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1548 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,F,T,F] t801 = true := rfl
private def t802 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1561 1 2 0 0 [2,0,4,3,5,6,1])))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,F,T,T] t802 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t802
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,F,T] t799 = true := checkShortTree_node_of h800_ok t801_ok t802_ok
private def t796 : ShortTree := SN (some h797) t798 t799
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,F] t796 = true := checkShortTree_node_of h797_ok t798_ok t799_ok
private def t803 : ShortTree := (PL 0 0)
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F,T] t803 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t803
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_866 0 T [F] t794 = true := checkShortTree_node_of h795_ok t796_ok t803_ok
private def t804 : ShortTree := (PL 0 0)
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_866 0 T [T] t804 = true := rfl
private def t793 : ShortTree := SN none t794 t804
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_866 0 T [] t793 = true := checkShortTree_node_of rfl t794_ok t804_ok
private theorem st_866_ok : ∃ st mv, certSigmaS1Tbl.get 866 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_866) (mv := MF 0 T (LS (SW 1560 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t793) rfl (checkSigmaMove_freeze_of rfl rfl t793_ok)

private def st_867 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 0)
private def h807 : HereWit := (DF 0)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_867 0 [F] h807 = true := rfl
private def h809 : HereWit := (DF 0)
private theorem h809_ok : checkHereWit certSigmaS1Tbl st_867 0 [F,F] h809 = true := rfl
private def t810 : ShortTree := PF
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,F,F] t810 = true := rfl
private def h812 : HereWit := (DF 0)
private theorem h812_ok : checkHereWit certSigmaS1Tbl st_867 0 [F,F,T] h812 = true := rfl
private def t813 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1549 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1559 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,F,T,F] t813 = true := rfl
private def t814 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,F,T,T] t814 = true := rfl
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,F,T] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t808 : ShortTree := SN (some h809) t810 t811
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t811_ok
private def t815 : ShortTree := (PL 0 0)
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F,T] t815 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t815
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_867 0 T [F] t806 = true := checkShortTree_node_of h807_ok t808_ok t815_ok
private def t816 : ShortTree := (PL 0 0)
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_867 0 T [T] t816 = true := rfl
private def t805 : ShortTree := SN none t806 t816
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_867 0 T [] t805 = true := checkShortTree_node_of rfl t806_ok t816_ok
private theorem st_867_ok : ∃ st mv, certSigmaS1Tbl.get 867 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_867) (mv := MF 0 T (LS (SW 1562 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t805) rfl (checkSigmaMove_freeze_of rfl rfl t805_ok)

private def st_868 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F])] 0)
private def h819 : HereWit := (DF 0)
private theorem h819_ok : checkHereWit certSigmaS1Tbl st_868 0 [F] h819 = true := rfl
private def t820 : ShortTree := (PL 0 0)
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,F] t820 = true := rfl
private def h822 : HereWit := (HS (SW 1564 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_868 0 [F,T] h822 = true := rfl
private def t823 : ShortTree := (PL 0 0)
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,T,F] t823 = true := rfl
private def h825 : HereWit := (DF 0)
private theorem h825_ok : checkHereWit certSigmaS1Tbl st_868 0 [F,T,T] h825 = true := rfl
private def t826 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1565 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF)
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,T,T,F] t826 = true := rfl
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,T,T,T] t827 = true := rfl
private def t824 : ShortTree := SN (some h825) t826 t827
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,T,T] t824 = true := checkShortTree_node_of h825_ok t826_ok t827_ok
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_868 0 T [F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t828 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_868 0 T [T] t828 = true := rfl
private def t817 : ShortTree := SN none t818 t828
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_868 0 T [] t817 = true := checkShortTree_node_of rfl t818_ok t828_ok
private theorem st_868_ok : ∃ st mv, certSigmaS1Tbl.get 868 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_868) (mv := MF 0 T (LS (SW 1563 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t817) rfl (checkSigmaMove_freeze_of rfl rfl t817_ok)

private def sl49 : List SigmaMove := [
  (MF 0 T (LS (SW 1566 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS1Tbl 869 sl49 = true := rfl

private def st_870 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t830 : ShortTree := (PL 0 0)
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_870 0 T [F] t830 = true := rfl
private def h832 : HereWit := (DF 0)
private theorem h832_ok : checkHereWit certSigmaS1Tbl st_870 0 [T] h832 = true := rfl
private def h834 : HereWit := (DF 0)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_870 0 [T,F] h834 = true := rfl
private def h836 : HereWit := (DF 0)
private theorem h836_ok : checkHereWit certSigmaS1Tbl st_870 0 [T,F,F] h836 = true := rfl
private def t837 : ShortTree := PF
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,F,F] t837 = true := rfl
private def h839 : HereWit := (DF 0)
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_870 0 [T,F,F,T] h839 = true := rfl
private def t840 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1568 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,F,T,F] t840 = true := rfl
private def t841 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,F,T,T] t841 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t841
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,F,T] t838 = true := checkShortTree_node_of h839_ok t840_ok t841_ok
private def t835 : ShortTree := SN (some h836) t837 t838
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,F] t835 = true := checkShortTree_node_of h836_ok t837_ok t838_ok
private def t842 : ShortTree := (PL 0 0)
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F,T] t842 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t842
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,F] t833 = true := checkShortTree_node_of h834_ok t835_ok t842_ok
private def t843 : ShortTree := (PL 0 0)
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T,T] t843 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t843
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_870 0 T [T] t831 = true := checkShortTree_node_of h832_ok t833_ok t843_ok
private def t829 : ShortTree := SN none t830 t831
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_870 0 T [] t829 = true := checkShortTree_node_of rfl t830_ok t831_ok
private theorem st_870_ok : ∃ st mv, certSigmaS1Tbl.get 870 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_870) (mv := MF 0 T (LS (SW 1567 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t829) rfl (checkSigmaMove_freeze_of rfl rfl t829_ok)

private def st_871 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def h846 : HereWit := (DF 0)
private theorem h846_ok : checkHereWit certSigmaS1Tbl st_871 0 [F] h846 = true := rfl
private def h848 : HereWit := (DF 0)
private theorem h848_ok : checkHereWit certSigmaS1Tbl st_871 0 [F,F] h848 = true := rfl
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,F,F] t849 = true := rfl
private def h851 : HereWit := (DF 0)
private theorem h851_ok : checkHereWit certSigmaS1Tbl st_871 0 [F,F,T] h851 = true := rfl
private def t852 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1550 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1561 1 2 0 0 [0,2,3,4,5,1,6]))) PF) PF))) PF) PF)))
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,F,T,F] t852 = true := rfl
private def t853 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,F,T,T] t853 = true := rfl
private def t850 : ShortTree := SN (some h851) t852 t853
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,F,T] t850 = true := checkShortTree_node_of h851_ok t852_ok t853_ok
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,F] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def t854 : ShortTree := (PL 0 0)
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F,T] t854 = true := rfl
private def t845 : ShortTree := SN (some h846) t847 t854
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_871 0 T [F] t845 = true := checkShortTree_node_of h846_ok t847_ok t854_ok
private def t855 : ShortTree := (PL 0 0)
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_871 0 T [T] t855 = true := rfl
private def t844 : ShortTree := SN none t845 t855
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_871 0 T [] t844 = true := checkShortTree_node_of rfl t845_ok t855_ok
private theorem st_871_ok : ∃ st mv, certSigmaS1Tbl.get 871 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_871) (mv := MF 0 T (LS (SW 1569 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t844) rfl (checkSigmaMove_freeze_of rfl rfl t844_ok)

private def st_872 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T]),(SF [0,0] [[T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T] [T,F,T])] 0)
private def h858 : HereWit := (DF 0)
private theorem h858_ok : checkHereWit certSigmaS1Tbl st_872 0 [F] h858 = true := rfl
private def h860 : HereWit := (HS (SW 1527 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h860_ok : checkHereWit certSigmaS1Tbl st_872 0 [F,F] h860 = true := rfl
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,F,F] t861 = true := rfl
private def h863 : HereWit := (DF 0)
private theorem h863_ok : checkHereWit certSigmaS1Tbl st_872 0 [F,F,T] h863 = true := rfl
private def t864 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,F,T,F] t864 = true := rfl
private def t865 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1564 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,F,T,T] t865 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t865
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,F,T] t862 = true := checkShortTree_node_of h863_ok t864_ok t865_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,F] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t866 : ShortTree := (PL 0 0)
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F,T] t866 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t866
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_872 0 T [F] t857 = true := checkShortTree_node_of h858_ok t859_ok t866_ok
private def t867 : ShortTree := (PL 0 0)
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_872 0 T [T] t867 = true := rfl
private def t856 : ShortTree := SN none t857 t867
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_872 0 T [] t856 = true := checkShortTree_node_of rfl t857_ok t867_ok
private theorem st_872_ok : ∃ st mv, certSigmaS1Tbl.get 872 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_872) (mv := MF 0 T (LS (SW 1570 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t856) rfl (checkSigmaMove_freeze_of rfl rfl t856_ok)

private def st_873 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F])] 0)
private def h870 : HereWit := (DF 0)
private theorem h870_ok : checkHereWit certSigmaS1Tbl st_873 0 [F] h870 = true := rfl
private def h872 : HereWit := (DF 0)
private theorem h872_ok : checkHereWit certSigmaS1Tbl st_873 0 [F,F] h872 = true := rfl
private def t873 : ShortTree := PF
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_873 0 F [F,F,F] t873 = true := rfl
private def h875 : HereWit := (DF 0)
private theorem h875_ok : checkHereWit certSigmaS1Tbl st_873 0 [T,F,F] h875 = true := rfl
private def t876 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1572 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1573 1 2 0 0 [2,0,4,3,5,6,1]))) PF))) PF) PF))) PF)
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_873 0 F [F,T,F,F] t876 = true := rfl
private def t877 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1574 1 2 0 0 [2,0,4,3,5,6,1])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_873 0 F [T,T,F,F] t877 = true := rfl
private def t874 : ShortTree := SN (some h875) t876 t877
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_873 0 F [T,F,F] t874 = true := checkShortTree_node_of h875_ok t876_ok t877_ok
private def t871 : ShortTree := SN (some h872) t873 t874
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_873 0 F [F,F] t871 = true := checkShortTree_node_of h872_ok t873_ok t874_ok
private def t878 : ShortTree := (PR 0 0)
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_873 0 F [T,F] t878 = true := rfl
private def t869 : ShortTree := SN (some h870) t871 t878
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_873 0 F [F] t869 = true := checkShortTree_node_of h870_ok t871_ok t878_ok
private def t879 : ShortTree := (PR 0 0)
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_873 0 F [T] t879 = true := rfl
private def t868 : ShortTree := SN none t869 t879
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_873 0 F [] t868 = true := checkShortTree_node_of rfl t869_ok t879_ok
private theorem st_873_ok : ∃ st mv, certSigmaS1Tbl.get 873 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_873) (mv := MF 0 F (LS (SW 1571 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t868) rfl (checkSigmaMove_freeze_of rfl rfl t868_ok)

private def st_874 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T])] 0)
private def h882 : HereWit := (DF 0)
private theorem h882_ok : checkHereWit certSigmaS1Tbl st_874 0 [F] h882 = true := rfl
private def h884 : HereWit := (DF 0)
private theorem h884_ok : checkHereWit certSigmaS1Tbl st_874 0 [F,F] h884 = true := rfl
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,F] t885 = true := rfl
private def h887 : HereWit := (DF 0)
private theorem h887_ok : checkHereWit certSigmaS1Tbl st_874 0 [F,F,T] h887 = true := rfl
private def h889 : HereWit := (DF 0)
private theorem h889_ok : checkHereWit certSigmaS1Tbl st_874 0 [F,F,T,F] h889 = true := rfl
private def t890 : ShortTree := (SN (some (HS (SW 1534 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1542 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t890_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,T,F,F] t890 = true := rfl
private def t891 : ShortTree := (PL 0 0)
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,T,F,T] t891 = true := rfl
private def t888 : ShortTree := SN (some h889) t890 t891
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,T,F] t888 = true := checkShortTree_node_of h889_ok t890_ok t891_ok
private def t892 : ShortTree := (PL 0 0)
private theorem t892_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,T,T] t892 = true := rfl
private def t886 : ShortTree := SN (some h887) t888 t892
private theorem t886_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F,T] t886 = true := checkShortTree_node_of h887_ok t888_ok t892_ok
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,F] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t893 : ShortTree := (PL 0 0)
private theorem t893_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F,T] t893 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t893
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_874 0 T [F] t881 = true := checkShortTree_node_of h882_ok t883_ok t893_ok
private def t894 : ShortTree := (PL 0 0)
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_874 0 T [T] t894 = true := rfl
private def t880 : ShortTree := SN none t881 t894
private theorem t880_ok : checkShortTree certSigmaS1Tbl st_874 0 T [] t880 = true := checkShortTree_node_of rfl t881_ok t894_ok
private theorem st_874_ok : ∃ st mv, certSigmaS1Tbl.get 874 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_874) (mv := MF 0 T (LS (SW 1575 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t880) rfl (checkSigmaMove_freeze_of rfl rfl t880_ok)

private def st_875 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F])] 0)
private def t895 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1577 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t895_ok : checkShortTree certSigmaS1Tbl st_875 0 T [] t895 = true := rfl
private theorem st_875_ok : ∃ st mv, certSigmaS1Tbl.get 875 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_875) (mv := MF 0 T (LS (SW 1576 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t895) rfl (checkSigmaMove_freeze_of rfl rfl t895_ok)

private def st_876 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T])] 0)
private def t896 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1565 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_876 0 T [] t896 = true := rfl
private theorem st_876_ok : ∃ st mv, certSigmaS1Tbl.get 876 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_876) (mv := MF 0 T (LS (SW 1578 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t896) rfl (checkSigmaMove_freeze_of rfl rfl t896_ok)

private def st_877 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t897 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1580 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_877 0 F [] t897 = true := rfl
private theorem st_877_ok : ∃ st mv, certSigmaS1Tbl.get 877 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_877) (mv := MF 0 F (LS (SW 1579 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t897) rfl (checkSigmaMove_freeze_of rfl rfl t897_ok)

private def st_878 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t899 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1535 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1546 1 2 0 0 [0,2,3,4,5,1,6]))) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0))
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_878 0 F [F] t899 = true := rfl
private def t900 : ShortTree := (PR 0 0)
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_878 0 F [T] t900 = true := rfl
private def t898 : ShortTree := SN none t899 t900
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_878 0 F [] t898 = true := checkShortTree_node_of rfl t899_ok t900_ok
private theorem st_878_ok : ∃ st mv, certSigmaS1Tbl.get 878 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_878) (mv := MF 0 F (LS (SW 1581 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t898) rfl (checkSigmaMove_freeze_of rfl rfl t898_ok)

theorem sigmaS1P9_ok :
    ∀ i, 705 ≤ i → i < 879 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 780
  · 
    by_cases h1 : i < 739
    · 
      by_cases h2 : i < 722
      · 
        by_cases h3 : i < 713
        · 
          by_cases h4 : i < 709
          · 
            by_cases h5 : i < 707
            · 
              by_cases h6 : i < 706
              · exact (by omega : 705 = i) ▸ st_705_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 707; omega)
            · 
              by_cases h7 : i < 708
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 708; omega)
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 709; omega)
          · 
            by_cases h8 : i < 711
            · 
              by_cases h9 : i < 710
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 710; omega)
              · exact (by omega : 710 = i) ▸ st_710_ok
            · 
              by_cases h10 : i < 712
              · exact (by omega : 711 = i) ▸ st_711_ok
              · exact (by omega : 712 = i) ▸ st_712_ok
        · 
          by_cases h11 : i < 717
          · 
            by_cases h12 : i < 715
            · 
              by_cases h13 : i < 714
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 714; omega)
              · exact (by omega : 714 = i) ▸ st_714_ok
            · 
              by_cases h14 : i < 716
              · exact (by omega : 715 = i) ▸ st_715_ok
              · exact (by omega : 716 = i) ▸ st_716_ok
          · 
            by_cases h15 : i < 719
            · 
              by_cases h16 : i < 718
              · exact (by omega : 717 = i) ▸ st_717_ok
              · exact (by omega : 718 = i) ▸ st_718_ok
            · 
              by_cases h17 : i < 720
              · exact (by omega : 719 = i) ▸ st_719_ok
              · 
                by_cases h18 : i < 721
                · exact (by omega : 720 = i) ▸ st_720_ok
                · exact (by omega : 721 = i) ▸ st_721_ok
      · 
        by_cases h19 : i < 730
        · 
          by_cases h20 : i < 726
          · 
            by_cases h21 : i < 724
            · 
              by_cases h22 : i < 723
              · exact (by omega : 722 = i) ▸ st_722_ok
              · exact (by omega : 723 = i) ▸ st_723_ok
            · 
              by_cases h23 : i < 725
              · exact (by omega : 724 = i) ▸ st_724_ok
              · exact (by omega : 725 = i) ▸ st_725_ok
          · 
            by_cases h24 : i < 728
            · 
              by_cases h25 : i < 727
              · exact (by omega : 726 = i) ▸ st_726_ok
              · exact (by omega : 727 = i) ▸ st_727_ok
            · 
              by_cases h26 : i < 729
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 729; omega)
              · exact (by omega : 729 = i) ▸ st_729_ok
        · 
          by_cases h27 : i < 734
          · 
            by_cases h28 : i < 732
            · 
              by_cases h29 : i < 731
              · exact (by omega : 730 = i) ▸ st_730_ok
              · exact (by omega : 731 = i) ▸ st_731_ok
            · 
              by_cases h30 : i < 733
              · exact (by omega : 732 = i) ▸ st_732_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 734; omega)
          · 
            by_cases h31 : i < 736
            · 
              by_cases h32 : i < 735
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 735; omega)
              · exact (by omega : 735 = i) ▸ st_735_ok
            · 
              by_cases h33 : i < 737
              · exact (by omega : 736 = i) ▸ st_736_ok
              · 
                by_cases h34 : i < 738
                · exact (by omega : 737 = i) ▸ st_737_ok
                · exact (by omega : 738 = i) ▸ st_738_ok
    · 
      by_cases h35 : i < 756
      · 
        by_cases h36 : i < 747
        · 
          by_cases h37 : i < 743
          · 
            by_cases h38 : i < 741
            · 
              by_cases h39 : i < 740
              · exact (by omega : 739 = i) ▸ st_739_ok
              · exact (by omega : 740 = i) ▸ st_740_ok
            · 
              by_cases h40 : i < 742
              · exact (by omega : 741 = i) ▸ st_741_ok
              · exact (by omega : 742 = i) ▸ st_742_ok
          · 
            by_cases h41 : i < 745
            · 
              by_cases h42 : i < 744
              · exact (by omega : 743 = i) ▸ st_743_ok
              · exact (by omega : 744 = i) ▸ st_744_ok
            · 
              by_cases h43 : i < 746
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 746; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 747; omega)
        · 
          by_cases h44 : i < 751
          · 
            by_cases h45 : i < 749
            · 
              by_cases h46 : i < 748
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 748; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 749; omega)
            · 
              by_cases h47 : i < 750
              · exact (by omega : 749 = i) ▸ st_749_ok
              · exact (by omega : 750 = i) ▸ st_750_ok
          · 
            by_cases h48 : i < 753
            · 
              by_cases h49 : i < 752
              · exact (by omega : 751 = i) ▸ st_751_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 753; omega)
            · 
              by_cases h50 : i < 754
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 754; omega)
              · 
                by_cases h51 : i < 755
                · exact (by omega : 754 = i) ▸ st_754_ok
                · exact (by omega : 755 = i) ▸ st_755_ok
      · 
        by_cases h52 : i < 764
        · 
          by_cases h53 : i < 760
          · 
            by_cases h54 : i < 758
            · 
              by_cases h55 : i < 757
              · exact (by omega : 756 = i) ▸ st_756_ok
              · exact (by omega : 757 = i) ▸ st_757_ok
            · 
              by_cases h56 : i < 759
              · exact (by omega : 758 = i) ▸ st_758_ok
              · exact (by omega : 759 = i) ▸ st_759_ok
          · 
            by_cases h57 : i < 762
            · 
              by_cases h58 : i < 761
              · exact (by omega : 760 = i) ▸ st_760_ok
              · exact (by omega : 761 = i) ▸ st_761_ok
            · 
              by_cases h59 : i < 763
              · exact (by omega : 762 = i) ▸ st_762_ok
              · exact (by omega : 763 = i) ▸ st_763_ok
        · 
          by_cases h60 : i < 773
          · 
            by_cases h61 : i < 768
            · 
              by_cases h62 : i < 765
              · exact (by omega : 764 = i) ▸ st_764_ok
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 768; omega)
            · 
              by_cases h63 : i < 770
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 770; omega)
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 773; omega)
          · 
            by_cases h64 : i < 775
            · 
              by_cases h65 : i < 774
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 774; omega)
              · exact (by omega : 774 = i) ▸ st_774_ok
            · 
              by_cases h66 : i < 776
              · exact (by omega : 775 = i) ▸ st_775_ok
              · 
                by_cases h67 : i < 778
                · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 778; omega)
                · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 780; omega)
  · 
    by_cases h68 : i < 841
    · 
      by_cases h69 : i < 811
      · 
        by_cases h70 : i < 797
        · 
          by_cases h71 : i < 788
          · 
            by_cases h72 : i < 785
            · 
              by_cases h73 : i < 781
              · exact (by omega : 780 = i) ▸ st_780_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 785; omega)
            · 
              by_cases h74 : i < 786
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 786; omega)
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 788; omega)
          · 
            by_cases h75 : i < 793
            · 
              by_cases h76 : i < 791
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 791; omega)
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 793; omega)
            · 
              by_cases h77 : i < 794
              · exact (by omega : 793 = i) ▸ st_793_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 797; omega)
        · 
          by_cases h78 : i < 804
          · 
            by_cases h79 : i < 802
            · 
              by_cases h80 : i < 799
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 799; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 802; omega)
            · 
              by_cases h81 : i < 803
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 803; omega)
              · exact (by omega : 803 = i) ▸ st_803_ok
          · 
            by_cases h82 : i < 807
            · 
              by_cases h83 : i < 805
              · exact (by omega : 804 = i) ▸ st_804_ok
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 807; omega)
            · 
              by_cases h84 : i < 809
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 809; omega)
              · 
                by_cases h85 : i < 810
                · exact (by omega : 809 = i) ▸ st_809_ok
                · exact (by omega : 810 = i) ▸ st_810_ok
      · 
        by_cases h86 : i < 822
        · 
          by_cases h87 : i < 815
          · 
            by_cases h88 : i < 813
            · 
              by_cases h89 : i < 812
              · exact (by omega : 811 = i) ▸ st_811_ok
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 813; omega)
            · 
              by_cases h90 : i < 814
              · exact (by omega : 813 = i) ▸ st_813_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 815; omega)
          · 
            by_cases h91 : i < 820
            · 
              by_cases h92 : i < 817
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 817; omega)
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 820; omega)
            · 
              by_cases h93 : i < 821
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 821; omega)
              · exact (by omega : 821 = i) ▸ st_821_ok
        · 
          by_cases h94 : i < 830
          · 
            by_cases h95 : i < 826
            · 
              by_cases h96 : i < 823
              · exact (by omega : 822 = i) ▸ st_822_ok
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 826; omega)
            · 
              by_cases h97 : i < 828
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 828; omega)
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 830; omega)
          · 
            by_cases h98 : i < 835
            · 
              by_cases h99 : i < 833
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 833; omega)
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 835; omega)
            · 
              by_cases h100 : i < 836
              · exact (by omega : 835 = i) ▸ st_835_ok
              · 
                by_cases h101 : i < 839
                · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 839; omega)
                · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 841; omega)
    · 
      by_cases h102 : i < 862
      · 
        by_cases h103 : i < 853
        · 
          by_cases h104 : i < 849
          · 
            by_cases h105 : i < 846
            · 
              by_cases h106 : i < 843
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 843; omega)
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 846; omega)
            · 
              by_cases h107 : i < 848
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 848; omega)
              · exact (by omega : 848 = i) ▸ st_848_ok
          · 
            by_cases h108 : i < 851
            · 
              by_cases h109 : i < 850
              · exact (by omega : 849 = i) ▸ st_849_ok
              · exact (by omega : 850 = i) ▸ st_850_ok
            · 
              by_cases h110 : i < 852
              · exact (by omega : 851 = i) ▸ st_851_ok
              · exact (by omega : 852 = i) ▸ st_852_ok
        · 
          by_cases h111 : i < 857
          · 
            by_cases h112 : i < 855
            · 
              by_cases h113 : i < 854
              · exact (by omega : 853 = i) ▸ st_853_ok
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 855; omega)
            · 
              by_cases h114 : i < 856
              · exact (by omega : 855 = i) ▸ st_855_ok
              · exact (by omega : 856 = i) ▸ st_856_ok
          · 
            by_cases h115 : i < 859
            · 
              by_cases h116 : i < 858
              · exact (by omega : 857 = i) ▸ st_857_ok
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 859; omega)
            · 
              by_cases h117 : i < 860
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 860; omega)
              · 
                by_cases h118 : i < 861
                · exact (by omega : 860 = i) ▸ st_860_ok
                · exact (by omega : 861 = i) ▸ st_861_ok
      · 
        by_cases h119 : i < 870
        · 
          by_cases h120 : i < 866
          · 
            by_cases h121 : i < 864
            · 
              by_cases h122 : i < 863
              · exact (by omega : 862 = i) ▸ st_862_ok
              · exact (by omega : 863 = i) ▸ st_863_ok
            · 
              by_cases h123 : i < 865
              · exact (by omega : 864 = i) ▸ st_864_ok
              · exact (by omega : 865 = i) ▸ st_865_ok
          · 
            by_cases h124 : i < 868
            · 
              by_cases h125 : i < 867
              · exact (by omega : 866 = i) ▸ st_866_ok
              · exact (by omega : 867 = i) ▸ st_867_ok
            · 
              by_cases h126 : i < 869
              · exact (by omega : 868 = i) ▸ st_868_ok
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 870; omega)
        · 
          by_cases h127 : i < 874
          · 
            by_cases h128 : i < 872
            · 
              by_cases h129 : i < 871
              · exact (by omega : 870 = i) ▸ st_870_ok
              · exact (by omega : 871 = i) ▸ st_871_ok
            · 
              by_cases h130 : i < 873
              · exact (by omega : 872 = i) ▸ st_872_ok
              · exact (by omega : 873 = i) ▸ st_873_ok
          · 
            by_cases h131 : i < 876
            · 
              by_cases h132 : i < 875
              · exact (by omega : 874 = i) ▸ st_874_ok
              · exact (by omega : 875 = i) ▸ st_875_ok
            · 
              by_cases h133 : i < 877
              · exact (by omega : 876 = i) ▸ st_876_ok
              · 
                by_cases h134 : i < 878
                · exact (by omega : 877 = i) ▸ st_877_ok
                · exact (by omega : 878 = i) ▸ st_878_ok

end SigmaS1P9

end XYXAvoid
