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
# Pure-Kernel `W_sigma` Verification Part 14 for `S1` (states 1406..1482)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P14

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

private def st_1406 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T])] 1)
private def h2 : HereWit := (DF 2)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_1406 1 [F] h2 = true := rfl
private def t3 : ShortTree := (PL 2 1)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [F,F] t3 = true := rfl
private def h5 : HereWit := (DF 4)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1406 1 [F,T] h5 = true := rfl
private def t6 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1385 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) PF) PF)))
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [F,T,F] t6 = true := rfl
private def t7 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1376 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1407 0 2 0 0 [0,4,1,2,3,6,5]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [F,T,T] t7 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def t8 : ShortTree := (PL 4 0)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [T] t8 = true := rfl
private def t0 : ShortTree := SN none t1 t8
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1406 1 T [] t0 = true := checkShortTree_node_of rfl t1_ok t8_ok
private theorem st_1406_ok : ∃ st mv, certSigmaS1Tbl.get 1406 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1406) (mv := MF 1 T (LS (SW 1952 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1407 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t10 : ShortTree := (PR 0 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1407 0 F [F] t10 = true := rfl
private def h12 : HereWit := (DF 0)
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_1407 0 [T] h12 = true := rfl
private def t13 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1948 1 0 0 0 [1,0,2]))) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_1407 0 F [F,T] t13 = true := rfl
private def t14 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1407 0 F [T,T] t14 = true := rfl
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_1407 0 F [T] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t9 : ShortTree := SN none t10 t11
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_1407 0 F [] t9 = true := checkShortTree_node_of rfl t10_ok t11_ok
private theorem st_1407_ok : ∃ st mv, certSigmaS1Tbl.get 1407 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1407) (mv := MF 0 F (LS (SW 1953 0 1 0 0 [0,1,2,3,4,5,6])) t9) rfl (checkSigmaMove_freeze_of rfl rfl t9_ok)

private def st_1408 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T])] 1)
private def h17 : HereWit := (DF 2)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_1408 1 [F] h17 = true := rfl
private def t18 : ShortTree := (PR 2 2)
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [F,F] t18 = true := rfl
private def h20 : HereWit := (DF 4)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_1408 1 [T,F] h20 = true := rfl
private def t21 : ShortTree := (PR 4 0)
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [F,T,F] t21 = true := rfl
private def h23 : HereWit := (DF 4)
private theorem h23_ok : checkHereWit certSigmaS1Tbl st_1408 1 [T,T,F] h23 = true := rfl
private def t24 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1337 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [F,T,T,F] t24 = true := rfl
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [T,T,T,F] t25 = true := rfl
private def t22 : ShortTree := SN (some h23) t24 t25
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [T,T,F] t22 = true := checkShortTree_node_of h23_ok t24_ok t25_ok
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t26 : ShortTree := (PR 4 0)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [T] t26 = true := rfl
private def t15 : ShortTree := SN none t16 t26
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1408 1 F [] t15 = true := checkShortTree_node_of rfl t16_ok t26_ok
private theorem st_1408_ok : ∃ st mv, certSigmaS1Tbl.get 1408 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1408) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def st_1409 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T])] 1)
private def t28 : ShortTree := (PR 4 0)
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [F] t28 = true := rfl
private def h30 : HereWit := (DF 4)
private theorem h30_ok : checkHereWit certSigmaS1Tbl st_1409 1 [T] h30 = true := rfl
private def t31 : ShortTree := (PR 4 0)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [F,T] t31 = true := rfl
private def h33 : HereWit := (DF 4)
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_1409 1 [T,T] h33 = true := rfl
private def h35 : HereWit := (DF 4)
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_1409 1 [F,T,T] h35 = true := rfl
private def h37 : HereWit := (DF 2)
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_1409 1 [F,F,T,T] h37 = true := rfl
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [F,F,F,T,T] t38 = true := rfl
private def t39 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1401 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [T,F,F,T,T] t39 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [F,F,T,T] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t40 : ShortTree := (PR 4 0)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [T,F,T,T] t40 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t40
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [F,T,T] t34 = true := checkShortTree_node_of h35_ok t36_ok t40_ok
private def t41 : ShortTree := PF
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [T,T,T] t41 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t41
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [T,T] t32 = true := checkShortTree_node_of h33_ok t34_ok t41_ok
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [T] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def t27 : ShortTree := SN none t28 t29
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1409 1 F [] t27 = true := checkShortTree_node_of rfl t28_ok t29_ok
private theorem st_1409_ok : ∃ st mv, certSigmaS1Tbl.get 1409 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1409) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t27) rfl (checkSigmaMove_freeze_of rfl rfl t27_ok)

private def st_1410 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h44 : HereWit := (DF 2)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_1410 1 [F] h44 = true := rfl
private def t45 : ShortTree := (PL 2 1)
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [F,F] t45 = true := rfl
private def h47 : HereWit := (DF 4)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_1410 1 [F,T] h47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1344 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [F,T,F] t48 = true := rfl
private def t49 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [F,T,T] t49 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [F,T] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [F] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def t50 : ShortTree := (PL 4 0)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [T] t50 = true := rfl
private def t42 : ShortTree := SN none t43 t50
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1410 1 T [] t42 = true := checkShortTree_node_of rfl t43_ok t50_ok
private theorem st_1410_ok : ∃ st mv, certSigmaS1Tbl.get 1410 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1410) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t42) rfl (checkSigmaMove_freeze_of rfl rfl t42_ok)

private def st_1411 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h53 : HereWit := (DF 2)
private theorem h53_ok : checkHereWit certSigmaS1Tbl st_1411 1 [F] h53 = true := rfl
private def t54 : ShortTree := (PL 2 1)
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [F,F] t54 = true := rfl
private def h56 : HereWit := (DF 4)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1411 1 [F,T] h56 = true := rfl
private def t57 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1407 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1386 0 2 0 0 [4,0,2,1,3,5,6])))) PF) PF))) PF) PF)))
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [F,T,F] t57 = true := rfl
private def t58 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [F,T,T] t58 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [F,T] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t52 : ShortTree := SN (some h53) t54 t55
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [F] t52 = true := checkShortTree_node_of h53_ok t54_ok t55_ok
private def t59 : ShortTree := (PL 4 0)
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [T] t59 = true := rfl
private def t51 : ShortTree := SN none t52 t59
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1411 1 T [] t51 = true := checkShortTree_node_of rfl t52_ok t59_ok
private theorem st_1411_ok : ∃ st mv, certSigmaS1Tbl.get 1411 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1411) (mv := MF 1 T (LS (SW 1954 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def st_1412 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T])] 1)
private def t60 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1368 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1412 1 F [] t60 = true := rfl
private theorem st_1412_ok : ∃ st mv, certSigmaS1Tbl.get 1412 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1412) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t60) rfl (checkSigmaMove_freeze_of rfl rfl t60_ok)

private def st_1413 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T])] 1)
private def t62 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1312 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1413 1 T [F] t62 = true := rfl
private def t63 : ShortTree := (PL 4 0)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1413 1 T [T] t63 = true := rfl
private def t61 : ShortTree := SN none t62 t63
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_1413 1 T [] t61 = true := checkShortTree_node_of rfl t62_ok t63_ok
private theorem st_1413_ok : ∃ st mv, certSigmaS1Tbl.get 1413 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1413) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t61) rfl (checkSigmaMove_freeze_of rfl rfl t61_ok)

private def st_1414 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T])] 1)
private def t65 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1377 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_1414 1 T [F] t65 = true := rfl
private def t66 : ShortTree := (PL 4 0)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1414 1 T [T] t66 = true := rfl
private def t64 : ShortTree := SN none t65 t66
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1414 1 T [] t64 = true := checkShortTree_node_of rfl t65_ok t66_ok
private theorem st_1414_ok : ∃ st mv, certSigmaS1Tbl.get 1414 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1414) (mv := MF 1 T (LS (SW 1955 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t64) rfl (checkSigmaMove_freeze_of rfl rfl t64_ok)

private def st_1415 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def h69 : HereWit := (DF 1)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F] h69 = true := rfl
private def t70 : ShortTree := (PR 1 2)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F] t70 = true := rfl
private def h72_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,T]] [T] [])] 3)
private def d73_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d73_tl_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 9 d73_tl = true := rfl
private def d74 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 8) d74 = true := rfl
private def d73_l8 : List DesubTree := d74 :: d73_tl
private theorem d73_l8_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 8 d73_l8 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DL 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 7) d75 = true := rfl
private def d73_l7 : List DesubTree := d75 :: d73_l8
private theorem d73_l7_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 7 d73_l7 = true := checkDesubChildren_cons_of d75_ok d73_l8_ok
private def d76 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1)])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 6) d76 = true := rfl
private def d73_l6 : List DesubTree := d76 :: d73_l7
private theorem d73_l6_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 6 d73_l6 = true := checkDesubChildren_cons_of d76_ok d73_l7_ok
private def d77 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 5) d77 = true := rfl
private def d73_l5 : List DesubTree := d77 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 5 d73_l5 = true := checkDesubChildren_cons_of d77_ok d73_l6_ok
private def d78 : DesubTree := (DL 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 4) d78 = true := rfl
private def d73_l4 : List DesubTree := d78 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 4 d73_l4 = true := checkDesubChildren_cons_of d78_ok d73_l5_ok
private def d79 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 3) d79 = true := rfl
private def d73_l3 : List DesubTree := d79 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 3 d73_l3 = true := checkDesubChildren_cons_of d79_ok d73_l4_ok
private def d80 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 2) d80 = true := rfl
private def d73_l2 : List DesubTree := d80 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 2 d73_l2 = true := checkDesubChildren_cons_of d80_ok d73_l3_ok
private def d81 : DesubTree := (DL 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 1) d81 = true := rfl
private def d73_l1 : List DesubTree := d81 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 1 d73_l1 = true := checkDesubChildren_cons_of d81_ok d73_l2_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 0) d82 = true := rfl
private def d73_l0 : List DesubTree := d82 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d82_ok d73_l1_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h72_st A0 d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def h72 : HereWit := HD d73
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,F] h72 = true := checkHereWit_deadDesub_of (st' := h72_st) rfl d73_ok
private def h84_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,T]] [T] [])] 3)
private def d85_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d85_tl_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 9 d85_tl = true := rfl
private def d86 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 8) d86 = true := rfl
private def d85_l8 : List DesubTree := d86 :: d85_tl
private theorem d85_l8_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 8 d85_l8 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d87 : DesubTree := (DL 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 7) d87 = true := rfl
private def d85_l7 : List DesubTree := d87 :: d85_l8
private theorem d85_l7_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 7 d85_l7 = true := checkDesubChildren_cons_of d87_ok d85_l8_ok
private def d88 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 6) d88 = true := rfl
private def d85_l6 : List DesubTree := d88 :: d85_l7
private theorem d85_l6_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 6 d85_l6 = true := checkDesubChildren_cons_of d88_ok d85_l7_ok
private def d89 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 5) d89 = true := rfl
private def d85_l5 : List DesubTree := d89 :: d85_l6
private theorem d85_l5_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 5 d85_l5 = true := checkDesubChildren_cons_of d89_ok d85_l6_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 4) d90 = true := rfl
private def d85_l4 : List DesubTree := d90 :: d85_l5
private theorem d85_l4_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 4 d85_l4 = true := checkDesubChildren_cons_of d90_ok d85_l5_ok
private def d91 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 3) d91 = true := rfl
private def d85_l3 : List DesubTree := d91 :: d85_l4
private theorem d85_l3_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 3 d85_l3 = true := checkDesubChildren_cons_of d91_ok d85_l4_ok
private def d92 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1)])
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 2) d92 = true := rfl
private def d85_l2 : List DesubTree := d92 :: d85_l3
private theorem d85_l2_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 2 d85_l2 = true := checkDesubChildren_cons_of d92_ok d85_l3_ok
private def d93 : DesubTree := (DL 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 1) d93 = true := rfl
private def d85_l1 : List DesubTree := d93 :: d85_l2
private theorem d85_l1_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 1 d85_l1 = true := checkDesubChildren_cons_of d93_ok d85_l2_ok
private def d94 : DesubTree := (DL 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h84_st (A0.setS 0 0) d94 = true := rfl
private def d85_l0 : List DesubTree := d94 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS1Tbl h84_st A0 0 T 0 d85_l0 = true := checkDesubChildren_cons_of d94_ok d85_l1_ok
private def d85 : DesubTree := BS 0 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h84_st A0 d85 = true := checkDesubTree_branchS_of rfl d85_l0_ok
private def h84 : HereWit := HD d85
private theorem h84_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,F] h84 = true := checkHereWit_deadDesub_of (st' := h84_st) rfl d85_ok
private def t95 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 1957 0 1 3 0 [1,0,2,3,4,5,6,7,8]))) (SN (some (DF 8)) (PR 8 2) (PR 1 2)) PF)))
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,F] t95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,F] t96 = true := rfl
private def t83 : ShortTree := SN (some h84) t95 t96
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,F] t83 = true := checkShortTree_node_of h84_ok t95_ok t96_ok
private def t97 : ShortTree := (PR 8 2)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,F] t97 = true := rfl
private def t71 : ShortTree := SN (some h72) t83 t97
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F] t71 = true := checkShortTree_node_of h72_ok t83_ok t97_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def h99 : HereWit := (HS (SW 2665 0 1 3 0 [1,0,2,3,4,5,6,7,8]))
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T] h99 = true := rfl
private def h101_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,T]] [T] [])] 3)
private def d102_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d102_tl_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 9 d102_tl = true := rfl
private def d103 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 8) d103 = true := rfl
private def d102_l8 : List DesubTree := d103 :: d102_tl
private theorem d102_l8_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 8 d102_l8 = true := checkDesubChildren_cons_of d103_ok d102_tl_ok
private def d104 : DesubTree := (DL 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 7) d104 = true := rfl
private def d102_l7 : List DesubTree := d104 :: d102_l8
private theorem d102_l7_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 7 d102_l7 = true := checkDesubChildren_cons_of d104_ok d102_l8_ok
private def d105 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 6) d105 = true := rfl
private def d102_l6 : List DesubTree := d105 :: d102_l7
private theorem d102_l6_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 6 d102_l6 = true := checkDesubChildren_cons_of d105_ok d102_l7_ok
private def d106 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 5) d106 = true := rfl
private def d102_l5 : List DesubTree := d106 :: d102_l6
private theorem d102_l5_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 5 d102_l5 = true := checkDesubChildren_cons_of d106_ok d102_l6_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 4) d107 = true := rfl
private def d102_l4 : List DesubTree := d107 :: d102_l5
private theorem d102_l4_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 4 d102_l4 = true := checkDesubChildren_cons_of d107_ok d102_l5_ok
private def d108 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 3) d108 = true := rfl
private def d102_l3 : List DesubTree := d108 :: d102_l4
private theorem d102_l3_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 3 d102_l3 = true := checkDesubChildren_cons_of d108_ok d102_l4_ok
private def d109 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 2) d109 = true := rfl
private def d102_l2 : List DesubTree := d109 :: d102_l3
private theorem d102_l2_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 2 d102_l2 = true := checkDesubChildren_cons_of d109_ok d102_l3_ok
private def d110 : DesubTree := (DL 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 1) d110 = true := rfl
private def d102_l1 : List DesubTree := d110 :: d102_l2
private theorem d102_l1_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 1 d102_l1 = true := checkDesubChildren_cons_of d110_ok d102_l2_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 0) d111 = true := rfl
private def d102_l0 : List DesubTree := d111 :: d102_l1
private theorem d102_l0_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 0 d102_l0 = true := checkDesubChildren_cons_of d111_ok d102_l1_ok
private def d102 : DesubTree := BS 0 d102_l0
private theorem d102_ok : checkDesubTree certSigmaS1Tbl h101_st A0 d102 = true := checkDesubTree_branchS_of rfl d102_l0_ok
private def h101 : HereWit := HD d102
private theorem h101_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T] h101 = true := checkHereWit_deadDesub_of (st' := h101_st) rfl d102_ok
private def h113 : HereWit := (DF 1)
private theorem h113_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,F,T] h113 = true := rfl
private def t114 : ShortTree := PF
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,F,T] t114 = true := rfl
private def h116_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,F,T,T]] [T] [])] 3)
private def d117_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 9 d117_tl = true := rfl
private def d118 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 8) d118 = true := rfl
private def d117_l8 : List DesubTree := d118 :: d117_tl
private theorem d117_l8_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 8 d117_l8 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DL 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 7) d119 = true := rfl
private def d117_l7 : List DesubTree := d119 :: d117_l8
private theorem d117_l7_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 7 d117_l7 = true := checkDesubChildren_cons_of d119_ok d117_l8_ok
private def d120 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1)])
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 6) d120 = true := rfl
private def d117_l6 : List DesubTree := d120 :: d117_l7
private theorem d117_l6_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 6 d117_l6 = true := checkDesubChildren_cons_of d120_ok d117_l7_ok
private def d121 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 5) d121 = true := rfl
private def d117_l5 : List DesubTree := d121 :: d117_l6
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 5 d117_l5 = true := checkDesubChildren_cons_of d121_ok d117_l6_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 4) d122 = true := rfl
private def d117_l4 : List DesubTree := d122 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 4 d117_l4 = true := checkDesubChildren_cons_of d122_ok d117_l5_ok
private def d123 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 3) d123 = true := rfl
private def d117_l3 : List DesubTree := d123 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 3 d117_l3 = true := checkDesubChildren_cons_of d123_ok d117_l4_ok
private def d124 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 2) d124 = true := rfl
private def d117_l2 : List DesubTree := d124 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 2 d117_l2 = true := checkDesubChildren_cons_of d124_ok d117_l3_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 1) d125 = true := rfl
private def d117_l1 : List DesubTree := d125 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 1 d117_l1 = true := checkDesubChildren_cons_of d125_ok d117_l2_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setS 0 0) d126 = true := rfl
private def d117_l0 : List DesubTree := d126 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 T 0 d117_l0 = true := checkDesubChildren_cons_of d126_ok d117_l1_ok
private def d117 : DesubTree := BS 0 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h116_st A0 d117 = true := checkDesubTree_branchS_of rfl d117_l0_ok
private def h116 : HereWit := HD d117
private theorem h116_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,F,F,T] h116 = true := checkHereWit_deadDesub_of (st' := h116_st) rfl d117_ok
private def h128_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,F,T,T]] [T] [])] 3)
private def d129_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d129_tl_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 9 d129_tl = true := rfl
private def d130 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 8) d130 = true := rfl
private def d129_l8 : List DesubTree := d130 :: d129_tl
private theorem d129_l8_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 8 d129_l8 = true := checkDesubChildren_cons_of d130_ok d129_tl_ok
private def d131 : DesubTree := (DL 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 7) d131 = true := rfl
private def d129_l7 : List DesubTree := d131 :: d129_l8
private theorem d129_l7_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 7 d129_l7 = true := checkDesubChildren_cons_of d131_ok d129_l8_ok
private def d132 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 6) d132 = true := rfl
private def d129_l6 : List DesubTree := d132 :: d129_l7
private theorem d129_l6_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 6 d129_l6 = true := checkDesubChildren_cons_of d132_ok d129_l7_ok
private def d133 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 5) d133 = true := rfl
private def d129_l5 : List DesubTree := d133 :: d129_l6
private theorem d129_l5_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 5 d129_l5 = true := checkDesubChildren_cons_of d133_ok d129_l6_ok
private def d134 : DesubTree := (DL 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 4) d134 = true := rfl
private def d129_l4 : List DesubTree := d134 :: d129_l5
private theorem d129_l4_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 4 d129_l4 = true := checkDesubChildren_cons_of d134_ok d129_l5_ok
private def d135 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 3) d135 = true := rfl
private def d129_l3 : List DesubTree := d135 :: d129_l4
private theorem d129_l3_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 3 d129_l3 = true := checkDesubChildren_cons_of d135_ok d129_l4_ok
private def d136 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 2) d136 = true := rfl
private def d129_l2 : List DesubTree := d136 :: d129_l3
private theorem d129_l2_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 2 d129_l2 = true := checkDesubChildren_cons_of d136_ok d129_l3_ok
private def d137 : DesubTree := (DL 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 1) d137 = true := rfl
private def d129_l1 : List DesubTree := d137 :: d129_l2
private theorem d129_l1_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 1 d129_l1 = true := checkDesubChildren_cons_of d137_ok d129_l2_ok
private def d138 : DesubTree := (DL 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setS 0 0) d138 = true := rfl
private def d129_l0 : List DesubTree := d138 :: d129_l1
private theorem d129_l0_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 T 0 d129_l0 = true := checkDesubChildren_cons_of d138_ok d129_l1_ok
private def d129 : DesubTree := BS 0 d129_l0
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h128_st A0 d129 = true := checkDesubTree_branchS_of rfl d129_l0_ok
private def h128 : HereWit := HD d129
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,F,F,T] h128 = true := checkHereWit_deadDesub_of (st' := h128_st) rfl d129_ok
private def h140 : HereWit := (DF 1)
private theorem h140_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,F,T,F,F,T] h140 = true := rfl
private def t141 : ShortTree := PF
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,F,T,F,F,T] t141 = true := rfl
private def h143 : HereWit := (DF 1)
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,F,F,T,F,F,T] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,F,F,T,F,F,T] t144 = true := rfl
private def h146_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d147_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d147_tl_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 10 d147_tl = true := rfl
private def d148 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 9) d148 = true := rfl
private def d147_l9 : List DesubTree := d148 :: d147_tl
private theorem d147_l9_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 9 d147_l9 = true := checkDesubChildren_cons_of d148_ok d147_tl_ok
private def d149 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d149_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 8) d149 = true := rfl
private def d147_l8 : List DesubTree := d149 :: d147_l9
private theorem d147_l8_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 8 d147_l8 = true := checkDesubChildren_cons_of d149_ok d147_l9_ok
private def d150 : DesubTree := (DL 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 7) d150 = true := rfl
private def d147_l7 : List DesubTree := d150 :: d147_l8
private theorem d147_l7_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 7 d147_l7 = true := checkDesubChildren_cons_of d150_ok d147_l8_ok
private def d151 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 6) d151 = true := rfl
private def d147_l6 : List DesubTree := d151 :: d147_l7
private theorem d147_l6_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 6 d147_l6 = true := checkDesubChildren_cons_of d151_ok d147_l7_ok
private def d152 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 5) d152 = true := rfl
private def d147_l5 : List DesubTree := d152 :: d147_l6
private theorem d147_l5_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 5 d147_l5 = true := checkDesubChildren_cons_of d152_ok d147_l6_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 4) d153 = true := rfl
private def d147_l4 : List DesubTree := d153 :: d147_l5
private theorem d147_l4_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 4 d147_l4 = true := checkDesubChildren_cons_of d153_ok d147_l5_ok
private def d154 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 3) d154 = true := rfl
private def d147_l3 : List DesubTree := d154 :: d147_l4
private theorem d147_l3_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 3 d147_l3 = true := checkDesubChildren_cons_of d154_ok d147_l4_ok
private def d155 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 2) d155 = true := rfl
private def d147_l2 : List DesubTree := d155 :: d147_l3
private theorem d147_l2_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 2 d147_l2 = true := checkDesubChildren_cons_of d155_ok d147_l3_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 1) d156 = true := rfl
private def d147_l1 : List DesubTree := d156 :: d147_l2
private theorem d147_l1_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 1 d147_l1 = true := checkDesubChildren_cons_of d156_ok d147_l2_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h146_st (A0.setS 0 0) d157 = true := rfl
private def d147_l0 : List DesubTree := d157 :: d147_l1
private theorem d147_l0_ok : checkDesubChildren certSigmaS1Tbl h146_st A0 0 T 0 d147_l0 = true := checkDesubChildren_cons_of d157_ok d147_l1_ok
private def d147 : DesubTree := BS 0 d147_l0
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h146_st A0 d147 = true := checkDesubTree_branchS_of rfl d147_l0_ok
private def h146 : HereWit := HD d147
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,T,F,F,T,F,F,T] h146 = true := checkHereWit_deadDesub_of (st' := h146_st) rfl d147_ok
private def h159_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d160_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d160_tl_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 9 d160_tl = true := rfl
private def d161 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 8) d161 = true := rfl
private def d160_l8 : List DesubTree := d161 :: d160_tl
private theorem d160_l8_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 8 d160_l8 = true := checkDesubChildren_cons_of d161_ok d160_tl_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 7) d162 = true := rfl
private def d160_l7 : List DesubTree := d162 :: d160_l8
private theorem d160_l7_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 7 d160_l7 = true := checkDesubChildren_cons_of d162_ok d160_l8_ok
private def d163 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d163_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 6) d163 = true := rfl
private def d160_l6 : List DesubTree := d163 :: d160_l7
private theorem d160_l6_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 6 d160_l6 = true := checkDesubChildren_cons_of d163_ok d160_l7_ok
private def d164 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d164_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 5) d164 = true := rfl
private def d160_l5 : List DesubTree := d164 :: d160_l6
private theorem d160_l5_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 5 d160_l5 = true := checkDesubChildren_cons_of d164_ok d160_l6_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 4) d165 = true := rfl
private def d160_l4 : List DesubTree := d165 :: d160_l5
private theorem d160_l4_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 4 d160_l4 = true := checkDesubChildren_cons_of d165_ok d160_l5_ok
private def d166 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 3) d166 = true := rfl
private def d160_l3 : List DesubTree := d166 :: d160_l4
private theorem d160_l3_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 3 d160_l3 = true := checkDesubChildren_cons_of d166_ok d160_l4_ok
private def d167 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 2) d167 = true := rfl
private def d160_l2 : List DesubTree := d167 :: d160_l3
private theorem d160_l2_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 2 d160_l2 = true := checkDesubChildren_cons_of d167_ok d160_l3_ok
private def d168 : DesubTree := (DL 0)
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 1) d168 = true := rfl
private def d160_l1 : List DesubTree := d168 :: d160_l2
private theorem d160_l1_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 1 d160_l1 = true := checkDesubChildren_cons_of d168_ok d160_l2_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h159_st (A0.setS 0 0) d169 = true := rfl
private def d160_l0 : List DesubTree := d169 :: d160_l1
private theorem d160_l0_ok : checkDesubChildren certSigmaS1Tbl h159_st A0 0 T 0 d160_l0 = true := checkDesubChildren_cons_of d169_ok d160_l1_ok
private def d160 : DesubTree := BS 0 d160_l0
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h159_st A0 d160 = true := checkDesubTree_branchS_of rfl d160_l0_ok
private def h159 : HereWit := HD d160
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,T,F,F,T,F,F,T] h159 = true := checkHereWit_deadDesub_of (st' := h159_st) rfl d160_ok
private def t170 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 8)) (PR 8 2) (SL (HS (SW 1958 0 1 3 0 [1,0,2,3,4,5,6,7,8])))))
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,T,F,F,T,F,F,T] t170 = true := rfl
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,T,F,F,T,F,F,T] t171 = true := rfl
private def t158 : ShortTree := SN (some h159) t170 t171
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,T,F,F,T,F,F,T] t158 = true := checkShortTree_node_of h159_ok t170_ok t171_ok
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,T,F,F,T,F,F,T] t172 = true := rfl
private def t145 : ShortTree := SN (some h146) t158 t172
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,F,F,T,F,F,T] t145 = true := checkShortTree_node_of h146_ok t158_ok t172_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,F,T,F,F,T] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t139 : ShortTree := SN (some h140) t141 t142
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,F,F,T] t139 = true := checkShortTree_node_of h140_ok t141_ok t142_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,F,F,T] t173 = true := rfl
private def t127 : ShortTree := SN (some h128) t139 t173
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,F,F,T] t127 = true := checkShortTree_node_of h128_ok t139_ok t173_ok
private def h175 : HereWit := (HS (SW 1959 0 1 3 0 [1,0,2,3,4,5,6,7,8]))
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,T,F,F,T] h175 = true := rfl
private def h177 : HereWit := (DF 8)
private theorem h177_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,T,F,F,T] h177 = true := rfl
private def t178 : ShortTree := (PR 8 2)
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,T,F,F,T] t178 = true := rfl
private def h180_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d181_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d181_tl_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 10 d181_tl = true := rfl
private def d182 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d182_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 9) d182 = true := rfl
private def d181_l9 : List DesubTree := d182 :: d181_tl
private theorem d181_l9_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 9 d181_l9 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d183 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d183_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 8) d183 = true := rfl
private def d181_l8 : List DesubTree := d183 :: d181_l9
private theorem d181_l8_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 8 d181_l8 = true := checkDesubChildren_cons_of d183_ok d181_l9_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 7) d184 = true := rfl
private def d181_l7 : List DesubTree := d184 :: d181_l8
private theorem d181_l7_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 7 d181_l7 = true := checkDesubChildren_cons_of d184_ok d181_l8_ok
private def d185 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 6) d185 = true := rfl
private def d181_l6 : List DesubTree := d185 :: d181_l7
private theorem d181_l6_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 6 d181_l6 = true := checkDesubChildren_cons_of d185_ok d181_l7_ok
private def d186 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 5) d186 = true := rfl
private def d181_l5 : List DesubTree := d186 :: d181_l6
private theorem d181_l5_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 5 d181_l5 = true := checkDesubChildren_cons_of d186_ok d181_l6_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 4) d187 = true := rfl
private def d181_l4 : List DesubTree := d187 :: d181_l5
private theorem d181_l4_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 4 d181_l4 = true := checkDesubChildren_cons_of d187_ok d181_l5_ok
private def d188 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 3) d188 = true := rfl
private def d181_l3 : List DesubTree := d188 :: d181_l4
private theorem d181_l3_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 3 d181_l3 = true := checkDesubChildren_cons_of d188_ok d181_l4_ok
private def d189 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 2) d189 = true := rfl
private def d181_l2 : List DesubTree := d189 :: d181_l3
private theorem d181_l2_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 2 d181_l2 = true := checkDesubChildren_cons_of d189_ok d181_l3_ok
private def d190 : DesubTree := (DL 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 1) d190 = true := rfl
private def d181_l1 : List DesubTree := d190 :: d181_l2
private theorem d181_l1_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 1 d181_l1 = true := checkDesubChildren_cons_of d190_ok d181_l2_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h180_st (A0.setS 0 0) d191 = true := rfl
private def d181_l0 : List DesubTree := d191 :: d181_l1
private theorem d181_l0_ok : checkDesubChildren certSigmaS1Tbl h180_st A0 0 T 0 d181_l0 = true := checkDesubChildren_cons_of d191_ok d181_l1_ok
private def d181 : DesubTree := BS 0 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS1Tbl h180_st A0 d181 = true := checkDesubTree_branchS_of rfl d181_l0_ok
private def h180 : HereWit := HD d181
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,F,T,T,F,F,T] h180 = true := checkHereWit_deadDesub_of (st' := h180_st) rfl d181_ok
private def h193_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d194_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d194_tl_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 9 d194_tl = true := rfl
private def d195 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 8) d195 = true := rfl
private def d194_l8 : List DesubTree := d195 :: d194_tl
private theorem d194_l8_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 8 d194_l8 = true := checkDesubChildren_cons_of d195_ok d194_tl_ok
private def d196 : DesubTree := (DL 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 7) d196 = true := rfl
private def d194_l7 : List DesubTree := d196 :: d194_l8
private theorem d194_l7_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 7 d194_l7 = true := checkDesubChildren_cons_of d196_ok d194_l8_ok
private def d197 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d197_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 6) d197 = true := rfl
private def d194_l6 : List DesubTree := d197 :: d194_l7
private theorem d194_l6_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 6 d194_l6 = true := checkDesubChildren_cons_of d197_ok d194_l7_ok
private def d198 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 5) d198 = true := rfl
private def d194_l5 : List DesubTree := d198 :: d194_l6
private theorem d194_l5_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 5 d194_l5 = true := checkDesubChildren_cons_of d198_ok d194_l6_ok
private def d199 : DesubTree := (DL 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 4) d199 = true := rfl
private def d194_l4 : List DesubTree := d199 :: d194_l5
private theorem d194_l4_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 4 d194_l4 = true := checkDesubChildren_cons_of d199_ok d194_l5_ok
private def d200 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d200_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 3) d200 = true := rfl
private def d194_l3 : List DesubTree := d200 :: d194_l4
private theorem d194_l3_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 3 d194_l3 = true := checkDesubChildren_cons_of d200_ok d194_l4_ok
private def d201 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d201_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 2) d201 = true := rfl
private def d194_l2 : List DesubTree := d201 :: d194_l3
private theorem d194_l2_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 2 d194_l2 = true := checkDesubChildren_cons_of d201_ok d194_l3_ok
private def d202 : DesubTree := (DL 0)
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 1) d202 = true := rfl
private def d194_l1 : List DesubTree := d202 :: d194_l2
private theorem d194_l1_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 1 d194_l1 = true := checkDesubChildren_cons_of d202_ok d194_l2_ok
private def d203 : DesubTree := (DL 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h193_st (A0.setS 0 0) d203 = true := rfl
private def d194_l0 : List DesubTree := d203 :: d194_l1
private theorem d194_l0_ok : checkDesubChildren certSigmaS1Tbl h193_st A0 0 T 0 d194_l0 = true := checkDesubChildren_cons_of d203_ok d194_l1_ok
private def d194 : DesubTree := BS 0 d194_l0
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h193_st A0 d194 = true := checkDesubTree_branchS_of rfl d194_l0_ok
private def h193 : HereWit := HD d194
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,F,T,T,F,F,T] h193 = true := checkHereWit_deadDesub_of (st' := h193_st) rfl d194_ok
private def h205 : HereWit := (DF 1)
private theorem h205_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,F,T,F,T,T,F,F,T] h205 = true := rfl
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,F,T,F,T,T,F,F,T] t206 = true := rfl
private def h208_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d209_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d209_tl_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 9 d209_tl = true := rfl
private def d210 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 8) d210 = true := rfl
private def d209_l8 : List DesubTree := d210 :: d209_tl
private theorem d209_l8_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 8 d209_l8 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d211 : DesubTree := (DL 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 7) d211 = true := rfl
private def d209_l7 : List DesubTree := d211 :: d209_l8
private theorem d209_l7_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 7 d209_l7 = true := checkDesubChildren_cons_of d211_ok d209_l8_ok
private def d212 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1)])
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 6) d212 = true := rfl
private def d209_l6 : List DesubTree := d212 :: d209_l7
private theorem d209_l6_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 6 d209_l6 = true := checkDesubChildren_cons_of d212_ok d209_l7_ok
private def d213 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 5) d213 = true := rfl
private def d209_l5 : List DesubTree := d213 :: d209_l6
private theorem d209_l5_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 5 d209_l5 = true := checkDesubChildren_cons_of d213_ok d209_l6_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 4) d214 = true := rfl
private def d209_l4 : List DesubTree := d214 :: d209_l5
private theorem d209_l4_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 4 d209_l4 = true := checkDesubChildren_cons_of d214_ok d209_l5_ok
private def d215 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d215_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 3) d215 = true := rfl
private def d209_l3 : List DesubTree := d215 :: d209_l4
private theorem d209_l3_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 3 d209_l3 = true := checkDesubChildren_cons_of d215_ok d209_l4_ok
private def d216 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d216_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 2) d216 = true := rfl
private def d209_l2 : List DesubTree := d216 :: d209_l3
private theorem d209_l2_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 2 d209_l2 = true := checkDesubChildren_cons_of d216_ok d209_l3_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 1) d217 = true := rfl
private def d209_l1 : List DesubTree := d217 :: d209_l2
private theorem d209_l1_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 1 d209_l1 = true := checkDesubChildren_cons_of d217_ok d209_l2_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl h208_st (A0.setS 0 0) d218 = true := rfl
private def d209_l0 : List DesubTree := d218 :: d209_l1
private theorem d209_l0_ok : checkDesubChildren certSigmaS1Tbl h208_st A0 0 T 0 d209_l0 = true := checkDesubChildren_cons_of d218_ok d209_l1_ok
private def d209 : DesubTree := BS 0 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h208_st A0 d209 = true := checkDesubTree_branchS_of rfl d209_l0_ok
private def h208 : HereWit := HD d209
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_1415 2 [T,F,F,T,F,T,T,F,F,T] h208 = true := checkHereWit_deadDesub_of (st' := h208_st) rfl d209_ok
private def h220_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d221_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d221_tl_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 9 d221_tl = true := rfl
private def d222 : DesubTree := (BP 1 [(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d222_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 8) d222 = true := rfl
private def d221_l8 : List DesubTree := d222 :: d221_tl
private theorem d221_l8_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 8 d221_l8 = true := checkDesubChildren_cons_of d222_ok d221_tl_ok
private def d223 : DesubTree := (DL 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 7) d223 = true := rfl
private def d221_l7 : List DesubTree := d223 :: d221_l8
private theorem d221_l7_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 7 d221_l7 = true := checkDesubChildren_cons_of d223_ok d221_l8_ok
private def d224 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d224_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 6) d224 = true := rfl
private def d221_l6 : List DesubTree := d224 :: d221_l7
private theorem d221_l6_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 6 d221_l6 = true := checkDesubChildren_cons_of d224_ok d221_l7_ok
private def d225 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d225_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 5) d225 = true := rfl
private def d221_l5 : List DesubTree := d225 :: d221_l6
private theorem d221_l5_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 5 d221_l5 = true := checkDesubChildren_cons_of d225_ok d221_l6_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 4) d226 = true := rfl
private def d221_l4 : List DesubTree := d226 :: d221_l5
private theorem d221_l4_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 4 d221_l4 = true := checkDesubChildren_cons_of d226_ok d221_l5_ok
private def d227 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 3) d227 = true := rfl
private def d221_l3 : List DesubTree := d227 :: d221_l4
private theorem d221_l3_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 3 d221_l3 = true := checkDesubChildren_cons_of d227_ok d221_l4_ok
private def d228 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 2) d228 = true := rfl
private def d221_l2 : List DesubTree := d228 :: d221_l3
private theorem d221_l2_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 2 d221_l2 = true := checkDesubChildren_cons_of d228_ok d221_l3_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 1) d229 = true := rfl
private def d221_l1 : List DesubTree := d229 :: d221_l2
private theorem d221_l1_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 1 d221_l1 = true := checkDesubChildren_cons_of d229_ok d221_l2_ok
private def d230 : DesubTree := (DL 0)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h220_st (A0.setS 0 0) d230 = true := rfl
private def d221_l0 : List DesubTree := d230 :: d221_l1
private theorem d221_l0_ok : checkDesubChildren certSigmaS1Tbl h220_st A0 0 T 0 d221_l0 = true := checkDesubChildren_cons_of d230_ok d221_l1_ok
private def d221 : DesubTree := BS 0 d221_l0
private theorem d221_ok : checkDesubTree certSigmaS1Tbl h220_st A0 d221 = true := checkDesubTree_branchS_of rfl d221_l0_ok
private def h220 : HereWit := HD d221
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_1415 2 [F,T,F,F,T,F,T,T,F,F,T] h220 = true := checkHereWit_deadDesub_of (st' := h220_st) rfl d221_ok
private def t231 : ShortTree := (SL (DF 1))
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t232 = true := rfl
private def t219 : ShortTree := SN (some h220) t231 t232
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,F,F,T,F,T,T,F,F,T] t219 = true := checkShortTree_node_of h220_ok t231_ok t232_ok
private def t233 : ShortTree := (PR 1 2)
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,F,F,T,F,T,T,F,F,T] t233 = true := rfl
private def t207 : ShortTree := SN (some h208) t219 t233
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,F,T,F,T,T,F,F,T] t207 = true := checkShortTree_node_of h208_ok t219_ok t233_ok
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T,F,T,T,F,F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,F,T,T,F,F,T] t234 = true := rfl
private def t192 : ShortTree := SN (some h193) t204 t234
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,F,T,T,F,F,T] t192 = true := checkShortTree_node_of h193_ok t204_ok t234_ok
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,F,T,T,F,F,T] t235 = true := rfl
private def t179 : ShortTree := SN (some h180) t192 t235
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T,T,F,F,T] t179 = true := checkShortTree_node_of h180_ok t192_ok t235_ok
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T,T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,T,F,F,T] t236 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t236
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T,F,F,T] t174 = true := checkShortTree_node_of h175_ok t176_ok t236_ok
private def t115 : ShortTree := SN (some h116) t127 t174
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,F,T] t115 = true := checkShortTree_node_of h116_ok t127_ok t174_ok
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,F,T] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t237 : ShortTree := (PR 1 2)
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,F,T] t237 = true := rfl
private def t100 : ShortTree := SN (some h101) t112 t237
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [F,T] t100 = true := checkShortTree_node_of h101_ok t112_ok t237_ok
private def t238 : ShortTree := (PR 8 2)
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T,T] t238 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t238
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [T] t98 = true := checkShortTree_node_of h99_ok t100_ok t238_ok
private def t67 : ShortTree := SN none t68 t98
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1415 2 F [] t67 = true := checkShortTree_node_of rfl t68_ok t98_ok
private theorem st_1415_ok : ∃ st mv, certSigmaS1Tbl.get 1415 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1415) (mv := MF 2 F (LS (SW 1956 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t67) rfl (checkSigmaMove_freeze_of rfl rfl t67_ok)

private def st_1416 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [2] [] [F,T,F,T] [F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 1)
private def lst_1416 : SState := ⟨st_1416.frags, setBit4 st_1416.lmask 1⟩
private def d239_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])]
private theorem d239_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 6 d239_tl = true := rfl
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 5) d240 = true := rfl
private def d239_l5 : List DesubTree := d240 :: d239_tl
private theorem d239_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 5 d239_l5 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 4) d241 = true := rfl
private def d239_l4 : List DesubTree := d241 :: d239_l5
private theorem d239_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 4 d239_l4 = true := checkDesubChildren_cons_of d241_ok d239_l5_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 3) d242 = true := rfl
private def d239_l3 : List DesubTree := d242 :: d239_l4
private theorem d239_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 3 d239_l3 = true := checkDesubChildren_cons_of d242_ok d239_l4_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 2) d243 = true := rfl
private def d239_l2 : List DesubTree := d243 :: d239_l3
private theorem d239_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 2 d239_l2 = true := checkDesubChildren_cons_of d243_ok d239_l3_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 1) d244 = true := rfl
private def d239_l1 : List DesubTree := d244 :: d239_l2
private theorem d239_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 1 d239_l1 = true := checkDesubChildren_cons_of d244_ok d239_l2_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl lst_1416 (A0.setS 0 0) d245 = true := rfl
private def d239_l0 : List DesubTree := d245 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1416 A0 0 T 0 d239_l0 = true := checkDesubChildren_cons_of d245_ok d239_l1_ok
private def d239 : DesubTree := BS 0 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS1Tbl lst_1416 A0 d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def h248 : HereWit := (DF 2)
private theorem h248_ok : checkHereWit certSigmaS1Tbl st_1416 1 [F] h248 = true := rfl
private def t249 : ShortTree := (PR 2 2)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [F,F] t249 = true := rfl
private def h251 : HereWit := (DF 4)
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1416 1 [T,F] h251 = true := rfl
private def h253 : HereWit := (DF 4)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_1416 1 [F,T,F] h253 = true := rfl
private def t254 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)])]))) (SN (some (DF 4)) (PR 7 2) (PR 2 2)) PF)))
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [F,F,T,F] t254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [T,F,T,F] t255 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [F,T,F] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t256 : ShortTree := (PR 7 2)
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [T,T,F] t256 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t256
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [T,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t256_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [F] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t257 : ShortTree := (PR 4 0)
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [T] t257 = true := rfl
private def t246 : ShortTree := SN none t247 t257
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1416 1 F [] t246 = true := checkShortTree_node_of rfl t247_ok t257_ok
private theorem st_1416_ok : ∃ st mv, certSigmaS1Tbl.get 1416 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1416) (mv := MF 1 F (LD d239) t246) rfl (checkSigmaMove_freeze_of rfl d239_ok t246_ok)

private def st_1417 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [2] [] [F,F,T,F,T] [F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 1)
private def lst_1417 : SState := ⟨st_1417.frags, setBit4 st_1417.lmask 1⟩
private def d258_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 6 d258_tl = true := rfl
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 5) d259 = true := rfl
private def d258_l5 : List DesubTree := d259 :: d258_tl
private theorem d258_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 5 d258_l5 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 4) d260 = true := rfl
private def d258_l4 : List DesubTree := d260 :: d258_l5
private theorem d258_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 4 d258_l4 = true := checkDesubChildren_cons_of d260_ok d258_l5_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 3) d261 = true := rfl
private def d258_l3 : List DesubTree := d261 :: d258_l4
private theorem d258_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 3 d258_l3 = true := checkDesubChildren_cons_of d261_ok d258_l4_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 2) d262 = true := rfl
private def d258_l2 : List DesubTree := d262 :: d258_l3
private theorem d258_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 2 d258_l2 = true := checkDesubChildren_cons_of d262_ok d258_l3_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 1) d263 = true := rfl
private def d258_l1 : List DesubTree := d263 :: d258_l2
private theorem d258_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 1 d258_l1 = true := checkDesubChildren_cons_of d263_ok d258_l2_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl lst_1417 (A0.setS 0 0) d264 = true := rfl
private def d258_l0 : List DesubTree := d264 :: d258_l1
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1417 A0 0 T 0 d258_l0 = true := checkDesubChildren_cons_of d264_ok d258_l1_ok
private def d258 : DesubTree := BS 0 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl lst_1417 A0 d258 = true := checkDesubTree_branchS_of rfl d258_l0_ok
private def t266 : ShortTree := (PR 4 0)
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [F] t266 = true := rfl
private def h268 : HereWit := (DF 4)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_1417 1 [T] h268 = true := rfl
private def h270 : HereWit := (DF 4)
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_1417 1 [F,T] h270 = true := rfl
private def t271 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0)])]))) (SN (some (DF 4)) (PR 7 2) (PR 4 0)) PF)))
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [F,F,T] t271 = true := rfl
private def t272 : ShortTree := (PR 2 2)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [T,F,T] t272 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [F,T] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t273 : ShortTree := (PR 7 2)
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [T,T] t273 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t273
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [T] t267 = true := checkShortTree_node_of h268_ok t269_ok t273_ok
private def t265 : ShortTree := SN none t266 t267
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1417 1 F [] t265 = true := checkShortTree_node_of rfl t266_ok t267_ok
private theorem st_1417_ok : ∃ st mv, certSigmaS1Tbl.get 1417 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1417) (mv := MF 1 F (LD d258) t265) rfl (checkSigmaMove_freeze_of rfl d258_ok t265_ok)

private def st_1418 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 1)
private def t275 : ShortTree := (PL 5 0)
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [F] t275 = true := rfl
private def h277 : HereWit := (DF 5)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_1418 2 [T] h277 = true := rfl
private def h279 : HereWit := (DF 8)
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_1418 2 [T,F] h279 = true := rfl
private def t280 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5)]))) (SL (DF 3)) (SL (DF 5)))) PF) PF)) PF) PF)))
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [T,F,F] t280 = true := rfl
private def t281 : ShortTree := (PL 3 1)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [T,F,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [T,F] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t282 : ShortTree := (PL 3 1)
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [T,T] t282 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t282
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [T] t276 = true := checkShortTree_node_of h277_ok t278_ok t282_ok
private def t274 : ShortTree := SN none t275 t276
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_1418 2 T [] t274 = true := checkShortTree_node_of rfl t275_ok t276_ok
private theorem st_1418_ok : ∃ st mv, certSigmaS1Tbl.get 1418 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1418) (mv := MF 2 T (LD (BS 2 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5)])) t274) rfl (checkSigmaMove_freeze_of rfl rfl t274_ok)

private def st_1419 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def h285 : HereWit := (HS (SW 2687 0 1 0 0 [0,5,1,3,2,4,6]))
private theorem h285_ok : checkHereWit certSigmaS1Tbl st_1419 2 [F] h285 = true := rfl
private def h287 : HereWit := (DF 3)
private theorem h287_ok : checkHereWit certSigmaS1Tbl st_1419 2 [F,F] h287 = true := rfl
private def t288 : ShortTree := PF
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,F] t288 = true := rfl
private def h290 : HereWit := (HD (BP 0 [(DR 0),(DR 5),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 5),(DR 0)]))
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_1419 2 [F,F,T] h290 = true := rfl
private def h292 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0)]))
private theorem h292_ok : checkHereWit certSigmaS1Tbl st_1419 2 [F,F,T,F] h292 = true := rfl
private def t293 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,T,F,F] t293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) PF) PF))
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,T,F,T] t294 = true := rfl
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,T,F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t295 : ShortTree := (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 5),(DR 0),(DR 5),(DR 0),(DR 0),(DR 0),(DR 5),(DR 0)]))) (SN (some (DF 3)) PF (SL (DF 3))) (SN (some (DF 5)) (SL (DF 8)) PF))) PF) PF)) PF) PF)
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,T,T] t295 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t295
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F,T] t289 = true := checkShortTree_node_of h290_ok t291_ok t295_ok
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t296 : ShortTree := (PL 5 0)
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F,T] t296 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t296
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [F] t284 = true := checkShortTree_node_of h285_ok t286_ok t296_ok
private def t297 : ShortTree := (PL 5 0)
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [T] t297 = true := rfl
private def t283 : ShortTree := SN none t284 t297
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1419 2 T [] t283 = true := checkShortTree_node_of rfl t284_ok t297_ok
private theorem st_1419_ok : ∃ st mv, certSigmaS1Tbl.get 1419 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1419) (mv := MF 2 T (LD (BS 2 [(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)])) t283) rfl (checkSigmaMove_freeze_of rfl rfl t283_ok)

private def st_1420 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [2] [] [F,F,T,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 1)
private def lst_1420 : SState := ⟨st_1420.frags, setBit4 st_1420.lmask 1⟩
private def d298_tl : List DesubTree := [(DR 0),(DR 0)]
private theorem d298_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 7 d298_tl = true := rfl
private def d299_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d299_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1420 (A0.setP 0 6) 0 T 4 d299_tl = true := rfl
private def d300 : DesubTree := (BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d300_ok : checkDesubTree certSigmaS1Tbl lst_1420 ((A0.setP 0 6).setS 0 3) d300 = true := rfl
private def d299_l3 : List DesubTree := d300 :: d299_tl
private theorem d299_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1420 (A0.setP 0 6) 0 T 3 d299_l3 = true := checkDesubChildren_cons_of d300_ok d299_tl_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl lst_1420 ((A0.setP 0 6).setS 0 2) d301 = true := rfl
private def d299_l2 : List DesubTree := d301 :: d299_l3
private theorem d299_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1420 (A0.setP 0 6) 0 T 2 d299_l2 = true := checkDesubChildren_cons_of d301_ok d299_l3_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl lst_1420 ((A0.setP 0 6).setS 0 1) d302 = true := rfl
private def d299_l1 : List DesubTree := d302 :: d299_l2
private theorem d299_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1420 (A0.setP 0 6) 0 T 1 d299_l1 = true := checkDesubChildren_cons_of d302_ok d299_l2_ok
private def d303 : DesubTree := (DL 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl lst_1420 ((A0.setP 0 6).setS 0 0) d303 = true := rfl
private def d299_l0 : List DesubTree := d303 :: d299_l1
private theorem d299_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1420 (A0.setP 0 6) 0 T 0 d299_l0 = true := checkDesubChildren_cons_of d303_ok d299_l1_ok
private def d299 : DesubTree := BS 0 d299_l0
private theorem d299_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 6) d299 = true := checkDesubTree_branchS_of rfl d299_l0_ok
private def d298_l6 : List DesubTree := d299 :: d298_tl
private theorem d298_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 6 d298_l6 = true := checkDesubChildren_cons_of d299_ok d298_tl_ok
private def d304 : DesubTree := (DR 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 5) d304 = true := rfl
private def d298_l5 : List DesubTree := d304 :: d298_l6
private theorem d298_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 5 d298_l5 = true := checkDesubChildren_cons_of d304_ok d298_l6_ok
private def d305 : DesubTree := (DR 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 4) d305 = true := rfl
private def d298_l4 : List DesubTree := d305 :: d298_l5
private theorem d298_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 4 d298_l4 = true := checkDesubChildren_cons_of d305_ok d298_l5_ok
private def d306 : DesubTree := (DR 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 3) d306 = true := rfl
private def d298_l3 : List DesubTree := d306 :: d298_l4
private theorem d298_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 3 d298_l3 = true := checkDesubChildren_cons_of d306_ok d298_l4_ok
private def d307 : DesubTree := (DR 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 2) d307 = true := rfl
private def d298_l2 : List DesubTree := d307 :: d298_l3
private theorem d298_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 2 d298_l2 = true := checkDesubChildren_cons_of d307_ok d298_l3_ok
private def d308 : DesubTree := (DR 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 1) d308 = true := rfl
private def d298_l1 : List DesubTree := d308 :: d298_l2
private theorem d298_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 1 d298_l1 = true := checkDesubChildren_cons_of d308_ok d298_l2_ok
private def d309 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d309_ok : checkDesubTree certSigmaS1Tbl lst_1420 (A0.setP 0 0) d309 = true := rfl
private def d298_l0 : List DesubTree := d309 :: d298_l1
private theorem d298_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1420 A0 0 F 0 d298_l0 = true := checkDesubChildren_cons_of d309_ok d298_l1_ok
private def d298 : DesubTree := BP 0 d298_l0
private theorem d298_ok : checkDesubTree certSigmaS1Tbl lst_1420 A0 d298 = true := checkDesubTree_branchP_of rfl d298_l0_ok
private def t310 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 7)) (PR 7 2) (PR 4 0)) PF))) (PR 2 2)) (PR 7 2)))
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1420 1 F [] t310 = true := rfl
private theorem st_1420_ok : ∃ st mv, certSigmaS1Tbl.get 1420 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1420) (mv := MF 1 F (LD d298) t310) rfl (checkSigmaMove_freeze_of rfl d298_ok t310_ok)

private def sl0 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 7 2))) (PR 4 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1421 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 7 2))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1422 sl1 = true := rfl

private def st_1423 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t311 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 2) (PR 2 2)) PF))) PF) (PR 7 2))) (PR 4 0))
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1423 1 F [] t311 = true := rfl
private theorem st_1423_ok : ∃ st mv, certSigmaS1Tbl.get 1423 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1423) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t311) rfl (checkSigmaMove_freeze_of rfl rfl t311_ok)

private def st_1424 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t312 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 2) (PR 4 0)) PF))) (PR 2 2)) (PR 7 2)))
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1424 1 F [] t312 = true := rfl
private theorem st_1424_ok : ∃ st mv, certSigmaS1Tbl.get 1424 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1424) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t312) rfl (checkSigmaMove_freeze_of rfl rfl t312_ok)

private def st_1425 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t313 : ShortTree := (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 1961 0 1 0 0 [0,5,1,3,2,4,6])))) PF) PF))) (PL 5 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0))
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1425 2 T [] t313 = true := rfl
private theorem st_1425_ok : ∃ st mv, certSigmaS1Tbl.get 1425 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1425) (mv := MF 2 T (LS (SW 1960 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t313) rfl (checkSigmaMove_freeze_of rfl rfl t313_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1962 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1426 sl2 = true := rfl

private def st_1427 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def h316 : HereWit := (DF 5)
private theorem h316_ok : checkHereWit certSigmaS1Tbl st_1427 2 [F] h316 = true := rfl
private def h318 : HereWit := (DF 3)
private theorem h318_ok : checkHereWit certSigmaS1Tbl st_1427 2 [F,F] h318 = true := rfl
private def t319 : ShortTree := PF
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,F] t319 = true := rfl
private def h321 : HereWit := (DF 5)
private theorem h321_ok : checkHereWit certSigmaS1Tbl st_1427 2 [F,F,T] h321 = true := rfl
private def h323 : HereWit := (DF 8)
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_1427 2 [F,F,T,F] h323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 1964 0 1 0 0 [0,5,1,3,2,4,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 1965 0 1 0 0 [0,5,1,3,2,4,6])))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,T,F,F] t324 = true := rfl
private def t325 : ShortTree := (PL 5 0)
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,T,F,T] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t326 : ShortTree := (PL 5 0)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,T,T] t326 = true := rfl
private def t320 : ShortTree := SN (some h321) t322 t326
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F,T] t320 = true := checkShortTree_node_of h321_ok t322_ok t326_ok
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t327 : ShortTree := (PL 5 0)
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F,T] t327 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t327
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [F] t315 = true := checkShortTree_node_of h316_ok t317_ok t327_ok
private def t328 : ShortTree := (PL 5 0)
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [T] t328 = true := rfl
private def t314 : ShortTree := SN none t315 t328
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1427 2 T [] t314 = true := checkShortTree_node_of rfl t315_ok t328_ok
private theorem st_1427_ok : ∃ st mv, certSigmaS1Tbl.get 1427 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1427) (mv := MF 2 T (LS (SW 1963 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t314) rfl (checkSigmaMove_freeze_of rfl rfl t314_ok)

private def st_1428 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t329 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 2) (PR 2 2)) PF))) PF) (PR 7 2))) (PR 4 0))
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1428 1 F [] t329 = true := rfl
private theorem st_1428_ok : ∃ st mv, certSigmaS1Tbl.get 1428 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1428) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_1429 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t330 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 2) (PR 4 0)) PF))) (PR 2 2)) (PR 7 2)))
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1429 1 F [] t330 = true := rfl
private theorem st_1429_ok : ∃ st mv, certSigmaS1Tbl.get 1429 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1429) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def sl3 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 7 2))) (PR 4 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1430 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 7 2))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1431 sl4 = true := rfl

private def st_1432 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 3)
private def h333 : HereWit := (DF 8)
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F] h333 = true := rfl
private def t334 : ShortTree := (PR 8 1)
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F] t334 = true := rfl
private def h336 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h336_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,F] h336 = true := rfl
private def h338 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h338_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,T,F] h338 = true := rfl
private def t339 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 8)) (PR 8 1) (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 8 1)) PF)))
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,T,F] t339 = true := rfl
private def t340 : ShortTree := PF
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,T,F] t340 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t340
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,F] t337 = true := checkShortTree_node_of h338_ok t339_ok t340_ok
private def t341 : ShortTree := (PR 1 2)
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,F] t341 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t341
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F] t335 = true := checkShortTree_node_of h336_ok t337_ok t341_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def h343 : HereWit := (HS (SW 2679 3 0 1 0 [8,6,2,1,0,7,5,3,4]))
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T] h343 = true := rfl
private def h345 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,T] h345 = true := rfl
private def h347 : HereWit := (DF 1)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,F,T] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,F,T] t348 = true := rfl
private def h350 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,F,F,T] h350 = true := rfl
private def h352 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,T,F,F,T] h352 = true := rfl
private def h354 : HereWit := (DF 1)
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,F,T,F,F,T] h354 = true := rfl
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,F,T,F,F,T] t355 = true := rfl
private def h357 : HereWit := (DF 1)
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,F,F,T,F,F,T] h357 = true := rfl
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,F,F,T,F,F,T] t358 = true := rfl
private def h360 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,T,F,F,T,F,F,T] h360 = true := rfl
private def t361 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 1967 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF)
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,T,F,F,T,F,F,T] t361 = true := rfl
private def t362 : ShortTree := PF
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,T,F,F,T,F,F,T] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,F,F,T,F,F,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,F,T,F,F,T] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t353 : ShortTree := SN (some h354) t355 t356
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,T,F,F,T] t353 = true := checkShortTree_node_of h354_ok t355_ok t356_ok
private def t363 : ShortTree := PF
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,T,F,F,T] t363 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t363
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,F,F,T] t351 = true := checkShortTree_node_of h352_ok t353_ok t363_ok
private def h365 : HereWit := (HS (SW 1968 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h365_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,T,F,F,T] h365 = true := rfl
private def h367 : HereWit := (DF 1)
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,T,T,F,F,T] h367 = true := rfl
private def t368 : ShortTree := (PR 1 2)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,T,T,F,F,T] t368 = true := rfl
private def h370 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,F,T,T,F,F,T] h370 = true := rfl
private def h372 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,T,F,T,T,F,F,T] h372 = true := rfl
private def h374 : HereWit := (DF 1)
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_1432 2 [F,F,T,F,T,T,F,F,T] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,F,T,F,T,T,F,F,T] t375 = true := rfl
private def h377 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_1432 2 [T,F,F,T,F,T,T,F,F,T] h377 = true := rfl
private def t378 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 1)) PF)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,F,F,T,F,T,T,F,F,T] t378 = true := rfl
private def t379 : ShortTree := (PR 8 1)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,F,F,T,F,T,T,F,F,T] t379 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,F,T,F,T,T,F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,T,F,T,T,F,F,T] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t380 : ShortTree := PF
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,T,F,T,T,F,F,T] t380 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t380
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,F,T,T,F,F,T] t371 = true := checkShortTree_node_of h372_ok t373_ok t380_ok
private def t381 : ShortTree := PF
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,F,T,T,F,F,T] t381 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t381
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,T,T,F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t381_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T,T,F,F,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,T,F,F,T] t382 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t382
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T,F,F,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t382_ok
private def t349 : ShortTree := SN (some h350) t351 t364
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t364_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,F,T] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t383 : ShortTree := (PR 8 1)
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,F,T] t383 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t383
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [F,T] t344 = true := checkShortTree_node_of h345_ok t346_ok t383_ok
private def t384 : ShortTree := (PR 1 2)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T,T] t384 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t384
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [T] t342 = true := checkShortTree_node_of h343_ok t344_ok t384_ok
private def t331 : ShortTree := SN none t332 t342
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_1432 2 F [] t331 = true := checkShortTree_node_of rfl t332_ok t342_ok
private theorem st_1432_ok : ∃ st mv, certSigmaS1Tbl.get 1432 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1432) (mv := MF 2 F (LS (SW 1966 0 2 1 3 [1,0,2,6,7,8,3,4,5])) t331) rfl (checkSigmaMove_freeze_of rfl rfl t331_ok)

private def st_1433 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F])] 1)
private def t386 : ShortTree := (SN (some (DF 4)) (PR 7 1) (PR 4 0))
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [F] t386 = true := rfl
private def h388 : HereWit := (HS (SW 2689 2 0 0 0 [5,6,4,0,3,2,1]))
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1433 1 [T] h388 = true := rfl
private def h390 : HereWit := (DF 4)
private theorem h390_ok : checkHereWit certSigmaS1Tbl st_1433 1 [F,T] h390 = true := rfl
private def h392 : HereWit := (DF 2)
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_1433 1 [F,F,T] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [F,F,F,T] t393 = true := rfl
private def h395 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h395_ok : checkHereWit certSigmaS1Tbl st_1433 1 [T,F,F,T] h395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [F,T,F,F,T] t396 = true := rfl
private def t397 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 7 1))) PF) PF)) PF)
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [T,T,F,F,T] t397 = true := rfl
private def t394 : ShortTree := SN (some h395) t396 t397
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [T,F,F,T] t394 = true := checkShortTree_node_of h395_ok t396_ok t397_ok
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t398 : ShortTree := (PR 7 1)
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [T,F,T] t398 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t398
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t398_ok
private def t399 : ShortTree := (PR 2 2)
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [T,T] t399 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t399
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [T] t387 = true := checkShortTree_node_of h388_ok t389_ok t399_ok
private def t385 : ShortTree := SN none t386 t387
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_1433 1 F [] t385 = true := checkShortTree_node_of rfl t386_ok t387_ok
private theorem st_1433_ok : ∃ st mv, certSigmaS1Tbl.get 1433 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1433) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t385) rfl (checkSigmaMove_freeze_of rfl rfl t385_ok)

private def st_1434 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F])] 1)
private def t401 : ShortTree := (PR 6 1)
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [F] t401 = true := rfl
private def h403 : HereWit := (HS (SW 2787 2 0 0 0 [5,6,4,0,3,2,1]))
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_1434 1 [T] h403 = true := rfl
private def h405 : HereWit := (DF 4)
private theorem h405_ok : checkHereWit certSigmaS1Tbl st_1434 1 [F,T] h405 = true := rfl
private def h407 : HereWit := (DF 2)
private theorem h407_ok : checkHereWit certSigmaS1Tbl st_1434 1 [F,F,T] h407 = true := rfl
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [F,F,F,T] t408 = true := rfl
private def h410 : HereWit := (DF 4)
private theorem h410_ok : checkHereWit certSigmaS1Tbl st_1434 1 [T,F,F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [F,T,F,F,T] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 7 1))) PF) PF)) PF)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [T,T,F,F,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [T,F,F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [F,F,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PR 6 1)
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [T,F,T] t413 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t413
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [F,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t413_ok
private def t414 : ShortTree := (PR 2 2)
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [T,T] t414 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t414
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [T] t402 = true := checkShortTree_node_of h403_ok t404_ok t414_ok
private def t400 : ShortTree := SN none t401 t402
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_1434 1 F [] t400 = true := checkShortTree_node_of rfl t401_ok t402_ok
private theorem st_1434_ok : ∃ st mv, certSigmaS1Tbl.get 1434 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1434) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t400) rfl (checkSigmaMove_freeze_of rfl rfl t400_ok)

private def st_1435 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 1)
private def t415 : ShortTree := (SN none (SN (some (DF 5)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 3 2) (PR 5 0))) PF) (PR 5 0))) (PR 5 0))
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1435 2 F [] t415 = true := rfl
private theorem st_1435_ok : ∃ st mv, certSigmaS1Tbl.get 1435 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1435) (mv := MF 2 F (LD (BS 2 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5)])) t415) rfl (checkSigmaMove_freeze_of rfl rfl t415_ok)

private def st_1436 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 1)
private def lst_1436 : SState := ⟨st_1436.frags, setBit4 st_1436.lmask 1⟩
private def d416_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1436 A0 0 T 2 d416_tl = true := rfl
private def d417 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d417_ok : checkDesubTree certSigmaS1Tbl lst_1436 (A0.setS 0 1) d417 = true := rfl
private def d416_l1 : List DesubTree := d417 :: d416_tl
private theorem d416_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1436 A0 0 T 1 d416_l1 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl lst_1436 (A0.setS 0 0) d418 = true := rfl
private def d416_l0 : List DesubTree := d418 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1436 A0 0 T 0 d416_l0 = true := checkDesubChildren_cons_of d418_ok d416_l1_ok
private def d416 : DesubTree := BS 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS1Tbl lst_1436 A0 d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private def t420 : ShortTree := (SN (some (DF 4)) (PR 7 1) (PR 4 0))
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [F] t420 = true := rfl
private def h422 : HereWit := (HS (SW 2788 2 0 0 0 [5,6,4,0,3,2,1]))
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_1436 1 [T] h422 = true := rfl
private def h424 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_1436 1 [F,T] h424 = true := rfl
private def h426 : HereWit := (DF 2)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_1436 1 [F,F,T] h426 = true := rfl
private def t427 : ShortTree := PF
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [F,F,F,T] t427 = true := rfl
private def h429 : HereWit := (DF 4)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_1436 1 [T,F,F,T] h429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 6)))) PF) PF))) PF)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [F,T,F,F,T] t430 = true := rfl
private def t431 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 7 1))) PF) PF)) PF)
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [T,T,F,F,T] t431 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [T,F,F,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [F,F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t432 : ShortTree := (PR 7 1)
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [T,F,T] t432 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t432
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [F,T] t423 = true := checkShortTree_node_of h424_ok t425_ok t432_ok
private def t433 : ShortTree := (PR 2 2)
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [T,T] t433 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t433
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [T] t421 = true := checkShortTree_node_of h422_ok t423_ok t433_ok
private def t419 : ShortTree := SN none t420 t421
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1436 1 F [] t419 = true := checkShortTree_node_of rfl t420_ok t421_ok
private theorem st_1436_ok : ∃ st mv, certSigmaS1Tbl.get 1436 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1436) (mv := MF 1 F (LD d416) t419) rfl (checkSigmaMove_freeze_of rfl d416_ok t419_ok)

private def st_1437 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T]),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def t434 : ShortTree := (SN none (SN (some (DF 5)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 0) (PR 3 2)) PF))) PF) (PR 5 0))) (PR 5 0))
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1437 2 F [] t434 = true := rfl
private theorem st_1437_ok : ∃ st mv, certSigmaS1Tbl.get 1437 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1437) (mv := MF 2 F (LD (BS 2 [(DL 5),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)])) t434) rfl (checkSigmaMove_freeze_of rfl rfl t434_ok)

private def st_1438 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 1)
private def t436 : ShortTree := (PL 4 0)
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [F] t436 = true := rfl
private def h438 : HereWit := (DF 4)
private theorem h438_ok : checkHereWit certSigmaS1Tbl st_1438 1 [T] h438 = true := rfl
private def t439 : ShortTree := (PL 4 0)
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,F] t439 = true := rfl
private def h441 : HereWit := (DF 2)
private theorem h441_ok : checkHereWit certSigmaS1Tbl st_1438 1 [T,T] h441 = true := rfl
private def h443 : HereWit := (DF 2)
private theorem h443_ok : checkHereWit certSigmaS1Tbl st_1438 1 [T,T,F] h443 = true := rfl
private def h445 : HereWit := (DF 4)
private theorem h445_ok : checkHereWit certSigmaS1Tbl st_1438 1 [T,T,F,F] h445 = true := rfl
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,F,F,F] t446 = true := rfl
private def t447 : ShortTree := (SN (some (HS (SW 1970 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 7)) PF (SL (DF 2)))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,F,F,T] t447 = true := rfl
private def t444 : ShortTree := SN (some h445) t446 t447
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,F,F] t444 = true := checkShortTree_node_of h445_ok t446_ok t447_ok
private def t448 : ShortTree := PF
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,F,T] t448 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t448
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,F] t442 = true := checkShortTree_node_of h443_ok t444_ok t448_ok
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T,T] t449 = true := rfl
private def t440 : ShortTree := SN (some h441) t442 t449
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T,T] t440 = true := checkShortTree_node_of h441_ok t442_ok t449_ok
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [T] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t435 : ShortTree := SN none t436 t437
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1438 1 T [] t435 = true := checkShortTree_node_of rfl t436_ok t437_ok
private theorem st_1438_ok : ∃ st mv, certSigmaS1Tbl.get 1438 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1438) (mv := MF 1 T (LS (SW 1969 1 0 2 0 [4,6,5,7,0,2,1,3,8])) t435) rfl (checkSigmaMove_freeze_of rfl rfl t435_ok)

private def sl5 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1439 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 4)) (PR 7 1) (PR 4 0)) (SN (some (HS (SW 2789 2 0 0 0 [5,6,4,0,3,2,1]))) (SN (some (DF 4)) (PR 4 0) (PR 7 1)) (PR 2 2))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1440 sl6 = true := rfl

private def st_1441 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t450 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 7 1)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1441 1 F [] t450 = true := rfl
private theorem st_1441_ok : ∃ st mv, certSigmaS1Tbl.get 1441 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1441) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t450) rfl (checkSigmaMove_freeze_of rfl rfl t450_ok)

private def sl7 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1442 sl7 = true := rfl

private def st_1443 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t451 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (PR 4 0)) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (PR 2 2)) (PR 4 0)))
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1443 1 F [] t451 = true := rfl
private theorem st_1443_ok : ∃ st mv, certSigmaS1Tbl.get 1443 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1443) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DL 0)])) t451) rfl (checkSigmaMove_freeze_of rfl rfl t451_ok)

private def st_1444 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t452 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1972 0 2 0 0 [4,0,2,1,3,5,6]))) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1973 0 2 0 0 [4,0,2,1,3,5,6])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1444 1 T [] t452 = true := rfl
private theorem st_1444_ok : ∃ st mv, certSigmaS1Tbl.get 1444 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1444) (mv := MF 1 T (LS (SW 1971 1 0 2 0 [4,6,5,7,0,2,1,3,8])) t452) rfl (checkSigmaMove_freeze_of rfl rfl t452_ok)

private def st_1445 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 3)
private def t454 : ShortTree := (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 794 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 795 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 796 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 8)) (PR 8 1) (PR 1 2)) PF))) PF) (PR 8 1)))
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [F] t454 = true := rfl
private def h456 : HereWit := (HS (SW 797 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h456_ok : checkHereWit certSigmaS1Tbl st_1445 2 [T] h456 = true := rfl
private def h458 : HereWit := (HS (SW 798 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_1445 2 [F,T] h458 = true := rfl
private def h460 : HereWit := (DF 1)
private theorem h460_ok : checkHereWit certSigmaS1Tbl st_1445 2 [F,F,T] h460 = true := rfl
private def t461 : ShortTree := PF
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [F,F,F,T] t461 = true := rfl
private def h463 : HereWit := (HS (SW 799 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h463_ok : checkHereWit certSigmaS1Tbl st_1445 2 [T,F,F,T] h463 = true := rfl
private def t464 : ShortTree := (SN (some (HS (SW 800 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 801 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 802 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 8)) (PR 8 1) (SL (HS (SW 803 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF))) PF)
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [F,T,F,F,T] t464 = true := rfl
private def t465 : ShortTree := (SN (some (HS (SW 804 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 8)) (PR 8 1) (SN (some (HS (SW 805 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 806 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 807 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 808 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [T,T,F,F,T] t465 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [T,F,F,T] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [F,F,T] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t466 : ShortTree := (PR 1 2)
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [T,F,T] t466 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t466
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [F,T] t457 = true := checkShortTree_node_of h458_ok t459_ok t466_ok
private def t467 : ShortTree := (PR 8 1)
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [T,T] t467 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t467
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [T] t455 = true := checkShortTree_node_of h456_ok t457_ok t467_ok
private def t453 : ShortTree := SN none t454 t455
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1445 2 F [] t453 = true := checkShortTree_node_of rfl t454_ok t455_ok
private theorem st_1445_ok : ∃ st mv, certSigmaS1Tbl.get 1445 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1445) (mv := MF 2 F (LS (SW 1974 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t453) rfl (checkSigmaMove_freeze_of rfl rfl t453_ok)

private def st_1446 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T] [F,T,F])] 1)
private def lst_1446 : SState := ⟨st_1446.frags, setBit4 st_1446.lmask 1⟩
private def d468_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 6 d468_tl = true := rfl
private def d469 : DesubTree := (DL 0)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 5) d469 = true := rfl
private def d468_l5 : List DesubTree := d469 :: d468_tl
private theorem d468_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 5 d468_l5 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (DL 0)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 4) d470 = true := rfl
private def d468_l4 : List DesubTree := d470 :: d468_l5
private theorem d468_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 4 d468_l4 = true := checkDesubChildren_cons_of d470_ok d468_l5_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 3) d471 = true := rfl
private def d468_l3 : List DesubTree := d471 :: d468_l4
private theorem d468_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 3 d468_l3 = true := checkDesubChildren_cons_of d471_ok d468_l4_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 2) d472 = true := rfl
private def d468_l2 : List DesubTree := d472 :: d468_l3
private theorem d468_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 2 d468_l2 = true := checkDesubChildren_cons_of d472_ok d468_l3_ok
private def d473 : DesubTree := (DL 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 1) d473 = true := rfl
private def d468_l1 : List DesubTree := d473 :: d468_l2
private theorem d468_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 1 d468_l1 = true := checkDesubChildren_cons_of d473_ok d468_l2_ok
private def d474 : DesubTree := (DL 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl lst_1446 (A0.setS 0 0) d474 = true := rfl
private def d468_l0 : List DesubTree := d474 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1446 A0 0 T 0 d468_l0 = true := checkDesubChildren_cons_of d474_ok d468_l1_ok
private def d468 : DesubTree := BS 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl lst_1446 A0 d468 = true := checkDesubTree_branchS_of rfl d468_l0_ok
private def t475 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 6 1) (PR 7 1))) (PR 4 0))
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1446 1 F [] t475 = true := rfl
private theorem st_1446_ok : ∃ st mv, certSigmaS1Tbl.get 1446 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1446) (mv := MF 1 F (LD d468) t475) rfl (checkSigmaMove_freeze_of rfl d468_ok t475_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 6 1) (PR 7 1))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1447 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 1 F (LS (SW 1975 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1))) (PR 6 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1448 sl9 = true := rfl

private def st_1449 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T])] 1)
private def lst_1449 : SState := ⟨st_1449.frags, setBit4 st_1449.lmask 1⟩
private def d476_tl : List DesubTree := [(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d476_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1449 A0 0 T 4 d476_tl = true := rfl
private def d477 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d477_ok : checkDesubTree certSigmaS1Tbl lst_1449 (A0.setS 0 3) d477 = true := rfl
private def d476_l3 : List DesubTree := d477 :: d476_tl
private theorem d476_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1449 A0 0 T 3 d476_l3 = true := checkDesubChildren_cons_of d477_ok d476_tl_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl lst_1449 (A0.setS 0 2) d478 = true := rfl
private def d476_l2 : List DesubTree := d478 :: d476_l3
private theorem d476_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1449 A0 0 T 2 d476_l2 = true := checkDesubChildren_cons_of d478_ok d476_l3_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl lst_1449 (A0.setS 0 1) d479 = true := rfl
private def d476_l1 : List DesubTree := d479 :: d476_l2
private theorem d476_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1449 A0 0 T 1 d476_l1 = true := checkDesubChildren_cons_of d479_ok d476_l2_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl lst_1449 (A0.setS 0 0) d480 = true := rfl
private def d476_l0 : List DesubTree := d480 :: d476_l1
private theorem d476_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1449 A0 0 T 0 d476_l0 = true := checkDesubChildren_cons_of d480_ok d476_l1_ok
private def d476 : DesubTree := BS 0 d476_l0
private theorem d476_ok : checkDesubTree certSigmaS1Tbl lst_1449 A0 d476 = true := checkDesubTree_branchS_of rfl d476_l0_ok
private def t481 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 6)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1))) (PR 6 1))
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_1449 1 F [] t481 = true := rfl
private theorem st_1449_ok : ∃ st mv, certSigmaS1Tbl.get 1449 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1449) (mv := MF 1 F (LD d476) t481) rfl (checkSigmaMove_freeze_of rfl d476_ok t481_ok)

private def st_1450 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T] [F,F,T])] 1)
private def lst_1450 : SState := ⟨st_1450.frags, setBit4 st_1450.lmask 1⟩
private def d482_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1450 A0 0 F 1 d482_tl = true := rfl
private def d483_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1450 (A0.setP 0 0) 1 T 4 d483_tl = true := rfl
private def d484 : DesubTree := (BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)])
private theorem d484_ok : checkDesubTree certSigmaS1Tbl lst_1450 ((A0.setP 0 0).setS 1 3) d484 = true := rfl
private def d483_l3 : List DesubTree := d484 :: d483_tl
private theorem d483_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1450 (A0.setP 0 0) 1 T 3 d483_l3 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d485 : DesubTree := (DG 2 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl lst_1450 ((A0.setP 0 0).setS 1 2) d485 = true := rfl
private def d483_l2 : List DesubTree := d485 :: d483_l3
private theorem d483_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1450 (A0.setP 0 0) 1 T 2 d483_l2 = true := checkDesubChildren_cons_of d485_ok d483_l3_ok
private def d486 : DesubTree := (DG 2 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl lst_1450 ((A0.setP 0 0).setS 1 1) d486 = true := rfl
private def d483_l1 : List DesubTree := d486 :: d483_l2
private theorem d483_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1450 (A0.setP 0 0) 1 T 1 d483_l1 = true := checkDesubChildren_cons_of d486_ok d483_l2_ok
private def d487 : DesubTree := (DG 2 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl lst_1450 ((A0.setP 0 0).setS 1 0) d487 = true := rfl
private def d483_l0 : List DesubTree := d487 :: d483_l1
private theorem d483_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1450 (A0.setP 0 0) 1 T 0 d483_l0 = true := checkDesubChildren_cons_of d487_ok d483_l1_ok
private def d483 : DesubTree := BS 1 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS1Tbl lst_1450 (A0.setP 0 0) d483 = true := checkDesubTree_branchS_of rfl d483_l0_ok
private def d482_l0 : List DesubTree := d483 :: d482_tl
private theorem d482_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1450 A0 0 F 0 d482_l0 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d482 : DesubTree := BP 0 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS1Tbl lst_1450 A0 d482 = true := checkDesubTree_branchP_of rfl d482_l0_ok
private def t488 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (PR 7 1) (PR 4 0)) PF))) (PR 2 2)) (PR 7 1)))
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1450 1 F [] t488 = true := rfl
private theorem st_1450_ok : ∃ st mv, certSigmaS1Tbl.get 1450 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1450) (mv := MF 1 F (LD d482) t488) rfl (checkSigmaMove_freeze_of rfl d482_ok t488_ok)

private def sl10 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 7 1))) (PR 4 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 7 1))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1451 sl10 = true := rfl

private def st_1453 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T])] 1)
private def t489 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1))) (PR 4 0))
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1453 1 F [] t489 = true := rfl
private theorem st_1453_ok : ∃ st mv, certSigmaS1Tbl.get 1453 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1453) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def sl11 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 4 0)) PF))) (PR 2 2)) (PR 7 1))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1454 sl11 = true := rfl

private def st_1455 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t490 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HS (SW 1456 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_1455 1 F [] t490 = true := rfl
private theorem st_1455_ok : ∃ st mv, certSigmaS1Tbl.get 1455 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1455) (mv := MF 1 F (LS (SW 1976 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t490) rfl (checkSigmaMove_freeze_of rfl rfl t490_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LS (SW 1977 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PR 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 3 1) (PR 2 1))) (PR 0 0)) (PR 0 0))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1456 sl12 = true := rfl

private def st_1457 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 1)
private def t492 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1)))
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_1457 1 F [F] t492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 7 1) (SL (HS (SW 1456 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) PF) (PR 6 1))) (PR 2 2)) (PR 4 0))
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_1457 1 F [T] t493 = true := rfl
private def t491 : ShortTree := SN none t492 t493
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_1457 1 F [] t491 = true := checkShortTree_node_of rfl t492_ok t493_ok
private theorem st_1457_ok : ∃ st mv, certSigmaS1Tbl.get 1457 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1457) (mv := MF 1 F (LS (SW 1978 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def st_1458 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T])] 1)
private def t494 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 4 0))
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1458 1 F [] t494 = true := rfl
private theorem st_1458_ok : ∃ st mv, certSigmaS1Tbl.get 1458 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1458) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t494) rfl (checkSigmaMove_freeze_of rfl rfl t494_ok)

private def sl13 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 7 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1459 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 7 1))) (PR 4 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 7 1))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1460 sl14 = true := rfl

private def st_1462 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 3)
private def h497 : HereWit := (DF 5)
private theorem h497_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F] h497 = true := rfl
private def t498 : ShortTree := (PR 5 1)
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F] t498 = true := rfl
private def h500 : HereWit := (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,F] h500 = true := rfl
private def h502 : HereWit := (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h502_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T,F] h502 = true := rfl
private def h504 : HereWit := (DF 1)
private theorem h504_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,F,T,F] h504 = true := rfl
private def t505 : ShortTree := PF
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,F,T,F] t505 = true := rfl
private def t506 : ShortTree := (SN (some (DF 5)) (PR 5 1) (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 5 1)) PF))
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,F,T,F] t506 = true := rfl
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T,F] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t507 : ShortTree := PF
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T,F] t507 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t507
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,F] t501 = true := checkShortTree_node_of h502_ok t503_ok t507_ok
private def t508 : ShortTree := (PR 1 2)
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,F] t508 = true := rfl
private def t499 : ShortTree := SN (some h500) t501 t508
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t508_ok
private def t496 : ShortTree := SN (some h497) t498 t499
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F] t496 = true := checkShortTree_node_of h497_ok t498_ok t499_ok
private def h510 : HereWit := (HS (SW 2678 3 0 1 0 [5,8,6,7,3,2,1,0,4]))
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T] h510 = true := rfl
private def h512 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h512_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T] h512 = true := rfl
private def h514 : HereWit := (DF 1)
private theorem h514_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,F,T] h514 = true := rfl
private def t515 : ShortTree := PF
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,F,T] t515 = true := rfl
private def h517 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h517_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,F,F,T] h517 = true := rfl
private def h519 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h519_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T,F,F,T] h519 = true := rfl
private def h521 : HereWit := (DF 1)
private theorem h521_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,F,T,F,F,T] h521 = true := rfl
private def t522 : ShortTree := PF
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,F,T,F,F,T] t522 = true := rfl
private def h524 : HereWit := (DF 1)
private theorem h524_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,F,F,T,F,F,T] h524 = true := rfl
private def t525 : ShortTree := PF
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,F,F,T,F,F,T] t525 = true := rfl
private def h527 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,T,F,F,T,F,F,T] h527 = true := rfl
private def h529 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h529_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T,T,F,F,T,F,F,T] h529 = true := rfl
private def t530 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (HS (SW 1980 0 1 3 0 [3,1,0,2,4,5,6,7,8])))))
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T,T,F,F,T,F,F,T] t530 = true := rfl
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T,T,F,F,T,F,F,T] t531 = true := rfl
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,T,F,F,T,F,F,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t532 : ShortTree := PF
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,T,F,F,T,F,F,T] t532 = true := rfl
private def t526 : ShortTree := SN (some h527) t528 t532
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,F,F,T,F,F,T] t526 = true := checkShortTree_node_of h527_ok t528_ok t532_ok
private def t523 : ShortTree := SN (some h524) t525 t526
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,F,T,F,F,T] t523 = true := checkShortTree_node_of h524_ok t525_ok t526_ok
private def t520 : ShortTree := SN (some h521) t522 t523
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T,F,F,T] t520 = true := checkShortTree_node_of h521_ok t522_ok t523_ok
private def t533 : ShortTree := PF
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T,F,F,T] t533 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t533
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,F,F,T] t518 = true := checkShortTree_node_of h519_ok t520_ok t533_ok
private def h535 : HereWit := (HS (SW 1981 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,T,F,F,T] h535 = true := rfl
private def h537 : HereWit := (DF 1)
private theorem h537_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T,T,F,F,T] h537 = true := rfl
private def t538 : ShortTree := (PR 1 2)
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T,T,F,F,T] t538 = true := rfl
private def h540 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h540_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,F,T,T,F,F,T] h540 = true := rfl
private def h542 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h542_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,T,F,T,T,F,F,T] h542 = true := rfl
private def h544 : HereWit := (DF 1)
private theorem h544_ok : checkHereWit certSigmaS1Tbl st_1462 2 [F,F,T,F,T,T,F,F,T] h544 = true := rfl
private def t545 : ShortTree := PF
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,F,T,F,T,T,F,F,T] t545 = true := rfl
private def h547 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_1462 2 [T,F,F,T,F,T,T,F,F,T] h547 = true := rfl
private def t548 : ShortTree := (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SL (DF 1)) PF)
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,F,F,T,F,T,T,F,F,T] t548 = true := rfl
private def t549 : ShortTree := (PR 5 1)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,F,F,T,F,T,T,F,F,T] t549 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,F,T,F,T,T,F,F,T] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T,F,T,T,F,F,T] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T,F,T,T,F,F,T] t550 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t550
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,F,T,T,F,F,T] t541 = true := checkShortTree_node_of h542_ok t543_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,F,T,T,F,F,T] t551 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t551
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T,T,F,F,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t551_ok
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T,T,F,F,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t552 : ShortTree := PF
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,T,F,F,T] t552 = true := rfl
private def t534 : ShortTree := SN (some h535) t536 t552
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T,F,F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t552_ok
private def t516 : ShortTree := SN (some h517) t518 t534
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,F,T] t516 = true := checkShortTree_node_of h517_ok t518_ok t534_ok
private def t513 : ShortTree := SN (some h514) t515 t516
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,F,T] t513 = true := checkShortTree_node_of h514_ok t515_ok t516_ok
private def t553 : ShortTree := (PR 5 1)
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,F,T] t553 = true := rfl
private def t511 : ShortTree := SN (some h512) t513 t553
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [F,T] t511 = true := checkShortTree_node_of h512_ok t513_ok t553_ok
private def t554 : ShortTree := (PR 1 2)
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T,T] t554 = true := rfl
private def t509 : ShortTree := SN (some h510) t511 t554
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [T] t509 = true := checkShortTree_node_of h510_ok t511_ok t554_ok
private def t495 : ShortTree := SN none t496 t509
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_1462 2 F [] t495 = true := checkShortTree_node_of rfl t496_ok t509_ok
private theorem st_1462_ok : ∃ st mv, certSigmaS1Tbl.get 1462 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1462) (mv := MF 2 F (LS (SW 1979 0 2 1 3 [1,0,2,3,4,5,6,8,7])) t495) rfl (checkSigmaMove_freeze_of rfl rfl t495_ok)

private def st_1463 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def lst_1463 : SState := ⟨st_1463.frags, setBit4 st_1463.lmask 1⟩
private def d555_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d555_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 6 d555_tl = true := rfl
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 5) d556 = true := rfl
private def d555_l5 : List DesubTree := d556 :: d555_tl
private theorem d555_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 5 d555_l5 = true := checkDesubChildren_cons_of d556_ok d555_tl_ok
private def d557 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d557_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 4) d557 = true := rfl
private def d555_l4 : List DesubTree := d557 :: d555_l5
private theorem d555_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 4 d555_l4 = true := checkDesubChildren_cons_of d557_ok d555_l5_ok
private def d558 : DesubTree := (DL 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 3) d558 = true := rfl
private def d555_l3 : List DesubTree := d558 :: d555_l4
private theorem d555_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 3 d555_l3 = true := checkDesubChildren_cons_of d558_ok d555_l4_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 2) d559 = true := rfl
private def d555_l2 : List DesubTree := d559 :: d555_l3
private theorem d555_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 2 d555_l2 = true := checkDesubChildren_cons_of d559_ok d555_l3_ok
private def d560 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 1) d560 = true := rfl
private def d555_l1 : List DesubTree := d560 :: d555_l2
private theorem d555_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 1 d555_l1 = true := checkDesubChildren_cons_of d560_ok d555_l2_ok
private def d561_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])]
private theorem d561_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 6 d561_tl = true := rfl
private def d562 : DesubTree := (BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d562_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 5) d562 = true := rfl
private def d561_l5 : List DesubTree := d562 :: d561_tl
private theorem d561_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 5 d561_l5 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (DG 1 1)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 4) d563 = true := rfl
private def d561_l4 : List DesubTree := d563 :: d561_l5
private theorem d561_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 4 d561_l4 = true := checkDesubChildren_cons_of d563_ok d561_l5_ok
private def d564 : DesubTree := (DG 1 1)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 3) d564 = true := rfl
private def d561_l3 : List DesubTree := d564 :: d561_l4
private theorem d561_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 3 d561_l3 = true := checkDesubChildren_cons_of d564_ok d561_l4_ok
private def d565 : DesubTree := (DG 1 1)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 2) d565 = true := rfl
private def d561_l2 : List DesubTree := d565 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 2 d561_l2 = true := checkDesubChildren_cons_of d565_ok d561_l3_ok
private def d566 : DesubTree := (DG 1 1)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 1) d566 = true := rfl
private def d561_l1 : List DesubTree := d566 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 1 d561_l1 = true := checkDesubChildren_cons_of d566_ok d561_l2_ok
private def d567 : DesubTree := (DG 1 1)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl lst_1463 ((A0.setS 0 0).setP 1 0) d567 = true := rfl
private def d561_l0 : List DesubTree := d567 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1463 (A0.setS 0 0) 1 F 0 d561_l0 = true := checkDesubChildren_cons_of d567_ok d561_l1_ok
private def d561 : DesubTree := BP 1 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS1Tbl lst_1463 (A0.setS 0 0) d561 = true := checkDesubTree_branchP_of rfl d561_l0_ok
private def d555_l0 : List DesubTree := d561 :: d555_l1
private theorem d555_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1463 A0 0 T 0 d555_l0 = true := checkDesubChildren_cons_of d561_ok d555_l1_ok
private def d555 : DesubTree := BS 0 d555_l0
private theorem d555_ok : checkDesubTree certSigmaS1Tbl lst_1463 A0 d555 = true := checkDesubTree_branchS_of rfl d555_l0_ok
private def t569 : ShortTree := (SN (some (DF 4)) (PR 5 1) (PR 4 1))
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [F] t569 = true := rfl
private def h571 : HereWit := (HS (SW 2682 2 0 0 0 [4,6,7,5,3,2,1,0]))
private theorem h571_ok : checkHereWit certSigmaS1Tbl st_1463 1 [T] h571 = true := rfl
private def h573 : HereWit := (DF 4)
private theorem h573_ok : checkHereWit certSigmaS1Tbl st_1463 1 [F,T] h573 = true := rfl
private def h575 : HereWit := (DF 1)
private theorem h575_ok : checkHereWit certSigmaS1Tbl st_1463 1 [F,F,T] h575 = true := rfl
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [F,F,F,T] t576 = true := rfl
private def h578 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_1463 1 [T,F,F,T] h578 = true := rfl
private def t579 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [F,T,F,F,T] t579 = true := rfl
private def t580 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 5 1))) PF) PF)) PF)
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [T,T,F,F,T] t580 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [T,F,F,T] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t574 : ShortTree := SN (some h575) t576 t577
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [F,F,T] t574 = true := checkShortTree_node_of h575_ok t576_ok t577_ok
private def t581 : ShortTree := (PR 5 1)
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [T,F,T] t581 = true := rfl
private def t572 : ShortTree := SN (some h573) t574 t581
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [F,T] t572 = true := checkShortTree_node_of h573_ok t574_ok t581_ok
private def t582 : ShortTree := (PR 1 2)
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [T,T] t582 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t582
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [T] t570 = true := checkShortTree_node_of h571_ok t572_ok t582_ok
private def t568 : ShortTree := SN none t569 t570
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1463 1 F [] t568 = true := checkShortTree_node_of rfl t569_ok t570_ok
private theorem st_1463_ok : ∃ st mv, certSigmaS1Tbl.get 1463 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1463) (mv := MF 1 F (LD d555) t568) rfl (checkSigmaMove_freeze_of rfl d555_ok t568_ok)

private def st_1464 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 1)
private def lst_1464 : SState := ⟨st_1464.frags, setBit4 st_1464.lmask 1⟩
private def d583_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 6 d583_tl = true := rfl
private def d584 : DesubTree := (DL 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 5) d584 = true := rfl
private def d583_l5 : List DesubTree := d584 :: d583_tl
private theorem d583_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 5 d583_l5 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d585 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d585_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 4) d585 = true := rfl
private def d583_l4 : List DesubTree := d585 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 4 d583_l4 = true := checkDesubChildren_cons_of d585_ok d583_l5_ok
private def d586 : DesubTree := (DL 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 3) d586 = true := rfl
private def d583_l3 : List DesubTree := d586 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 3 d583_l3 = true := checkDesubChildren_cons_of d586_ok d583_l4_ok
private def d587 : DesubTree := (DL 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 2) d587 = true := rfl
private def d583_l2 : List DesubTree := d587 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 2 d583_l2 = true := checkDesubChildren_cons_of d587_ok d583_l3_ok
private def d588 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d588_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 1) d588 = true := rfl
private def d583_l1 : List DesubTree := d588 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 1 d583_l1 = true := checkDesubChildren_cons_of d588_ok d583_l2_ok
private def d589 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d589_ok : checkDesubTree certSigmaS1Tbl lst_1464 (A0.setS 0 0) d589 = true := rfl
private def d583_l0 : List DesubTree := d589 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1464 A0 0 T 0 d583_l0 = true := checkDesubChildren_cons_of d589_ok d583_l1_ok
private def d583 : DesubTree := BS 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS1Tbl lst_1464 A0 d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private def t591 : ShortTree := (PR 4 1)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F] t591 = true := rfl
private def h593 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h593_ok : checkHereWit certSigmaS1Tbl st_1464 1 [T] h593 = true := rfl
private def h595 : HereWit := (DF 4)
private theorem h595_ok : checkHereWit certSigmaS1Tbl st_1464 1 [F,T] h595 = true := rfl
private def h597 : HereWit := (DF 1)
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_1464 1 [F,F,T] h597 = true := rfl
private def t598 : ShortTree := PF
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F,F,F,T] t598 = true := rfl
private def h600 : HereWit := (DF 4)
private theorem h600_ok : checkHereWit certSigmaS1Tbl st_1464 1 [T,F,F,T] h600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F,T,F,F,T] t601 = true := rfl
private def h603 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h603_ok : checkHereWit certSigmaS1Tbl st_1464 1 [T,T,F,F,T] h603 = true := rfl
private def t604 : ShortTree := (SN (some (DF 1)) (PR 1 2) (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 5 1))) PF) PF))
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F,T,T,F,F,T] t604 = true := rfl
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T,T,T,F,F,T] t605 = true := rfl
private def t602 : ShortTree := SN (some h603) t604 t605
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T,T,F,F,T] t602 = true := checkShortTree_node_of h603_ok t604_ok t605_ok
private def t599 : ShortTree := SN (some h600) t601 t602
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T,F,F,T] t599 = true := checkShortTree_node_of h600_ok t601_ok t602_ok
private def t596 : ShortTree := SN (some h597) t598 t599
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F,F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t599_ok
private def t606 : ShortTree := (PR 4 1)
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T,F,T] t606 = true := rfl
private def t594 : ShortTree := SN (some h595) t596 t606
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [F,T] t594 = true := checkShortTree_node_of h595_ok t596_ok t606_ok
private def t607 : ShortTree := (PR 1 2)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T,T] t607 = true := rfl
private def t592 : ShortTree := SN (some h593) t594 t607
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [T] t592 = true := checkShortTree_node_of h593_ok t594_ok t607_ok
private def t590 : ShortTree := SN none t591 t592
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1464 1 F [] t590 = true := checkShortTree_node_of rfl t591_ok t592_ok
private theorem st_1464_ok : ∃ st mv, certSigmaS1Tbl.get 1464 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1464) (mv := MF 1 F (LD d583) t590) rfl (checkSigmaMove_freeze_of rfl d583_ok t590_ok)

private def st_1465 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 1)
private def lst_1465 : SState := ⟨st_1465.frags, setBit4 st_1465.lmask 1⟩
private def d608_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 7 d608_tl = true := rfl
private def d609 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d609_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 6) d609 = true := rfl
private def d608_l6 : List DesubTree := d609 :: d608_tl
private theorem d608_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 6 d608_l6 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 5) d610 = true := rfl
private def d608_l5 : List DesubTree := d610 :: d608_l6
private theorem d608_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 5 d608_l5 = true := checkDesubChildren_cons_of d610_ok d608_l6_ok
private def d611 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 4) d611 = true := rfl
private def d608_l4 : List DesubTree := d611 :: d608_l5
private theorem d608_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d611_ok d608_l5_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 3) d612 = true := rfl
private def d608_l3 : List DesubTree := d612 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d612_ok d608_l4_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 2) d613 = true := rfl
private def d608_l2 : List DesubTree := d613 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d613_ok d608_l3_ok
private def d614 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d614_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 1) d614 = true := rfl
private def d608_l1 : List DesubTree := d614 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d614_ok d608_l2_ok
private def d615 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d615_ok : checkDesubTree certSigmaS1Tbl lst_1465 (A0.setS 0 0) d615 = true := rfl
private def d608_l0 : List DesubTree := d615 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1465 A0 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d615_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS1Tbl lst_1465 A0 d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def t616 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (PR 4 1))
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_1465 1 F [] t616 = true := rfl
private theorem st_1465_ok : ∃ st mv, certSigmaS1Tbl.get 1465 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1465) (mv := MF 1 F (LD d608) t616) rfl (checkSigmaMove_freeze_of rfl d608_ok t616_ok)

private def st_1466 : SState := (SS [(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1466 : SState := ⟨st_1466.frags, setBit4 st_1466.lmask 1⟩
private def d617_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 6 d617_tl = true := rfl
private def d618 : DesubTree := (DL 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 5) d618 = true := rfl
private def d617_l5 : List DesubTree := d618 :: d617_tl
private theorem d617_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 5 d617_l5 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d619_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 4) d619 = true := rfl
private def d617_l4 : List DesubTree := d619 :: d617_l5
private theorem d617_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 4 d617_l4 = true := checkDesubChildren_cons_of d619_ok d617_l5_ok
private def d620 : DesubTree := (DL 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 3) d620 = true := rfl
private def d617_l3 : List DesubTree := d620 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 3 d617_l3 = true := checkDesubChildren_cons_of d620_ok d617_l4_ok
private def d621 : DesubTree := (DL 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 2) d621 = true := rfl
private def d617_l2 : List DesubTree := d621 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 2 d617_l2 = true := checkDesubChildren_cons_of d621_ok d617_l3_ok
private def d622 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d622_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 1) d622 = true := rfl
private def d617_l1 : List DesubTree := d622 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 1 d617_l1 = true := checkDesubChildren_cons_of d622_ok d617_l2_ok
private def d623_tl : List DesubTree := [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)])]
private theorem d623_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1466 (A0.setS 0 0) 1 F 4 d623_tl = true := rfl
private def d624 : DesubTree := (DG 1 1)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl lst_1466 ((A0.setS 0 0).setP 1 3) d624 = true := rfl
private def d623_l3 : List DesubTree := d624 :: d623_tl
private theorem d623_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1466 (A0.setS 0 0) 1 F 3 d623_l3 = true := checkDesubChildren_cons_of d624_ok d623_tl_ok
private def d625 : DesubTree := (DG 1 1)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl lst_1466 ((A0.setS 0 0).setP 1 2) d625 = true := rfl
private def d623_l2 : List DesubTree := d625 :: d623_l3
private theorem d623_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1466 (A0.setS 0 0) 1 F 2 d623_l2 = true := checkDesubChildren_cons_of d625_ok d623_l3_ok
private def d626 : DesubTree := (DG 1 1)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl lst_1466 ((A0.setS 0 0).setP 1 1) d626 = true := rfl
private def d623_l1 : List DesubTree := d626 :: d623_l2
private theorem d623_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1466 (A0.setS 0 0) 1 F 1 d623_l1 = true := checkDesubChildren_cons_of d626_ok d623_l2_ok
private def d627 : DesubTree := (DG 1 1)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl lst_1466 ((A0.setS 0 0).setP 1 0) d627 = true := rfl
private def d623_l0 : List DesubTree := d627 :: d623_l1
private theorem d623_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1466 (A0.setS 0 0) 1 F 0 d623_l0 = true := checkDesubChildren_cons_of d627_ok d623_l1_ok
private def d623 : DesubTree := BP 1 d623_l0
private theorem d623_ok : checkDesubTree certSigmaS1Tbl lst_1466 (A0.setS 0 0) d623 = true := checkDesubTree_branchP_of rfl d623_l0_ok
private def d617_l0 : List DesubTree := d623 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1466 A0 0 T 0 d617_l0 = true := checkDesubChildren_cons_of d623_ok d617_l1_ok
private def d617 : DesubTree := BS 0 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl lst_1466 A0 d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private def t629 : ShortTree := (SN (some (DF 4)) (PR 5 1) (PR 4 1))
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F] t629 = true := rfl
private def h631 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h631_ok : checkHereWit certSigmaS1Tbl st_1466 1 [T] h631 = true := rfl
private def h633 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h633_ok : checkHereWit certSigmaS1Tbl st_1466 1 [F,T] h633 = true := rfl
private def h635 : HereWit := (DF 1)
private theorem h635_ok : checkHereWit certSigmaS1Tbl st_1466 1 [F,F,T] h635 = true := rfl
private def t636 : ShortTree := PF
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F,F,F,T] t636 = true := rfl
private def h638 : HereWit := (DF 4)
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_1466 1 [T,F,F,T] h638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 4)))) PF) PF))) PF)
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F,T,F,F,T] t639 = true := rfl
private def h641 : HereWit := (DF 4)
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_1466 1 [T,T,F,F,T] h641 = true := rfl
private def t642 : ShortTree := (SN (some (DF 1)) (PR 1 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 5 1))) PF) PF))
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F,T,T,F,F,T] t642 = true := rfl
private def t643 : ShortTree := PF
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T,T,T,F,F,T] t643 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T,T,F,F,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T,F,F,T] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t634 : ShortTree := SN (some h635) t636 t637
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F,F,T] t634 = true := checkShortTree_node_of h635_ok t636_ok t637_ok
private def t644 : ShortTree := (PR 5 1)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T,F,T] t644 = true := rfl
private def t632 : ShortTree := SN (some h633) t634 t644
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [F,T] t632 = true := checkShortTree_node_of h633_ok t634_ok t644_ok
private def t645 : ShortTree := (PR 1 2)
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T,T] t645 = true := rfl
private def t630 : ShortTree := SN (some h631) t632 t645
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [T] t630 = true := checkShortTree_node_of h631_ok t632_ok t645_ok
private def t628 : ShortTree := SN none t629 t630
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1466 1 F [] t628 = true := checkShortTree_node_of rfl t629_ok t630_ok
private theorem st_1466_ok : ∃ st mv, certSigmaS1Tbl.get 1466 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1466) (mv := MF 1 F (LD d617) t628) rfl (checkSigmaMove_freeze_of rfl d617_ok t628_ok)

private def st_1467 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F]] [F] [])] 1)
private def lst_1467 : SState := ⟨st_1467.frags, setBit4 st_1467.lmask 1⟩
private def d646_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d646_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 7 d646_tl = true := rfl
private def d647 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d647_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 6) d647 = true := rfl
private def d646_l6 : List DesubTree := d647 :: d646_tl
private theorem d646_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 6 d646_l6 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 5) d648 = true := rfl
private def d646_l5 : List DesubTree := d648 :: d646_l6
private theorem d646_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 5 d646_l5 = true := checkDesubChildren_cons_of d648_ok d646_l6_ok
private def d649 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d649_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 4) d649 = true := rfl
private def d646_l4 : List DesubTree := d649 :: d646_l5
private theorem d646_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 4 d646_l4 = true := checkDesubChildren_cons_of d649_ok d646_l5_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 3) d650 = true := rfl
private def d646_l3 : List DesubTree := d650 :: d646_l4
private theorem d646_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 3 d646_l3 = true := checkDesubChildren_cons_of d650_ok d646_l4_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 2) d651 = true := rfl
private def d646_l2 : List DesubTree := d651 :: d646_l3
private theorem d646_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 2 d646_l2 = true := checkDesubChildren_cons_of d651_ok d646_l3_ok
private def d652 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d652_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 1) d652 = true := rfl
private def d646_l1 : List DesubTree := d652 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 1 d646_l1 = true := checkDesubChildren_cons_of d652_ok d646_l2_ok
private def d653 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d653_ok : checkDesubTree certSigmaS1Tbl lst_1467 (A0.setS 0 0) d653 = true := rfl
private def d646_l0 : List DesubTree := d653 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1467 A0 0 T 0 d646_l0 = true := checkDesubChildren_cons_of d653_ok d646_l1_ok
private def d646 : DesubTree := BS 0 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS1Tbl lst_1467 A0 d646 = true := checkDesubTree_branchS_of rfl d646_l0_ok
private def t654 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 5 1) (PR 4 1))) PF) (PR 1 2))) (PR 4 1))
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_1467 1 F [] t654 = true := rfl
private theorem st_1467_ok : ∃ st mv, certSigmaS1Tbl.get 1467 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1467) (mv := MF 1 F (LD d646) t654) rfl (checkSigmaMove_freeze_of rfl d646_ok t654_ok)

private def st_1468 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t656 : ShortTree := (PL 4 1)
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [F] t656 = true := rfl
private def h658 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_1468 1 [T] h658 = true := rfl
private def t659 : ShortTree := (PL 4 1)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,F] t659 = true := rfl
private def h661 : HereWit := (DF 1)
private theorem h661_ok : checkHereWit certSigmaS1Tbl st_1468 1 [T,T] h661 = true := rfl
private def h663 : HereWit := (DF 1)
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_1468 1 [T,T,F] h663 = true := rfl
private def h665 : HereWit := (DF 4)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_1468 1 [T,T,F,F] h665 = true := rfl
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,F,F,F] t666 = true := rfl
private def t667 : ShortTree := (SN (some (HS (SW 1983 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SL (DF 1)))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,F,F,T] t667 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,F,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,F,T] t668 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t668
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,F] t662 = true := checkShortTree_node_of h663_ok t664_ok t668_ok
private def t669 : ShortTree := PF
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T,T] t669 = true := rfl
private def t660 : ShortTree := SN (some h661) t662 t669
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T,T] t660 = true := checkShortTree_node_of h661_ok t662_ok t669_ok
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [T] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t655 : ShortTree := SN none t656 t657
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_1468 1 T [] t655 = true := checkShortTree_node_of rfl t656_ok t657_ok
private theorem st_1468_ok : ∃ st mv, certSigmaS1Tbl.get 1468 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1468) (mv := MF 1 T (LS (SW 1982 1 0 2 0 [4,3,5,1,0,2,7,6,8])) t655) rfl (checkSigmaMove_freeze_of rfl rfl t655_ok)

private def st_1469 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def lst_1469 : SState := ⟨st_1469.frags, setBit4 st_1469.lmask 1⟩
private def d670_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 7 d670_tl = true := rfl
private def d671 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d671_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 6) d671 = true := rfl
private def d670_l6 : List DesubTree := d671 :: d670_tl
private theorem d670_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 6 d670_l6 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 5) d672 = true := rfl
private def d670_l5 : List DesubTree := d672 :: d670_l6
private theorem d670_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 5 d670_l5 = true := checkDesubChildren_cons_of d672_ok d670_l6_ok
private def d673 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d673_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 4) d673 = true := rfl
private def d670_l4 : List DesubTree := d673 :: d670_l5
private theorem d670_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 4 d670_l4 = true := checkDesubChildren_cons_of d673_ok d670_l5_ok
private def d674 : DesubTree := (DL 0)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 3) d674 = true := rfl
private def d670_l3 : List DesubTree := d674 :: d670_l4
private theorem d670_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 3 d670_l3 = true := checkDesubChildren_cons_of d674_ok d670_l4_ok
private def d675 : DesubTree := (DL 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 2) d675 = true := rfl
private def d670_l2 : List DesubTree := d675 :: d670_l3
private theorem d670_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 2 d670_l2 = true := checkDesubChildren_cons_of d675_ok d670_l3_ok
private def d676 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d676_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 1) d676 = true := rfl
private def d670_l1 : List DesubTree := d676 :: d670_l2
private theorem d670_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 1 d670_l1 = true := checkDesubChildren_cons_of d676_ok d670_l2_ok
private def d677 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d677_ok : checkDesubTree certSigmaS1Tbl lst_1469 (A0.setS 0 0) d677 = true := rfl
private def d670_l0 : List DesubTree := d677 :: d670_l1
private theorem d670_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1469 A0 0 T 0 d670_l0 = true := checkDesubChildren_cons_of d677_ok d670_l1_ok
private def d670 : DesubTree := BS 0 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS1Tbl lst_1469 A0 d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private def t678 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (PR 4 1))
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1469 1 F [] t678 = true := rfl
private theorem st_1469_ok : ∃ st mv, certSigmaS1Tbl.get 1469 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1469) (mv := MF 1 F (LD d670) t678) rfl (checkSigmaMove_freeze_of rfl d670_ok t678_ok)

private def st_1470 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def lst_1470 : SState := ⟨st_1470.frags, setBit4 st_1470.lmask 1⟩
private def d679_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d679_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 6 d679_tl = true := rfl
private def d680 : DesubTree := (DL 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 5) d680 = true := rfl
private def d679_l5 : List DesubTree := d680 :: d679_tl
private theorem d679_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 5 d679_l5 = true := checkDesubChildren_cons_of d680_ok d679_tl_ok
private def d681 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d681_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 4) d681 = true := rfl
private def d679_l4 : List DesubTree := d681 :: d679_l5
private theorem d679_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 4 d679_l4 = true := checkDesubChildren_cons_of d681_ok d679_l5_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 3) d682 = true := rfl
private def d679_l3 : List DesubTree := d682 :: d679_l4
private theorem d679_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 3 d679_l3 = true := checkDesubChildren_cons_of d682_ok d679_l4_ok
private def d683 : DesubTree := (DL 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 2) d683 = true := rfl
private def d679_l2 : List DesubTree := d683 :: d679_l3
private theorem d679_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 2 d679_l2 = true := checkDesubChildren_cons_of d683_ok d679_l3_ok
private def d684 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d684_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 1) d684 = true := rfl
private def d679_l1 : List DesubTree := d684 :: d679_l2
private theorem d679_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 1 d679_l1 = true := checkDesubChildren_cons_of d684_ok d679_l2_ok
private def d685_tl : List DesubTree := [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)])]
private theorem d685_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1470 (A0.setS 0 0) 1 F 4 d685_tl = true := rfl
private def d686 : DesubTree := (DG 1 1)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl lst_1470 ((A0.setS 0 0).setP 1 3) d686 = true := rfl
private def d685_l3 : List DesubTree := d686 :: d685_tl
private theorem d685_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1470 (A0.setS 0 0) 1 F 3 d685_l3 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d687 : DesubTree := (DG 1 1)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl lst_1470 ((A0.setS 0 0).setP 1 2) d687 = true := rfl
private def d685_l2 : List DesubTree := d687 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1470 (A0.setS 0 0) 1 F 2 d685_l2 = true := checkDesubChildren_cons_of d687_ok d685_l3_ok
private def d688 : DesubTree := (DG 1 1)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl lst_1470 ((A0.setS 0 0).setP 1 1) d688 = true := rfl
private def d685_l1 : List DesubTree := d688 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1470 (A0.setS 0 0) 1 F 1 d685_l1 = true := checkDesubChildren_cons_of d688_ok d685_l2_ok
private def d689 : DesubTree := (DG 1 1)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl lst_1470 ((A0.setS 0 0).setP 1 0) d689 = true := rfl
private def d685_l0 : List DesubTree := d689 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1470 (A0.setS 0 0) 1 F 0 d685_l0 = true := checkDesubChildren_cons_of d689_ok d685_l1_ok
private def d685 : DesubTree := BP 1 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS1Tbl lst_1470 (A0.setS 0 0) d685 = true := checkDesubTree_branchP_of rfl d685_l0_ok
private def d679_l0 : List DesubTree := d685 :: d679_l1
private theorem d679_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1470 A0 0 T 0 d679_l0 = true := checkDesubChildren_cons_of d685_ok d679_l1_ok
private def d679 : DesubTree := BS 0 d679_l0
private theorem d679_ok : checkDesubTree certSigmaS1Tbl lst_1470 A0 d679 = true := checkDesubTree_branchS_of rfl d679_l0_ok
private def t690 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (SN (some (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (PR 4 1) (PR 5 1)) (PR 1 2)))
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_1470 1 F [] t690 = true := rfl
private theorem st_1470_ok : ∃ st mv, certSigmaS1Tbl.get 1470 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1470) (mv := MF 1 F (LD d679) t690) rfl (checkSigmaMove_freeze_of rfl d679_ok t690_ok)

private def st_1471 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def lst_1471 : SState := ⟨st_1471.frags, setBit4 st_1471.lmask 1⟩
private def d691_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 7 d691_tl = true := rfl
private def d692 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d692_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 6) d692 = true := rfl
private def d691_l6 : List DesubTree := d692 :: d691_tl
private theorem d691_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 6 d691_l6 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DL 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 5) d693 = true := rfl
private def d691_l5 : List DesubTree := d693 :: d691_l6
private theorem d691_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 5 d691_l5 = true := checkDesubChildren_cons_of d693_ok d691_l6_ok
private def d694 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d694_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 4) d694 = true := rfl
private def d691_l4 : List DesubTree := d694 :: d691_l5
private theorem d691_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 4 d691_l4 = true := checkDesubChildren_cons_of d694_ok d691_l5_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 3) d695 = true := rfl
private def d691_l3 : List DesubTree := d695 :: d691_l4
private theorem d691_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 3 d691_l3 = true := checkDesubChildren_cons_of d695_ok d691_l4_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 2) d696 = true := rfl
private def d691_l2 : List DesubTree := d696 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 2 d691_l2 = true := checkDesubChildren_cons_of d696_ok d691_l3_ok
private def d697 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d697_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 1) d697 = true := rfl
private def d691_l1 : List DesubTree := d697 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 1 d691_l1 = true := checkDesubChildren_cons_of d697_ok d691_l2_ok
private def d698 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d698_ok : checkDesubTree certSigmaS1Tbl lst_1471 (A0.setS 0 0) d698 = true := rfl
private def d691_l0 : List DesubTree := d698 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1471 A0 0 T 0 d691_l0 = true := checkDesubChildren_cons_of d698_ok d691_l1_ok
private def d691 : DesubTree := BS 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl lst_1471 A0 d691 = true := checkDesubTree_branchS_of rfl d691_l0_ok
private def t700 : ShortTree := (SN (some (DF 4)) (PR 4 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) (PR 1 2) (PR 5 1)) PF))) PF) (PR 1 2)))
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1471 1 F [F] t700 = true := rfl
private def t701 : ShortTree := (PR 4 1)
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_1471 1 F [T] t701 = true := rfl
private def t699 : ShortTree := SN none t700 t701
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1471 1 F [] t699 = true := checkShortTree_node_of rfl t700_ok t701_ok
private theorem st_1471_ok : ∃ st mv, certSigmaS1Tbl.get 1471 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1471) (mv := MF 1 F (LD d691) t699) rfl (checkSigmaMove_freeze_of rfl d691_ok t699_ok)

private def st_1472 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [F] [])] 1)
private def lst_1472 : SState := ⟨st_1472.frags, setBit4 st_1472.lmask 1⟩
private def d702_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 7 d702_tl = true := rfl
private def d703 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d703_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 6) d703 = true := rfl
private def d702_l6 : List DesubTree := d703 :: d702_tl
private theorem d702_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 6 d702_l6 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d704 : DesubTree := (DL 0)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 5) d704 = true := rfl
private def d702_l5 : List DesubTree := d704 :: d702_l6
private theorem d702_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 5 d702_l5 = true := checkDesubChildren_cons_of d704_ok d702_l6_ok
private def d705 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d705_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 4) d705 = true := rfl
private def d702_l4 : List DesubTree := d705 :: d702_l5
private theorem d702_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 4 d702_l4 = true := checkDesubChildren_cons_of d705_ok d702_l5_ok
private def d706 : DesubTree := (DL 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 3) d706 = true := rfl
private def d702_l3 : List DesubTree := d706 :: d702_l4
private theorem d702_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 3 d702_l3 = true := checkDesubChildren_cons_of d706_ok d702_l4_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 2) d707 = true := rfl
private def d702_l2 : List DesubTree := d707 :: d702_l3
private theorem d702_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 2 d702_l2 = true := checkDesubChildren_cons_of d707_ok d702_l3_ok
private def d708 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d708_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 1) d708 = true := rfl
private def d702_l1 : List DesubTree := d708 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 1 d702_l1 = true := checkDesubChildren_cons_of d708_ok d702_l2_ok
private def d709 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])])
private theorem d709_ok : checkDesubTree certSigmaS1Tbl lst_1472 (A0.setS 0 0) d709 = true := rfl
private def d702_l0 : List DesubTree := d709 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1472 A0 0 T 0 d702_l0 = true := checkDesubChildren_cons_of d709_ok d702_l1_ok
private def d702 : DesubTree := BS 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl lst_1472 A0 d702 = true := checkDesubTree_branchS_of rfl d702_l0_ok
private def t710 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (PR 4 1))
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_1472 1 F [] t710 = true := rfl
private theorem st_1472_ok : ∃ st mv, certSigmaS1Tbl.get 1472 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1472) (mv := MF 1 F (LD d702) t710) rfl (checkSigmaMove_freeze_of rfl d702_ok t710_ok)

private def st_1473 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def lst_1473 : SState := ⟨st_1473.frags, setBit4 st_1473.lmask 1⟩
private def d711_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 6 d711_tl = true := rfl
private def d712 : DesubTree := (DL 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 5) d712 = true := rfl
private def d711_l5 : List DesubTree := d712 :: d711_tl
private theorem d711_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 5 d711_l5 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d713 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d713_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 4) d713 = true := rfl
private def d711_l4 : List DesubTree := d713 :: d711_l5
private theorem d711_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 4 d711_l4 = true := checkDesubChildren_cons_of d713_ok d711_l5_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 3) d714 = true := rfl
private def d711_l3 : List DesubTree := d714 :: d711_l4
private theorem d711_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 3 d711_l3 = true := checkDesubChildren_cons_of d714_ok d711_l4_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 2) d715 = true := rfl
private def d711_l2 : List DesubTree := d715 :: d711_l3
private theorem d711_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 2 d711_l2 = true := checkDesubChildren_cons_of d715_ok d711_l3_ok
private def d716 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d716_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 1) d716 = true := rfl
private def d711_l1 : List DesubTree := d716 :: d711_l2
private theorem d711_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 1 d711_l1 = true := checkDesubChildren_cons_of d716_ok d711_l2_ok
private def d717 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)])])
private theorem d717_ok : checkDesubTree certSigmaS1Tbl lst_1473 (A0.setS 0 0) d717 = true := rfl
private def d711_l0 : List DesubTree := d717 :: d711_l1
private theorem d711_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1473 A0 0 T 0 d711_l0 = true := checkDesubChildren_cons_of d717_ok d711_l1_ok
private def d711 : DesubTree := BS 0 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS1Tbl lst_1473 A0 d711 = true := checkDesubTree_branchS_of rfl d711_l0_ok
private def t718 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (PR 4 1))
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_1473 1 F [] t718 = true := rfl
private theorem st_1473_ok : ∃ st mv, certSigmaS1Tbl.get 1473 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1473) (mv := MF 1 F (LD d711) t718) rfl (checkSigmaMove_freeze_of rfl d711_ok t718_ok)

private def st_1474 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t720 : ShortTree := (PL 4 1)
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_1474 1 T [F] t720 = true := rfl
private def h722 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h722_ok : checkHereWit certSigmaS1Tbl st_1474 1 [T] h722 = true := rfl
private def t723 : ShortTree := (PL 4 1)
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_1474 1 T [T,F] t723 = true := rfl
private def t724 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (HS (SW 1985 0 2 0 0 [3,1,0,2,4,5,6,7]))) (PL 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (HS (SW 1986 0 2 0 0 [3,1,0,2,4,5,6,7])))) PF) PF)) PF) PF))) PF) PF)
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_1474 1 T [T,T] t724 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_1474 1 T [T] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def t719 : ShortTree := SN none t720 t721
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_1474 1 T [] t719 = true := checkShortTree_node_of rfl t720_ok t721_ok
private theorem st_1474_ok : ∃ st mv, certSigmaS1Tbl.get 1474 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1474) (mv := MF 1 T (LS (SW 1984 1 0 2 0 [4,3,5,1,0,2,7,6,8])) t719) rfl (checkSigmaMove_freeze_of rfl rfl t719_ok)

private def st_1475 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t726 : ShortTree := (SN (some (DF 1)) (PR 4 1) (PR 1 0))
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [F] t726 = true := rfl
private def h728 : HereWit := (HS (SW 2688 2 0 0 0 [2,3,5,6,4,1,0]))
private theorem h728_ok : checkHereWit certSigmaS1Tbl st_1475 1 [T] h728 = true := rfl
private def h730 : HereWit := (DF 1)
private theorem h730_ok : checkHereWit certSigmaS1Tbl st_1475 1 [F,T] h730 = true := rfl
private def h732 : HereWit := (DF 1)
private theorem h732_ok : checkHereWit certSigmaS1Tbl st_1475 1 [F,F,T] h732 = true := rfl
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [F,F,F,T] t733 = true := rfl
private def h735 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_1475 1 [T,F,F,T] h735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [F,T,F,F,T] t736 = true := rfl
private def t737 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 3)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (SL (DF 1)) PF) (PR 4 1))) PF) PF)) PF)
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [T,T,F,F,T] t737 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [T,F,F,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t731 : ShortTree := SN (some h732) t733 t734
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [F,F,T] t731 = true := checkShortTree_node_of h732_ok t733_ok t734_ok
private def t738 : ShortTree := (PR 4 1)
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [T,F,T] t738 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t738
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [F,T] t729 = true := checkShortTree_node_of h730_ok t731_ok t738_ok
private def t739 : ShortTree := (PR 1 0)
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [T,T] t739 = true := rfl
private def t727 : ShortTree := SN (some h728) t729 t739
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [T] t727 = true := checkShortTree_node_of h728_ok t729_ok t739_ok
private def t725 : ShortTree := SN none t726 t727
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_1475 1 F [] t725 = true := checkShortTree_node_of rfl t726_ok t727_ok
private theorem st_1475_ok : ∃ st mv, certSigmaS1Tbl.get 1475 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1475) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 1),(DR 1),(DG 2 0),(DG 2 0),(DR 1),(DG 2 0),(DR 1),(DR 1),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t725) rfl (checkSigmaMove_freeze_of rfl rfl t725_ok)

private def st_1476 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] [])] 0)
private def t740 : ShortTree := (SN none (SN (some (DF 0)) (PR 3 1) (PR 0 0)) (PR 2 1))
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_1476 0 F [] t740 = true := rfl
private theorem st_1476_ok : ∃ st mv, certSigmaS1Tbl.get 1476 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1476) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])])) t740) rfl (checkSigmaMove_freeze_of rfl rfl t740_ok)

private def st_1477 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t741 : ShortTree := (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 2 1))
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_1477 0 F [] t741 = true := rfl
private theorem st_1477_ok : ∃ st mv, certSigmaS1Tbl.get 1477 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1477) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])])) t741) rfl (checkSigmaMove_freeze_of rfl rfl t741_ok)

private def st_1478 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F])] 1)
private def t743 : ShortTree := (PR 6 1)
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [F] t743 = true := rfl
private def h745 : HereWit := (HS (SW 1479 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h745_ok : checkHereWit certSigmaS1Tbl st_1478 1 [T] h745 = true := rfl
private def h747 : HereWit := (DF 4)
private theorem h747_ok : checkHereWit certSigmaS1Tbl st_1478 1 [F,T] h747 = true := rfl
private def h749 : HereWit := (DF 2)
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_1478 1 [F,F,T] h749 = true := rfl
private def t750 : ShortTree := PF
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [F,F,F,T] t750 = true := rfl
private def h752 : HereWit := (DF 4)
private theorem h752_ok : checkHereWit certSigmaS1Tbl st_1478 1 [T,F,F,T] h752 = true := rfl
private def t753 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [F,T,F,F,T] t753 = true := rfl
private def t754 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1480 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [T,T,F,F,T] t754 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t754
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [T,F,F,T] t751 = true := checkShortTree_node_of h752_ok t753_ok t754_ok
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [F,F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t755 : ShortTree := (PR 2 2)
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [T,F,T] t755 = true := rfl
private def t746 : ShortTree := SN (some h747) t748 t755
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [F,T] t746 = true := checkShortTree_node_of h747_ok t748_ok t755_ok
private def t756 : ShortTree := (PR 4 0)
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [T,T] t756 = true := rfl
private def t744 : ShortTree := SN (some h745) t746 t756
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [T] t744 = true := checkShortTree_node_of h745_ok t746_ok t756_ok
private def t742 : ShortTree := SN none t743 t744
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_1478 1 F [] t742 = true := checkShortTree_node_of rfl t743_ok t744_ok
private theorem st_1478_ok : ∃ st mv, certSigmaS1Tbl.get 1478 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1478) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t742) rfl (checkSigmaMove_freeze_of rfl rfl t742_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 3 1) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 3 1) (PR 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1479 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) (SN none (SN (some (DF 2)) (PR 2 2) (PR 6 1)) (PR 4 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1481 sl16 = true := rfl

private def st_1482 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 1)
private def lst_1482 : SState := ⟨st_1482.frags, setBit4 st_1482.lmask 1⟩
private def d757_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d757_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1482 A0 0 T 2 d757_tl = true := rfl
private def d758 : DesubTree := (BP 1 [(DR 1),(DR 1),(DR 1),(BS 1 [(DL 1),(DL 1),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 1),(DR 0),(DG 2 1),(DR 0),(DR 0),(DG 2 1)]),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 1),(DR 0),(DG 2 1),(DR 0),(DR 0),(DG 2 1)]),(DL 1),(DL 1),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DG 2 0),(DR 1),(DR 1),(DG 2 0)])
private theorem d758_ok : checkDesubTree certSigmaS1Tbl lst_1482 (A0.setS 0 1) d758 = true := rfl
private def d757_l1 : List DesubTree := d758 :: d757_tl
private theorem d757_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1482 A0 0 T 1 d757_l1 = true := checkDesubChildren_cons_of d758_ok d757_tl_ok
private def d759 : DesubTree := (DL 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl lst_1482 (A0.setS 0 0) d759 = true := rfl
private def d757_l0 : List DesubTree := d759 :: d757_l1
private theorem d757_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1482 A0 0 T 0 d757_l0 = true := checkDesubChildren_cons_of d759_ok d757_l1_ok
private def d757 : DesubTree := BS 0 d757_l0
private theorem d757_ok : checkDesubTree certSigmaS1Tbl lst_1482 A0 d757 = true := checkDesubTree_branchS_of rfl d757_l0_ok
private def t761 : ShortTree := (SN (some (DF 1)) (PR 4 1) (PR 1 0))
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [F] t761 = true := rfl
private def h763 : HereWit := (HS (SW 1987 0 2 0 0 [1,0,2,3,4,5,6]))
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_1482 1 [T] h763 = true := rfl
private def h765 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]))
private theorem h765_ok : checkHereWit certSigmaS1Tbl st_1482 1 [F,T] h765 = true := rfl
private def h767 : HereWit := (DF 1)
private theorem h767_ok : checkHereWit certSigmaS1Tbl st_1482 1 [F,F,T] h767 = true := rfl
private def t768 : ShortTree := PF
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [F,F,F,T] t768 = true := rfl
private def h770 : HereWit := (DF 1)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_1482 1 [T,F,F,T] h770 = true := rfl
private def t771 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 0) (SL (DF 3)))) PF) PF))) PF)
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [F,T,F,F,T] t771 = true := rfl
private def t772 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]))) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 1)) PF) (PR 4 1))) PF) PF)) PF)
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [T,T,F,F,T] t772 = true := rfl
private def t769 : ShortTree := SN (some h770) t771 t772
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [T,F,F,T] t769 = true := checkShortTree_node_of h770_ok t771_ok t772_ok
private def t766 : ShortTree := SN (some h767) t768 t769
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [F,F,T] t766 = true := checkShortTree_node_of h767_ok t768_ok t769_ok
private def t773 : ShortTree := (PR 4 1)
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [T,F,T] t773 = true := rfl
private def t764 : ShortTree := SN (some h765) t766 t773
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [F,T] t764 = true := checkShortTree_node_of h765_ok t766_ok t773_ok
private def t774 : ShortTree := (PR 1 0)
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [T,T] t774 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t774
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [T] t762 = true := checkShortTree_node_of h763_ok t764_ok t774_ok
private def t760 : ShortTree := SN none t761 t762
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_1482 1 F [] t760 = true := checkShortTree_node_of rfl t761_ok t762_ok
private theorem st_1482_ok : ∃ st mv, certSigmaS1Tbl.get 1482 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1482) (mv := MF 1 F (LD d757) t760) rfl (checkSigmaMove_freeze_of rfl d757_ok t760_ok)

theorem sigmaS1P14_ok :
    ∀ i, 1406 ≤ i → i < 1483 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1443
  · 
    by_cases h1 : i < 1424
    · 
      by_cases h2 : i < 1415
      · 
        by_cases h3 : i < 1410
        · 
          by_cases h4 : i < 1408
          · 
            by_cases h5 : i < 1407
            · exact (by omega : 1406 = i) ▸ st_1406_ok
            · exact (by omega : 1407 = i) ▸ st_1407_ok
          · 
            by_cases h6 : i < 1409
            · exact (by omega : 1408 = i) ▸ st_1408_ok
            · exact (by omega : 1409 = i) ▸ st_1409_ok
        · 
          by_cases h7 : i < 1412
          · 
            by_cases h8 : i < 1411
            · exact (by omega : 1410 = i) ▸ st_1410_ok
            · exact (by omega : 1411 = i) ▸ st_1411_ok
          · 
            by_cases h9 : i < 1413
            · exact (by omega : 1412 = i) ▸ st_1412_ok
            · 
              by_cases h10 : i < 1414
              · exact (by omega : 1413 = i) ▸ st_1413_ok
              · exact (by omega : 1414 = i) ▸ st_1414_ok
      · 
        by_cases h11 : i < 1419
        · 
          by_cases h12 : i < 1417
          · 
            by_cases h13 : i < 1416
            · exact (by omega : 1415 = i) ▸ st_1415_ok
            · exact (by omega : 1416 = i) ▸ st_1416_ok
          · 
            by_cases h14 : i < 1418
            · exact (by omega : 1417 = i) ▸ st_1417_ok
            · exact (by omega : 1418 = i) ▸ st_1418_ok
        · 
          by_cases h15 : i < 1421
          · 
            by_cases h16 : i < 1420
            · exact (by omega : 1419 = i) ▸ st_1419_ok
            · exact (by omega : 1420 = i) ▸ st_1420_ok
          · 
            by_cases h17 : i < 1422
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1422; omega)
            · 
              by_cases h18 : i < 1423
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1423; omega)
              · exact (by omega : 1423 = i) ▸ st_1423_ok
    · 
      by_cases h19 : i < 1433
      · 
        by_cases h20 : i < 1428
        · 
          by_cases h21 : i < 1426
          · 
            by_cases h22 : i < 1425
            · exact (by omega : 1424 = i) ▸ st_1424_ok
            · exact (by omega : 1425 = i) ▸ st_1425_ok
          · 
            by_cases h23 : i < 1427
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1427; omega)
            · exact (by omega : 1427 = i) ▸ st_1427_ok
        · 
          by_cases h24 : i < 1430
          · 
            by_cases h25 : i < 1429
            · exact (by omega : 1428 = i) ▸ st_1428_ok
            · exact (by omega : 1429 = i) ▸ st_1429_ok
          · 
            by_cases h26 : i < 1431
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1431; omega)
            · 
              by_cases h27 : i < 1432
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1432; omega)
              · exact (by omega : 1432 = i) ▸ st_1432_ok
      · 
        by_cases h28 : i < 1438
        · 
          by_cases h29 : i < 1435
          · 
            by_cases h30 : i < 1434
            · exact (by omega : 1433 = i) ▸ st_1433_ok
            · exact (by omega : 1434 = i) ▸ st_1434_ok
          · 
            by_cases h31 : i < 1436
            · exact (by omega : 1435 = i) ▸ st_1435_ok
            · 
              by_cases h32 : i < 1437
              · exact (by omega : 1436 = i) ▸ st_1436_ok
              · exact (by omega : 1437 = i) ▸ st_1437_ok
        · 
          by_cases h33 : i < 1440
          · 
            by_cases h34 : i < 1439
            · exact (by omega : 1438 = i) ▸ st_1438_ok
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1440; omega)
          · 
            by_cases h35 : i < 1441
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1441; omega)
            · 
              by_cases h36 : i < 1442
              · exact (by omega : 1441 = i) ▸ st_1441_ok
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1443; omega)
  · 
    by_cases h37 : i < 1463
    · 
      by_cases h38 : i < 1453
      · 
        by_cases h39 : i < 1447
        · 
          by_cases h40 : i < 1445
          · 
            by_cases h41 : i < 1444
            · exact (by omega : 1443 = i) ▸ st_1443_ok
            · exact (by omega : 1444 = i) ▸ st_1444_ok
          · 
            by_cases h42 : i < 1446
            · exact (by omega : 1445 = i) ▸ st_1445_ok
            · exact (by omega : 1446 = i) ▸ st_1446_ok
        · 
          by_cases h43 : i < 1449
          · 
            by_cases h44 : i < 1448
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1448; omega)
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1449; omega)
          · 
            by_cases h45 : i < 1450
            · exact (by omega : 1449 = i) ▸ st_1449_ok
            · 
              by_cases h46 : i < 1451
              · exact (by omega : 1450 = i) ▸ st_1450_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1453; omega)
      · 
        by_cases h47 : i < 1457
        · 
          by_cases h48 : i < 1455
          · 
            by_cases h49 : i < 1454
            · exact (by omega : 1453 = i) ▸ st_1453_ok
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1455; omega)
          · 
            by_cases h50 : i < 1456
            · exact (by omega : 1455 = i) ▸ st_1455_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1457; omega)
        · 
          by_cases h51 : i < 1459
          · 
            by_cases h52 : i < 1458
            · exact (by omega : 1457 = i) ▸ st_1457_ok
            · exact (by omega : 1458 = i) ▸ st_1458_ok
          · 
            by_cases h53 : i < 1460
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1460; omega)
            · 
              by_cases h54 : i < 1462
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1462; omega)
              · exact (by omega : 1462 = i) ▸ st_1462_ok
    · 
      by_cases h55 : i < 1472
      · 
        by_cases h56 : i < 1467
        · 
          by_cases h57 : i < 1465
          · 
            by_cases h58 : i < 1464
            · exact (by omega : 1463 = i) ▸ st_1463_ok
            · exact (by omega : 1464 = i) ▸ st_1464_ok
          · 
            by_cases h59 : i < 1466
            · exact (by omega : 1465 = i) ▸ st_1465_ok
            · exact (by omega : 1466 = i) ▸ st_1466_ok
        · 
          by_cases h60 : i < 1469
          · 
            by_cases h61 : i < 1468
            · exact (by omega : 1467 = i) ▸ st_1467_ok
            · exact (by omega : 1468 = i) ▸ st_1468_ok
          · 
            by_cases h62 : i < 1470
            · exact (by omega : 1469 = i) ▸ st_1469_ok
            · 
              by_cases h63 : i < 1471
              · exact (by omega : 1470 = i) ▸ st_1470_ok
              · exact (by omega : 1471 = i) ▸ st_1471_ok
      · 
        by_cases h64 : i < 1477
        · 
          by_cases h65 : i < 1474
          · 
            by_cases h66 : i < 1473
            · exact (by omega : 1472 = i) ▸ st_1472_ok
            · exact (by omega : 1473 = i) ▸ st_1473_ok
          · 
            by_cases h67 : i < 1475
            · exact (by omega : 1474 = i) ▸ st_1474_ok
            · 
              by_cases h68 : i < 1476
              · exact (by omega : 1475 = i) ▸ st_1475_ok
              · exact (by omega : 1476 = i) ▸ st_1476_ok
        · 
          by_cases h69 : i < 1479
          · 
            by_cases h70 : i < 1478
            · exact (by omega : 1477 = i) ▸ st_1477_ok
            · exact (by omega : 1478 = i) ▸ st_1478_ok
          · 
            by_cases h71 : i < 1481
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1481; omega)
            · 
              by_cases h72 : i < 1482
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1482; omega)
              · exact (by omega : 1482 = i) ▸ st_1482_ok

end SigmaS1P14

end XYXAvoid
