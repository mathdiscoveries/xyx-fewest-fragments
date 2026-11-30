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
# Pure-Kernel `W_sigma` Verification Part 22 for `S1` (states 1975..2004)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P22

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

private def st_1975 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F])] 3)
private def t1 : ShortTree := (PL 8 0)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [F] t1 = true := rfl
private def h3 : HereWit := (DF 8)
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T] h3 = true := rfl
private def h5 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]))
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F] h5 = true := rfl
private def h7 : HereWit := (DF 3)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,F] t8 = true := rfl
private def h10 : HereWit := (DF 8)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (PL 8 0)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,F] t11 = true := rfl
private def h13 : HereWit := (DF 8)
private theorem h13_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T,T] h13 = true := rfl
private def h15 : HereWit := (DF 8)
private theorem h15_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T,T,F] h15 = true := rfl
private def h17 : HereWit := (DF 3)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T,T,F,F] h17 = true := rfl
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,F] t18 = true := rfl
private def h20 : HereWit := (DF 8)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T,T,F,F,T] h20 = true := rfl
private def h22 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]))
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_1975 2 [T,F,F,T,T,F,F,T,F] h22 = true := rfl
private def t23 : ShortTree := (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]))) (SL (DF 3)) (SL (DF 8))))
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,T,F,F] t23 = true := rfl
private def t24 : ShortTree := PF
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,T,F,T] t24 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,T,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,T,T] t25 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t25
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t25_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F,T] t26 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t26
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t26_ok
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T,T] t27 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t27
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T,T] t12 = true := checkShortTree_node_of h13_ok t14_ok t27_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t28 : ShortTree := (PL 3 1)
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F,T] t28 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t28
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t28_ok
private def t29 : ShortTree := (PL 3 1)
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T,T] t29 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t29
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t29_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1975 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1975_ok : ∃ st mv, certSigmaS1Tbl.get 1975 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1975) (mv := MF 2 T (LD (BS 2 [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 8),(DL 8),(DL 8),(DL 8)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1976 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def t30 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2274 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1976 2 T [] t30 = true := rfl
private theorem st_1976_ok : ∃ st mv, certSigmaS1Tbl.get 1976 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1976) (mv := MF 2 T (LS (SW 2273 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_1977 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t31 : ShortTree := (SN none (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 2276 0 0 0 0 [0,1,2,3,4])))) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0))
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1977 1 T [] t31 = true := rfl
private theorem st_1977_ok : ∃ st mv, certSigmaS1Tbl.get 1977 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1977) (mv := MF 1 T (LS (SW 2275 0 1 0 0 [0,1,2,3,4,5,6])) t31) rfl (checkSigmaMove_freeze_of rfl rfl t31_ok)

private def st_1978 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 3)
private def h34 : HereWit := (DF 8)
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F] h34 = true := rfl
private def h36 : HereWit := (DF 3)
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F] h36 = true := rfl
private def t37 : ShortTree := PF
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,F] t37 = true := rfl
private def h39 : HereWit := (DF 8)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T] h39 = true := rfl
private def h41 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F] h41 = true := rfl
private def h43 : HereWit := (DF 3)
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,F] t44 = true := rfl
private def h46 : HereWit := (HS (SW 2278 0 1 0 0 [0,1,3,2,4,5,6,7]))
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F,F,T] h46 = true := rfl
private def h48 : HereWit := (DF 3)
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F,F,T,F] h48 = true := rfl
private def t49 : ShortTree := PF
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,F] t49 = true := rfl
private def h51 : HereWit := (DF 3)
private theorem h51_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F,F,T,F,T] h51 = true := rfl
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,T,F] t52 = true := rfl
private def h54 : HereWit := (DF 8)
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_1978 2 [F,F,T,F,F,T,F,T,T] h54 = true := rfl
private def t55 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2279 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF)
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,T,T,F] t55 = true := rfl
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,T,T,T] t56 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,T,T] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t50 : ShortTree := SN (some h51) t52 t53
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F,T] t50 = true := checkShortTree_node_of h51_ok t52_ok t53_ok
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,F] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t57 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF)) PF) PF)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T,T] t57 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t57
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t57_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t58 : ShortTree := (PL 8 0)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F,T] t58 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t58
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t58_ok
private def t59 : ShortTree := (PL 8 0)
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T,T] t59 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t59
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F,T] t38 = true := checkShortTree_node_of h39_ok t40_ok t59_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,F] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t60 : ShortTree := (PL 8 0)
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F,T] t60 = true := rfl
private def t33 : ShortTree := SN (some h34) t35 t60
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [F] t33 = true := checkShortTree_node_of h34_ok t35_ok t60_ok
private def t61 : ShortTree := (PL 8 0)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [T] t61 = true := rfl
private def t32 : ShortTree := SN none t33 t61
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1978 2 T [] t32 = true := checkShortTree_node_of rfl t33_ok t61_ok
private theorem st_1978_ok : ∃ st mv, certSigmaS1Tbl.get 1978 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1978) (mv := MF 2 T (LS (SW 2277 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t32) rfl (checkSigmaMove_freeze_of rfl rfl t32_ok)

private def st_1979 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h64 : HereWit := (DF 5)
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F] h64 = true := rfl
private def t65 : ShortTree := (PR 5 2)
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F] t65 = true := rfl
private def h67 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h67_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,F] h67 = true := rfl
private def h69 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,T,F] h69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 5)) (PR 5 2) (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 5 2)) PF)))
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,T,F] t70 = true := rfl
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,T,F] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t72 : ShortTree := (PR 2 2)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,F] t72 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t72
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t72_ok
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def h74 : HereWit := (HS (SW 2678 1 0 2 0 [7,5,3,4,6,0,2,1,8]))
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T] h74 = true := rfl
private def h76 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,T] h76 = true := rfl
private def h78 : HereWit := (DF 2)
private theorem h78_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,F,T] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,F,T] t79 = true := rfl
private def h81 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,F,F,T] h81 = true := rfl
private def h83 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,T,F,F,T] h83 = true := rfl
private def h85 : HereWit := (DF 2)
private theorem h85_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,F,T,F,F,T] h85 = true := rfl
private def t86 : ShortTree := PF
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,F,T,F,F,T] t86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,F,F,T,F,F,T] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,F,F,T,F,F,T] t89 = true := rfl
private def h91 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h91_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,T,F,F,T,F,F,T] h91 = true := rfl
private def t92 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 1980 0 2 1 0 [6,2,1,0,8,7,3,4,5]))))) PF)
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,T,F,F,T,F,F,T] t92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,T,F,F,T,F,F,T] t93 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,F,F,T,F,F,T] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,F,T,F,F,T] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,T,F,F,T] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,T,F,F,T] t94 = true := rfl
private def t82 : ShortTree := SN (some h83) t84 t94
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,F,F,T] t82 = true := checkShortTree_node_of h83_ok t84_ok t94_ok
private def h96 : HereWit := (HS (SW 1981 0 2 1 0 [6,2,1,0,8,7,3,4,5]))
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (DF 2)
private theorem h98_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,T,T,F,F,T] h98 = true := rfl
private def t99 : ShortTree := (PR 2 2)
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,T,T,F,F,T] t99 = true := rfl
private def h101 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h101_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,F,T,T,F,F,T] h101 = true := rfl
private def h103 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,T,F,T,T,F,F,T] h103 = true := rfl
private def h105 : HereWit := (DF 2)
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_1979 3 [F,F,T,F,T,T,F,F,T] h105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,F,T,F,T,T,F,F,T] t106 = true := rfl
private def h108 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h108_ok : checkHereWit certSigmaS1Tbl st_1979 3 [T,F,F,T,F,T,T,F,F,T] h108 = true := rfl
private def t109 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,F,F,T,F,T,T,F,F,T] t109 = true := rfl
private def t110 : ShortTree := (PR 5 2)
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,F,F,T,F,T,T,F,F,T] t110 = true := rfl
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,F,T,F,T,T,F,F,T] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,T,F,T,T,F,F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,T,F,T,T,F,F,T] t111 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t111
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,F,T,T,F,F,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t111_ok
private def t112 : ShortTree := PF
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,F,T,T,F,F,T] t112 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t112
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,T,T,F,F,T] t100 = true := checkShortTree_node_of h101_ok t102_ok t112_ok
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T,T,F,F,T] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,T,F,F,T] t113 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t113
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t113_ok
private def t80 : ShortTree := SN (some h81) t82 t95
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,F,T] t80 = true := checkShortTree_node_of h81_ok t82_ok t95_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t114 : ShortTree := (PR 5 2)
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,F,T] t114 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t114
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [F,T] t75 = true := checkShortTree_node_of h76_ok t77_ok t114_ok
private def t115 : ShortTree := (PR 2 2)
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T,T] t115 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t115
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [T] t73 = true := checkShortTree_node_of h74_ok t75_ok t115_ok
private def t62 : ShortTree := SN none t63 t73
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1979 3 F [] t62 = true := checkShortTree_node_of rfl t63_ok t73_ok
private theorem st_1979_ok : ∃ st mv, certSigmaS1Tbl.get 1979 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1979) (mv := MF 3 F (LS (SW 2280 1 3 0 2 [5,3,4,7,6,8,0,2,1])) t62) rfl (checkSigmaMove_freeze_of rfl rfl t62_ok)

private def st_1980 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t116 : ShortTree := (SN none (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PR 8 1) (SN (some (HS (SW 2282 0 1 0 0 [5,0,3,1,2,6,4]))) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 3)) PF) (PR 5 0))) PF) PF)) PF))) (PR 5 0)) (PR 3 2)))
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1980 2 F [] t116 = true := rfl
private theorem st_1980_ok : ∃ st mv, certSigmaS1Tbl.get 1980 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1980) (mv := MF 2 F (LS (SW 2281 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t116) rfl (checkSigmaMove_freeze_of rfl rfl t116_ok)

private def st_1981 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 3)
private def t118 : ShortTree := (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 3)) (PR 3 2) (PR 5 0)) PF))) PF) (PR 3 2)))
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1981 2 F [F] t118 = true := rfl
private def t119 : ShortTree := (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (HS (SW 2282 0 1 0 0 [0,5,1,3,2,4,6]))))) PF) PF))) PF) (PR 8 1))) (PR 5 0)) (PR 3 2))
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_1981 2 F [T] t119 = true := rfl
private def t117 : ShortTree := SN none t118 t119
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1981 2 F [] t117 = true := checkShortTree_node_of rfl t118_ok t119_ok
private theorem st_1981_ok : ∃ st mv, certSigmaS1Tbl.get 1981 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1981) (mv := MF 2 F (LS (SW 2283 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t117) rfl (checkSigmaMove_freeze_of rfl rfl t117_ok)

private def st_1982 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t121 : ShortTree := (PL 8 1)
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [F] t121 = true := rfl
private def h123 : HereWit := (HD (BS 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 6),(DG 1 0),(DG 1 0),(DR 6)]),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 2 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 7),(DL 3),(DL 7),(DL 7),(DL 3),(DL 3),(DL 3)]))
private theorem h123_ok : checkHereWit certSigmaS1Tbl st_1982 2 [T] h123 = true := rfl
private def t124 : ShortTree := (PL 8 1)
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,F] t124 = true := rfl
private def h126 : HereWit := (DF 5)
private theorem h126_ok : checkHereWit certSigmaS1Tbl st_1982 2 [T,T] h126 = true := rfl
private def h128 : HereWit := (DF 5)
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_1982 2 [T,T,F] h128 = true := rfl
private def h130 : HereWit := (DF 2)
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_1982 2 [T,T,F,F] h130 = true := rfl
private def t131 : ShortTree := PF
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,F,F,F] t131 = true := rfl
private def t132 : ShortTree := (SN (some (HS (SW 1983 1 0 0 0 [7,5,4,3,6,1,2,0]))) (SN (some (DF 8)) (PL 8 1) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 5)))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (DF 8))) PF) PF)) PF) PF))
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,F,F,T] t132 = true := rfl
private def t129 : ShortTree := SN (some h130) t131 t132
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,F,F] t129 = true := checkShortTree_node_of h130_ok t131_ok t132_ok
private def t133 : ShortTree := PF
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,F,T] t133 = true := rfl
private def t127 : ShortTree := SN (some h128) t129 t133
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,F] t127 = true := checkShortTree_node_of h128_ok t129_ok t133_ok
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T,T] t134 = true := rfl
private def t125 : ShortTree := SN (some h126) t127 t134
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T,T] t125 = true := checkShortTree_node_of h126_ok t127_ok t134_ok
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [T] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t120 : ShortTree := SN none t121 t122
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1982 2 T [] t120 = true := checkShortTree_node_of rfl t121_ok t122_ok
private theorem st_1982_ok : ∃ st mv, certSigmaS1Tbl.get 1982 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1982) (mv := MF 2 T (LS (SW 2284 0 2 1 0 [0,2,1,6,8,7,3,5,4])) t120) rfl (checkSigmaMove_freeze_of rfl rfl t120_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 2285 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1983 sl0 = true := rfl

private def st_1984 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t136 : ShortTree := (PL 8 1)
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1984 2 T [F] t136 = true := rfl
private def h138 : HereWit := (HD (BS 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 6),(DG 1 0),(DG 1 0),(DR 6)]),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 2 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 7),(DL 3),(DL 7),(DL 7),(DL 3),(DL 3),(DL 3)]))
private theorem h138_ok : checkHereWit certSigmaS1Tbl st_1984 2 [T] h138 = true := rfl
private def t139 : ShortTree := (PL 8 1)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_1984 2 T [T,F] t139 = true := rfl
private def t140 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (HS (SW 1985 1 0 0 0 [7,5,4,3,6,1,2,0]))) (PL 8 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (HS (SW 1986 1 0 0 0 [7,5,4,3,6,1,2,0])))) PF) PF)) PF) PF))) PF) PF)
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_1984 2 T [T,T] t140 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1984 2 T [T] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def t135 : ShortTree := SN none t136 t137
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1984 2 T [] t135 = true := checkShortTree_node_of rfl t136_ok t137_ok
private theorem st_1984_ok : ∃ st mv, certSigmaS1Tbl.get 1984 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1984) (mv := MF 2 T (LS (SW 2286 0 2 1 0 [0,2,1,6,8,7,3,5,4])) t135) rfl (checkSigmaMove_freeze_of rfl rfl t135_ok)

private def st_1985 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t141 : ShortTree := (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 2288 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_1985 1 T [] t141 = true := rfl
private theorem st_1985_ok : ∃ st mv, certSigmaS1Tbl.get 1985 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1985) (mv := MF 1 T (LS (SW 2287 1 0 0 0 [4,6,7,5,0,3,1,2])) t141) rfl (checkSigmaMove_freeze_of rfl rfl t141_ok)

private def sl1 : List SigmaMove := [
  (MF 1 F (LS (SW 2289 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HS (SW 2288 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 7 1) (PR 4 0))) PF) PF)) PF))) (PR 4 0)) (PR 3 2))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1986 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 1),(BP 1 [(DR 2),(DR 3),(DR 2),(BS 1 [(DL 2),(DL 2),(DL 2),(DG 5 0),(DL 2),(DG 5 0),(DL 2),(DL 2),(DL 2),(DG 5 0),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 3),(DR 2)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 0) (PR 3 0)) (PR 5 1)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1987 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PR 4 1) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PR 4 1) (PR 2 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1988 sl3 = true := rfl

private def st_1990 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t143 : ShortTree := (PL 5 0)
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [F] t143 = true := rfl
private def h145 : HereWit := (DF 5)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_1990 2 [T] h145 = true := rfl
private def t146 : ShortTree := (PL 5 0)
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,F] t146 = true := rfl
private def h148 : HereWit := (DF 5)
private theorem h148_ok : checkHereWit certSigmaS1Tbl st_1990 2 [T,T] h148 = true := rfl
private def h150 : HereWit := (DF 5)
private theorem h150_ok : checkHereWit certSigmaS1Tbl st_1990 2 [T,T,F] h150 = true := rfl
private def h152 : HereWit := (DF 3)
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_1990 2 [T,T,F,F] h152 = true := rfl
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,F,F,F] t153 = true := rfl
private def t154 : ShortTree := (SN (some (HS (SW 1991 1 0 0 0 [6,4,5,0,2,3,1]))) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF) PF))
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,F,F,T] t154 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,F,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,F,T] t155 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t155
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t155_ok
private def t156 : ShortTree := PF
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T,T] t156 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t156
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t156_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t142 : ShortTree := SN none t143 t144
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1990 2 T [] t142 = true := checkShortTree_node_of rfl t143_ok t144_ok
private theorem st_1990_ok : ∃ st mv, certSigmaS1Tbl.get 1990 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1990) (mv := MF 2 T (LS (SW 2290 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 2291 1 0 0 0 [2,3,5,6,4,0,1])) (SN none (PL 3 0) (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1991 sl4 = true := rfl

private def st_1992 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t157 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (HS (SW 1993 1 0 0 0 [6,4,5,0,2,3,1]))) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 1994 1 0 0 0 [6,4,5,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1992 2 T [] t157 = true := rfl
private theorem st_1992_ok : ∃ st mv, certSigmaS1Tbl.get 1992 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1992) (mv := MF 2 T (LS (SW 2292 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t157) rfl (checkSigmaMove_freeze_of rfl rfl t157_ok)

private def st_1993 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t158 : ShortTree := (SN none (PL 3 0) (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (HS (SW 2294 0 0 0 0 [0,2,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1993 1 T [] t158 = true := rfl
private theorem st_1993_ok : ∃ st mv, certSigmaS1Tbl.get 1993 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1993) (mv := MF 1 T (LS (SW 2293 1 0 0 0 [2,3,5,6,4,0,1])) t158) rfl (checkSigmaMove_freeze_of rfl rfl t158_ok)

private def sl5 : List SigmaMove := [
  (MF 1 F (LS (SW 2295 1 0 0 0 [2,3,5,6,4,0,1])) (SN none (PR 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 5 1) (SN (some (HS (SW 2294 0 0 0 0 [2,0,1]))) (SN (some (DF 2)) (PR 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 3 0) (PR 2 0))) PF) PF)) PF))) (PR 2 0)) (PR 2 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1994 sl5 = true := rfl

private def st_1995 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t159 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 1996 0 0 0 0 [4,0,3,1,2]))) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 6))) PF) PF)) PF) PF))) PF) PF)))
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1995 1 T [] t159 = true := rfl
private theorem st_1995_ok : ∃ st mv, certSigmaS1Tbl.get 1995 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1995) (mv := MF 1 T (LS (SW 2296 0 1 0 0 [0,1,2,3,4,5,6,7])) t159) rfl (checkSigmaMove_freeze_of rfl rfl t159_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 2297 0 0 0 0 [0,1,2,3,4])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 3))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1996 sl6 = true := rfl

private def st_1997 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h162 : HereWit := (HS (SW 2710 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F] h162 = true := rfl
private def h164 : HereWit := (DF 2)
private theorem h164_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F] h164 = true := rfl
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F] t165 = true := rfl
private def h167 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]))
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F] h167 = true := rfl
private def h169 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]))
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,F] h169 = true := rfl
private def h171 : HereWit := (DF 2)
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,F] h171 = true := rfl
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,F] t172 = true := rfl
private def h174 : HereWit := (DF 2)
private theorem h174_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,F] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,F] t175 = true := rfl
private def h177 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h177_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,F] h177 = true := rfl
private def h179 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h179_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T,F,F] h179 = true := rfl
private def h181 : HereWit := (DF 2)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,T,F,F,T,F,F] h181 = true := rfl
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,T,F,F,T,F,F] t182 = true := rfl
private def h184 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,T,F,F,T,F,F] h184 = true := rfl
private def t185 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,T,F,F,T,F,F] t185 = true := rfl
private def t186 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))) (SL (DF 2)) PF)
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,T,F,F,T,F,F] t186 = true := rfl
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,T,F,F,T,F,F] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T,F,F] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t187 : ShortTree := PF
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T,F,F] t187 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t187
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,F] t178 = true := checkShortTree_node_of h179_ok t180_ok t187_ok
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,F] t188 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t188
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,F] t176 = true := checkShortTree_node_of h177_ok t178_ok t188_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,F] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,F] t189 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t189
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t189_ok
private def h191 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F] h191 = true := rfl
private def h193 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F] h193 = true := rfl
private def h195 : HereWit := (DF 2)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,T,F,F] h195 = true := rfl
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,T,F,F] t196 = true := rfl
private def h198 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,T,F,F] h198 = true := rfl
private def h200 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,F,T,T,F,F] h200 = true := rfl
private def h202 : HereWit := (DF 2)
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,F,T,T,F,F] h202 = true := rfl
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,F,T,T,F,F] t203 = true := rfl
private def h205 : HereWit := (DF 2)
private theorem h205_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,F,T,T,F,F] h205 = true := rfl
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,F,T,T,F,F] t206 = true := rfl
private def h208 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,F,T,T,F,F] h208 = true := rfl
private def t209 : ShortTree := (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)])))
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t209 = true := rfl
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t210 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,F,T,T,F,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,F,T,T,F,F] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,F,T,T,F,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,F,T,T,F,F] t211 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t211
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,T,F,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t211_ok
private def h213 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,T,F,F] h213 = true := rfl
private def h215 : HereWit := (DF 2)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T,T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T,T,F,F] t216 = true := rfl
private def h218 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T,T,F,F,T,T,F,F] h218 = true := rfl
private def t219 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T,T,F,F,T,T,F,F] t219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T,T,F,F,T,T,F,F] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T,T,F,F] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t221 : ShortTree := PF
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,T,F,F] t221 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t221
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,T,F,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t221_ok
private def t197 : ShortTree := SN (some h198) t199 t212
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,T,F,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t212_ok
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def h223 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T,T,F,F] h223 = true := rfl
private def h225 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,T,T,F,F] h225 = true := rfl
private def h227 : HereWit := (DF 2)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,T,T,F,F] h227 = true := rfl
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,T,T,F,F] t228 = true := rfl
private def h230 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]))
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,T,T,F,F] h230 = true := rfl
private def t231 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,T,T,F,F] t231 = true := rfl
private def h233 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]))
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,T,T,F,F] h233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]))))
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,T,T,F,F] t234 = true := rfl
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,T,T,F,F] t235 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,T,T,F,F] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,T,T,F,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,T,T,F,F] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,T,T,F,F] t236 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t236
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T,T,F,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t236_ok
private def t237 : ShortTree := PF
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T,T,F,F] t237 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t237
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t237_ok
private def t192 : ShortTree := SN (some h193) t194 t222
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t222_ok
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F] t238 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t238
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F] t190 = true := checkShortTree_node_of h191_ok t192_ok t238_ok
private def t166 : ShortTree := SN (some h167) t168 t190
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t190_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def h240 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F] h240 = true := rfl
private def h242 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F] h242 = true := rfl
private def h244 : HereWit := (DF 2)
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F] h244 = true := rfl
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F] t245 = true := rfl
private def h247 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F] h247 = true := rfl
private def h249 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h249_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,F,T,F] h249 = true := rfl
private def h251 : HereWit := (DF 2)
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,F,T,F] h251 = true := rfl
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,F,T,F] t252 = true := rfl
private def h254 : HereWit := (DF 2)
private theorem h254_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,F,T,F] h254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,F,T,F] t255 = true := rfl
private def h257 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,F,T,F] h257 = true := rfl
private def h259 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h259_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T,F,F,T,F] h259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))))
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T,F,F,T,F] t260 = true := rfl
private def t261 : ShortTree := PF
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T,F,F,T,F] t261 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,F,T,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,F,T,F] t262 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t262
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,F,T,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t262_ok
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,F,T,F] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,F,T,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,F,T,F] t263 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t263
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t263_ok
private def h265 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h265_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F] h265 = true := rfl
private def h267 : HereWit := (DF 2)
private theorem h267_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T,F] h267 = true := rfl
private def t268 : ShortTree := (PR 2 2)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T,F] t268 = true := rfl
private def h270 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T,T,F,F,T,F] h270 = true := rfl
private def h272 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h272_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,T,T,F,F,T,F] h272 = true := rfl
private def h274 : HereWit := (DF 2)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,T,T,F,F,T,F] h274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,T,T,F,F,T,F] t275 = true := rfl
private def h277 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,T,T,F,F,T,F] h277 = true := rfl
private def t278 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 0),(DL 0)])))
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t279 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,T,T,F,F,T,F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,T,T,F,F,T,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,T,T,F,F,T,F] t280 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t280
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T,T,F,F,T,F] t271 = true := checkShortTree_node_of h272_ok t273_ok t280_ok
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T,T,F,F,T,F] t281 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t281
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T,F] t269 = true := checkShortTree_node_of h270_ok t271_ok t281_ok
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t282 : ShortTree := PF
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F] t282 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t282
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F] t264 = true := checkShortTree_node_of h265_ok t266_ok t282_ok
private def t246 : ShortTree := SN (some h247) t248 t264
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F] t246 = true := checkShortTree_node_of h247_ok t248_ok t264_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F] t283 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t283
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F] t241 = true := checkShortTree_node_of h242_ok t243_ok t283_ok
private def t284 : ShortTree := (PR 2 2)
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F] t284 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t284
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t284_ok
private def t161 : ShortTree := SN (some h162) t163 t239
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F] t161 = true := checkShortTree_node_of h162_ok t163_ok t239_ok
private def h286 : HereWit := (HS (SW 2680 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T] h286 = true := rfl
private def h288 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h288_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T] h288 = true := rfl
private def h290 : HereWit := (DF 2)
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T] h290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T] t291 = true := rfl
private def h293 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T] h293 = true := rfl
private def h295 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,F,T] h295 = true := rfl
private def h297 : HereWit := (DF 2)
private theorem h297_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,F,T] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,F,T] t298 = true := rfl
private def h300 : HereWit := (DF 2)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,F,T] h300 = true := rfl
private def t301 : ShortTree := PF
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,F,T] t301 = true := rfl
private def h303 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,F,T] h303 = true := rfl
private def t304 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 2299 0 1 2 0 [6,2,0,1,7,3,5,4,8]))))) PF)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,F,T] t304 = true := rfl
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,F,T] t305 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,F,T] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,F,T] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,F,T] t306 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t306
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t306_ok
private def h308 : HereWit := (HS (SW 2300 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T] h308 = true := rfl
private def h310 : HereWit := (DF 2)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T] h310 = true := rfl
private def t311 : ShortTree := (PR 2 2)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T] t311 = true := rfl
private def h313 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T,T,F,F,T] h313 = true := rfl
private def h315 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,T,T,F,F,T] h315 = true := rfl
private def h317 : HereWit := (DF 2)
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,T,T,F,F,T] h317 = true := rfl
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,T,T,F,F,T] t318 = true := rfl
private def h320 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h320_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,T,T,F,F,T] h320 = true := rfl
private def t321 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,T,T,F,F,T] t321 = true := rfl
private def t322 : ShortTree := (SN (some (HS (SW 2301 0 1 2 0 [6,2,0,1,7,3,5,4,8]))) (SL (DF 2)) PF)
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,T,T,F,F,T] t322 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,T,T,F,F,T] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,T,T,F,F,T] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t323 : ShortTree := PF
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,T,T,F,F,T] t323 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t323
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T,T,F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t323_ok
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T,T,F,F,T] t324 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t324
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T] t312 = true := checkShortTree_node_of h313_ok t314_ok t324_ok
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T] t325 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t325
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t325_ok
private def t292 : ShortTree := SN (some h293) t294 t307
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t307_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def h327 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T] h327 = true := rfl
private def h329 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,T] h329 = true := rfl
private def h331 : HereWit := (DF 2)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,T] h331 = true := rfl
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,T] t332 = true := rfl
private def h334 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h334_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,T] h334 = true := rfl
private def h336 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h336_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,F,T,F,T] h336 = true := rfl
private def h338 : HereWit := (DF 2)
private theorem h338_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,F,T,F,F,T,F,T] h338 = true := rfl
private def t339 : ShortTree := PF
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,F,T,F,F,T,F,T] t339 = true := rfl
private def h341 : HereWit := (DF 2)
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,F,T,F,F,T,F,T] h341 = true := rfl
private def t342 : ShortTree := PF
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,F,T,F,T] t342 = true := rfl
private def h344 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h344_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,F,T,F,T] h344 = true := rfl
private def t345 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,F,T,F,T] t345 = true := rfl
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,F,T,F,T] t346 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,F,T,F,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,F,T,F,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t337 : ShortTree := SN (some h338) t339 t340
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,F,T,F,T] t337 = true := checkShortTree_node_of h338_ok t339_ok t340_ok
private def t347 : ShortTree := PF
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,F,T,F,T] t347 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t347
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,F,T,F,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t347_ok
private def h349 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h349_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,T,F,F,T,F,T] h349 = true := rfl
private def h351 : HereWit := (DF 2)
private theorem h351_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,T,F,F,T,F,T] h351 = true := rfl
private def t352 : ShortTree := PF
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,T,F,F,T,F,T] t352 = true := rfl
private def h354 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_1997 3 [T,F,T,T,F,F,T,F,T] h354 = true := rfl
private def h356 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_1997 3 [F,T,F,T,T,F,F,T,F,T] h356 = true := rfl
private def t357 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DR 7)]),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))))
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,T,T,F,F,T,F,T] t357 = true := rfl
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,T,T,F,F,T,F,T] t358 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T,T,F,F,T,F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T,T,F,F,T,F,T] t359 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t359
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,T,F,F,T,F,T] t353 = true := checkShortTree_node_of h354_ok t355_ok t359_ok
private def t350 : ShortTree := SN (some h351) t352 t353
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,T,F,F,T,F,T] t350 = true := checkShortTree_node_of h351_ok t352_ok t353_ok
private def t360 : ShortTree := PF
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,T,F,F,T,F,T] t360 = true := rfl
private def t348 : ShortTree := SN (some h349) t350 t360
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,F,T,F,T] t348 = true := checkShortTree_node_of h349_ok t350_ok t360_ok
private def t333 : ShortTree := SN (some h334) t335 t348
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,F,T,F,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t348_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,F,T,F,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T,F,T] t361 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t361
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T,F,T] t328 = true := checkShortTree_node_of h329_ok t330_ok t361_ok
private def t362 : ShortTree := PF
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T,F,T] t362 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t362
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,F,T] t326 = true := checkShortTree_node_of h327_ok t328_ok t362_ok
private def t287 : ShortTree := SN (some h288) t289 t326
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [F,T] t287 = true := checkShortTree_node_of h288_ok t289_ok t326_ok
private def t363 : ShortTree := (PR 2 2)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T,T] t363 = true := rfl
private def t285 : ShortTree := SN (some h286) t287 t363
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [T] t285 = true := checkShortTree_node_of h286_ok t287_ok t363_ok
private def t160 : ShortTree := SN none t161 t285
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1997 3 F [] t160 = true := checkShortTree_node_of rfl t161_ok t285_ok
private theorem st_1997_ok : ∃ st mv, certSigmaS1Tbl.get 1997 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1997) (mv := MF 3 F (LS (SW 2298 0 3 1 2 [2,0,1,6,7,8,3,5,4])) t160) rfl (checkSigmaMove_freeze_of rfl rfl t160_ok)

private def st_1998 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def lst_1998 : SState := ⟨st_1998.frags, setBit4 st_1998.lmask 2⟩
private def d364_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 6 d364_tl = true := rfl
private def d365 : DesubTree := (DL 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 5) d365 = true := rfl
private def d364_l5 : List DesubTree := d365 :: d364_tl
private theorem d364_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 5 d364_l5 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d366_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 4) d366 = true := rfl
private def d364_l4 : List DesubTree := d366 :: d364_l5
private theorem d364_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 4 d364_l4 = true := checkDesubChildren_cons_of d366_ok d364_l5_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 3) d367 = true := rfl
private def d364_l3 : List DesubTree := d367 :: d364_l4
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 3 d364_l3 = true := checkDesubChildren_cons_of d367_ok d364_l4_ok
private def d368 : DesubTree := (DL 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 2) d368 = true := rfl
private def d364_l2 : List DesubTree := d368 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 2 d364_l2 = true := checkDesubChildren_cons_of d368_ok d364_l3_ok
private def d369 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d369_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 1) d369 = true := rfl
private def d364_l1 : List DesubTree := d369 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 1 d364_l1 = true := checkDesubChildren_cons_of d369_ok d364_l2_ok
private def d370 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])])
private theorem d370_ok : checkDesubTree certSigmaS1Tbl lst_1998 (A0.setS 0 0) d370 = true := rfl
private def d364_l0 : List DesubTree := d370 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1998 A0 0 T 0 d364_l0 = true := checkDesubChildren_cons_of d370_ok d364_l1_ok
private def d364 : DesubTree := BS 0 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl lst_1998 A0 d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def h373 : HereWit := (DF 8)
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_1998 2 [F] h373 = true := rfl
private def h375 : HereWit := (DF 2)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_1998 2 [F,F] h375 = true := rfl
private def t376 : ShortTree := PF
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,F,F] t376 = true := rfl
private def h378 : HereWit := (DF 8)
private theorem h378_ok : checkHereWit certSigmaS1Tbl st_1998 2 [T,F,F] h378 = true := rfl
private def t379 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 8)) (PR 8 1) (SN (some (DF 8)) (SL (DF 2)) PF))) PF) PF))) PF)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,T,F,F] t379 = true := rfl
private def h381 : HereWit := (HD (BP 0 [(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h381_ok : checkHereWit certSigmaS1Tbl st_1998 2 [T,T,F,F] h381 = true := rfl
private def h383 : HereWit := (DF 8)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_1998 2 [F,T,T,F,F] h383 = true := rfl
private def t384 : ShortTree := (PR 8 1)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,F,T,T,F,F] t384 = true := rfl
private def h386 : HereWit := (HD (BP 0 [(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DL 0),(DL 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_1998 2 [T,F,T,T,F,F] h386 = true := rfl
private def h388 : HereWit := (DF 8)
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1998 2 [F,T,F,T,T,F,F] h388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 0)])))) PF)))
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,F,T,F,T,T,F,F] t389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,F,T,F,T,T,F,F] t390 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,T,F,T,T,F,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t391 : ShortTree := PF
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,T,F,T,T,F,F] t391 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t391
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,F,T,T,F,F] t385 = true := checkShortTree_node_of h386_ok t387_ok t391_ok
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,T,T,F,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t392 : ShortTree := PF
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,T,T,F,F] t392 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t392
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,T,F,F] t380 = true := checkShortTree_node_of h381_ok t382_ok t392_ok
private def t377 : ShortTree := SN (some h378) t379 t380
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,F,F] t377 = true := checkShortTree_node_of h378_ok t379_ok t380_ok
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F,F] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t393 : ShortTree := (PR 8 1)
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T,F] t393 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t393
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [F] t372 = true := checkShortTree_node_of h373_ok t374_ok t393_ok
private def t394 : ShortTree := (PR 8 1)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [T] t394 = true := rfl
private def t371 : ShortTree := SN none t372 t394
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1998 2 F [] t371 = true := checkShortTree_node_of rfl t372_ok t394_ok
private theorem st_1998_ok : ∃ st mv, certSigmaS1Tbl.get 1998 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1998) (mv := MF 2 F (LD d364) t371) rfl (checkSigmaMove_freeze_of rfl d364_ok t371_ok)

private def st_1999 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t396 : ShortTree := (PL 8 1)
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [F] t396 = true := rfl
private def h398 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_1999 2 [T] h398 = true := rfl
private def t399 : ShortTree := (PL 8 1)
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,F] t399 = true := rfl
private def h401 : HereWit := (DF 2)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_1999 2 [T,T] h401 = true := rfl
private def h403 : HereWit := (DF 2)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_1999 2 [T,T,F] h403 = true := rfl
private def h405 : HereWit := (DF 8)
private theorem h405_ok : checkHereWit certSigmaS1Tbl st_1999 2 [T,T,F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,F,F] t406 = true := rfl
private def h408 : HereWit := (HS (SW 2303 0 1 0 0 [6,2,0,1,7,3,5,4]))
private theorem h408_ok : checkHereWit certSigmaS1Tbl st_1999 2 [T,T,F,F,T] h408 = true := rfl
private def t409 : ShortTree := (SN (some (DF 8)) (PL 8 1) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (HS (SW 2304 0 1 0 0 [6,2,0,1,7,3,5,4]))) PF (SL (DF 2)))) PF) PF)))
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,F,T,F] t409 = true := rfl
private def t410 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF)) PF) PF)
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,F,T,T] t410 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F,T] t411 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t411
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t411_ok
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T,T] t412 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t412
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t412_ok
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [T] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t395 : ShortTree := SN none t396 t397
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1999 2 T [] t395 = true := checkShortTree_node_of rfl t396_ok t397_ok
private theorem st_1999_ok : ∃ st mv, certSigmaS1Tbl.get 1999 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1999) (mv := MF 2 T (LS (SW 2302 2 0 1 0 [8,6,7,2,0,1,5,3,4])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_2000 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t414 : ShortTree := (PL 8 1)
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_2000 2 T [F] t414 = true := rfl
private def h416 : HereWit := (HD (BS 0 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_2000 2 [T] h416 = true := rfl
private def t417 : ShortTree := (PL 8 1)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_2000 2 T [T,F] t417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (HS (SW 2306 0 1 0 0 [6,2,0,1,7,3,5,4]))) (PL 8 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SL (HS (SW 2307 0 1 0 0 [6,2,0,1,7,3,5,4])))) PF) PF)) PF) PF))) PF) PF)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_2000 2 T [T,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_2000 2 T [T] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t413 : ShortTree := SN none t414 t415
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_2000 2 T [] t413 = true := checkShortTree_node_of rfl t414_ok t415_ok
private theorem st_2000_ok : ∃ st mv, certSigmaS1Tbl.get 2000 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2000) (mv := MF 2 T (LS (SW 2305 2 0 1 0 [8,6,7,2,0,1,5,3,4])) t413) rfl (checkSigmaMove_freeze_of rfl rfl t413_ok)

private def st_2001 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def lst_2001 : SState := ⟨st_2001.frags, setBit4 st_2001.lmask 2⟩
private def d419_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 6 d419_tl = true := rfl
private def d420 : DesubTree := (DL 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 5) d420 = true := rfl
private def d419_l5 : List DesubTree := d420 :: d419_tl
private theorem d419_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 5 d419_l5 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 4) d421 = true := rfl
private def d419_l4 : List DesubTree := d421 :: d419_l5
private theorem d419_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 4 d419_l4 = true := checkDesubChildren_cons_of d421_ok d419_l5_ok
private def d422 : DesubTree := (DL 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 3) d422 = true := rfl
private def d419_l3 : List DesubTree := d422 :: d419_l4
private theorem d419_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 3 d419_l3 = true := checkDesubChildren_cons_of d422_ok d419_l4_ok
private def d423 : DesubTree := (DL 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 2) d423 = true := rfl
private def d419_l2 : List DesubTree := d423 :: d419_l3
private theorem d419_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 2 d419_l2 = true := checkDesubChildren_cons_of d423_ok d419_l3_ok
private def d424 : DesubTree := (DL 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 1) d424 = true := rfl
private def d419_l1 : List DesubTree := d424 :: d419_l2
private theorem d419_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 1 d419_l1 = true := checkDesubChildren_cons_of d424_ok d419_l2_ok
private def d425 : DesubTree := (DL 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl lst_2001 (A0.setS 0 0) d425 = true := rfl
private def d419_l0 : List DesubTree := d425 :: d419_l1
private theorem d419_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2001 A0 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d425_ok d419_l1_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS1Tbl lst_2001 A0 d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private def h428 : HereWit := (DF 5)
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_2001 2 [F] h428 = true := rfl
private def h430 : HereWit := (DF 3)
private theorem h430_ok : checkHereWit certSigmaS1Tbl st_2001 2 [F,F] h430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,F,F] t431 = true := rfl
private def h433 : HereWit := (DF 5)
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_2001 2 [T,F,F] h433 = true := rfl
private def t434 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,T,F,F] t434 = true := rfl
private def h436 : HereWit := (DF 5)
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_2001 2 [T,T,F,F] h436 = true := rfl
private def h438 : HereWit := (DF 5)
private theorem h438_ok : checkHereWit certSigmaS1Tbl st_2001 2 [F,T,T,F,F] h438 = true := rfl
private def t439 : ShortTree := (PR 5 0)
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,F,T,T,F,F] t439 = true := rfl
private def h441 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h441_ok : checkHereWit certSigmaS1Tbl st_2001 2 [T,F,T,T,F,F] h441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF))) PF)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,T,F,T,T,F,F] t442 = true := rfl
private def t443 : ShortTree := PF
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,T,F,T,T,F,F] t443 = true := rfl
private def t440 : ShortTree := SN (some h441) t442 t443
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,F,T,T,F,F] t440 = true := checkShortTree_node_of h441_ok t442_ok t443_ok
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,T,T,F,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t444 : ShortTree := PF
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,T,T,F,F] t444 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t444
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,T,F,F] t435 = true := checkShortTree_node_of h436_ok t437_ok t444_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,F,F] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t445 : ShortTree := (PR 8 1)
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T,F] t445 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t445
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [F] t427 = true := checkShortTree_node_of h428_ok t429_ok t445_ok
private def t446 : ShortTree := (PR 5 0)
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [T] t446 = true := rfl
private def t426 : ShortTree := SN none t427 t446
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_2001 2 F [] t426 = true := checkShortTree_node_of rfl t427_ok t446_ok
private theorem st_2001_ok : ∃ st mv, certSigmaS1Tbl.get 2001 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2001) (mv := MF 2 F (LD d419) t426) rfl (checkSigmaMove_freeze_of rfl d419_ok t426_ok)

private def st_2002 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t448 : ShortTree := (PL 5 0)
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [F] t448 = true := rfl
private def h450 : HereWit := (DF 5)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_2002 2 [T] h450 = true := rfl
private def t451 : ShortTree := (PL 5 0)
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,F] t451 = true := rfl
private def h453 : HereWit := (DF 3)
private theorem h453_ok : checkHereWit certSigmaS1Tbl st_2002 2 [T,T] h453 = true := rfl
private def h455 : HereWit := (DF 3)
private theorem h455_ok : checkHereWit certSigmaS1Tbl st_2002 2 [T,T,F] h455 = true := rfl
private def h457 : HereWit := (DF 5)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_2002 2 [T,T,F,F] h457 = true := rfl
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,F,F] t458 = true := rfl
private def h460 : HereWit := (HS (SW 2309 0 1 0 0 [5,0,3,1,2,6,4]))
private theorem h460_ok : checkHereWit certSigmaS1Tbl st_2002 2 [T,T,F,F,T] h460 = true := rfl
private def t461 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (HS (SW 2310 0 1 0 0 [5,0,3,1,2,6,4]))) PF (SL (DF 3)))) PF) PF)))
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,F,T,F] t461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SL (DF 8))) PF) PF)) PF) PF)
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,F,T,T] t462 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,F,T] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F,T] t463 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t463
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t463_ok
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T,T] t464 = true := rfl
private def t452 : ShortTree := SN (some h453) t454 t464
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T,T] t452 = true := checkShortTree_node_of h453_ok t454_ok t464_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [T] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t447 : ShortTree := SN none t448 t449
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_2002 2 T [] t447 = true := checkShortTree_node_of rfl t448_ok t449_ok
private theorem st_2002_ok : ∃ st mv, certSigmaS1Tbl.get 2002 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2002) (mv := MF 2 T (LS (SW 2308 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t447) rfl (checkSigmaMove_freeze_of rfl rfl t447_ok)

private def st_2003 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t465 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (HS (SW 2312 0 1 0 0 [5,0,3,1,2,6,4]))) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SL (HS (SW 2313 0 1 0 0 [5,0,3,1,2,6,4])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2003 2 T [] t465 = true := rfl
private theorem st_2003_ok : ∃ st mv, certSigmaS1Tbl.get 2003 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2003) (mv := MF 2 T (LS (SW 2311 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t465) rfl (checkSigmaMove_freeze_of rfl rfl t465_ok)

private def st_2004 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t466 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 2315 0 0 0 0 [4,0,3,1,2]))) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))) PF) PF)))
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2004 1 T [] t466 = true := rfl
private theorem st_2004_ok : ∃ st mv, certSigmaS1Tbl.get 2004 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2004) (mv := MF 1 T (LS (SW 2314 1 0 0 0 [4,6,7,5,0,3,1,2])) t466) rfl (checkSigmaMove_freeze_of rfl rfl t466_ok)

theorem sigmaS1P22_ok :
    ∀ i, 1975 ≤ i → i < 2005 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1990
  · 
    by_cases h1 : i < 1982
    · 
      by_cases h2 : i < 1978
      · 
        by_cases h3 : i < 1976
        · exact (by omega : 1975 = i) ▸ st_1975_ok
        · 
          by_cases h4 : i < 1977
          · exact (by omega : 1976 = i) ▸ st_1976_ok
          · exact (by omega : 1977 = i) ▸ st_1977_ok
      · 
        by_cases h5 : i < 1980
        · 
          by_cases h6 : i < 1979
          · exact (by omega : 1978 = i) ▸ st_1978_ok
          · exact (by omega : 1979 = i) ▸ st_1979_ok
        · 
          by_cases h7 : i < 1981
          · exact (by omega : 1980 = i) ▸ st_1980_ok
          · exact (by omega : 1981 = i) ▸ st_1981_ok
    · 
      by_cases h8 : i < 1985
      · 
        by_cases h9 : i < 1983
        · exact (by omega : 1982 = i) ▸ st_1982_ok
        · 
          by_cases h10 : i < 1984
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1984; omega)
          · exact (by omega : 1984 = i) ▸ st_1984_ok
      · 
        by_cases h11 : i < 1987
        · 
          by_cases h12 : i < 1986
          · exact (by omega : 1985 = i) ▸ st_1985_ok
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1987; omega)
        · 
          by_cases h13 : i < 1988
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1988; omega)
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1990; omega)
  · 
    by_cases h14 : i < 1997
    · 
      by_cases h15 : i < 1993
      · 
        by_cases h16 : i < 1991
        · exact (by omega : 1990 = i) ▸ st_1990_ok
        · 
          by_cases h17 : i < 1992
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1992; omega)
          · exact (by omega : 1992 = i) ▸ st_1992_ok
      · 
        by_cases h18 : i < 1995
        · 
          by_cases h19 : i < 1994
          · exact (by omega : 1993 = i) ▸ st_1993_ok
          · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1995; omega)
        · 
          by_cases h20 : i < 1996
          · exact (by omega : 1995 = i) ▸ st_1995_ok
          · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1997; omega)
    · 
      by_cases h21 : i < 2001
      · 
        by_cases h22 : i < 1999
        · 
          by_cases h23 : i < 1998
          · exact (by omega : 1997 = i) ▸ st_1997_ok
          · exact (by omega : 1998 = i) ▸ st_1998_ok
        · 
          by_cases h24 : i < 2000
          · exact (by omega : 1999 = i) ▸ st_1999_ok
          · exact (by omega : 2000 = i) ▸ st_2000_ok
      · 
        by_cases h25 : i < 2003
        · 
          by_cases h26 : i < 2002
          · exact (by omega : 2001 = i) ▸ st_2001_ok
          · exact (by omega : 2002 = i) ▸ st_2002_ok
        · 
          by_cases h27 : i < 2004
          · exact (by omega : 2003 = i) ▸ st_2003_ok
          · exact (by omega : 2004 = i) ▸ st_2004_ok

end SigmaS1P22

end XYXAvoid
