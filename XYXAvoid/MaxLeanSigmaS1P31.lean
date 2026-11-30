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
# Pure-Kernel `W_sigma` Verification Part 31 for `S1` (states 2140..2185)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P31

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

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 2645 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 4 1)) (PL 4 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2140 sl0 = true := rfl

private def st_2141 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def h2 : HereWit := (DF 8)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2141 2 [F] h2 = true := rfl
private def h4 : HereWit := (DF 8)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_2141 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 8)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_2141 2 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (DF 8)) PF))) PF) PF))) PF)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [F,T,F,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2647 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2648 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [T,T,F,F] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PR 8 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [T,F] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PR 8 0)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2141 2 F [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_2141_ok : ∃ st mv, certSigmaS1Tbl.get 2141 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2141) (mv := MF 2 F (LS (SW 2646 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2142 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def h14 : HereWit := (DF 5)
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_2142 1 [F] h14 = true := rfl
private def h16 : HereWit := (DF 5)
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_2142 1 [F,F] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [F,F,F] t17 = true := rfl
private def h19 : HereWit := (DF 5)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_2142 1 [T,F,F] h19 = true := rfl
private def t20 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [F,T,F,F] t20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 2650 0 0 0 0 [0,1,4,2,3]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [T,T,F,F] t21 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [T,F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [F,F] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t22 : ShortTree := (PR 5 0)
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [T,F] t22 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t22
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [F] t13 = true := checkShortTree_node_of h14_ok t15_ok t22_ok
private def t23 : ShortTree := (PR 5 0)
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [T] t23 = true := rfl
private def t12 : ShortTree := SN none t13 t23
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_2142 1 F [] t12 = true := checkShortTree_node_of rfl t13_ok t23_ok
private theorem st_2142_ok : ∃ st mv, certSigmaS1Tbl.get 2142 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2142) (mv := MF 1 F (LS (SW 2649 0 1 0 0 [0,1,2,3,4,5,6])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_2143 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 3)
private def t24 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2652 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) (PR 8 0))) PF) (PR 3 2))) (PR 8 0))
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2143 2 F [] t24 = true := rfl
private theorem st_2143_ok : ∃ st mv, certSigmaS1Tbl.get 2143 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2143) (mv := MF 2 F (LS (SW 2651 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def sl1 : List SigmaMove := [
  (MF 1 F (LS (SW 2653 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2144 sl1 = true := rfl

private def st_2145 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 3)
private def h27 : HereWit := (DF 8)
private theorem h27_ok : checkHereWit certSigmaS1Tbl st_2145 2 [F] h27 = true := rfl
private def h29 : HereWit := (DF 8)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_2145 2 [F,F] h29 = true := rfl
private def t30 : ShortTree := PF
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [F,F,F] t30 = true := rfl
private def h32 : HereWit := (DF 8)
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_2145 2 [T,F,F] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (HS (SW 2655 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) PF) PF))) PF)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [F,T,F,F] t33 = true := rfl
private def t34 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2656 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2657 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [T,T,F,F] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [T,F,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [F,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t35 : ShortTree := (PR 8 0)
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [T,F] t35 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t35
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [F] t26 = true := checkShortTree_node_of h27_ok t28_ok t35_ok
private def t36 : ShortTree := (PR 8 0)
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [T] t36 = true := rfl
private def t25 : ShortTree := SN none t26 t36
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_2145 2 F [] t25 = true := checkShortTree_node_of rfl t26_ok t36_ok
private theorem st_2145_ok : ∃ st mv, certSigmaS1Tbl.get 2145 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2145) (mv := MF 2 F (LS (SW 2654 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t25) rfl (checkSigmaMove_freeze_of rfl rfl t25_ok)

private def st_2146 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def h39 : HereWit := (DF 8)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_2146 2 [F] h39 = true := rfl
private def h41 : HereWit := (DF 8)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_2146 2 [F,F] h41 = true := rfl
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [F,F,F] t42 = true := rfl
private def h44 : HereWit := (DF 8)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_2146 2 [T,F,F] h44 = true := rfl
private def t45 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2659 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (HS (SW 2660 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) PF) PF))) PF)
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [F,T,F,F] t45 = true := rfl
private def t46 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2661 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [T,T,F,F] t46 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [T,F,F] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [F,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t47 : ShortTree := (PR 8 0)
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [T,F] t47 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t47
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [F] t38 = true := checkShortTree_node_of h39_ok t40_ok t47_ok
private def t48 : ShortTree := (PR 8 0)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [T] t48 = true := rfl
private def t37 : ShortTree := SN none t38 t48
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2146 2 F [] t37 = true := checkShortTree_node_of rfl t38_ok t48_ok
private theorem st_2146_ok : ∃ st mv, certSigmaS1Tbl.get 2146 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2146) (mv := MF 2 F (LS (SW 2658 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def st_2147 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def t49 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2663 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2147 2 F [] t49 = true := rfl
private theorem st_2147_ok : ∃ st mv, certSigmaS1Tbl.get 2147 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2147) (mv := MF 2 F (LS (SW 2662 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t49) rfl (checkSigmaMove_freeze_of rfl rfl t49_ok)

private def st_2148 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 15)
private def d50_tl : List DesubTree := []
private theorem d50_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 11 d50_tl = true := rfl
private def d51_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d51_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 10) 1 F 2 d51_tl = true := rfl
private def d52_tl : List DesubTree := []
private theorem d52_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 11 d52_tl = true := rfl
private def d53_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d53_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d53_tl = true := rfl
private def d54_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d54_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 9 d54_tl = true := rfl
private def d55 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 8) d55 = true := rfl
private def d54_l8 : List DesubTree := d55 :: d54_tl
private theorem d54_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 8 d54_l8 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DG 0 0)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 7) d56 = true := rfl
private def d54_l7 : List DesubTree := d56 :: d54_l8
private theorem d54_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 7 d54_l7 = true := checkDesubChildren_cons_of d56_ok d54_l8_ok
private def d57 : DesubTree := (DG 0 0)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 6) d57 = true := rfl
private def d54_l6 : List DesubTree := d57 :: d54_l7
private theorem d54_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 6 d54_l6 = true := checkDesubChildren_cons_of d57_ok d54_l7_ok
private def d58 : DesubTree := (DG 0 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 5) d58 = true := rfl
private def d54_l5 : List DesubTree := d58 :: d54_l6
private theorem d54_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 5 d54_l5 = true := checkDesubChildren_cons_of d58_ok d54_l6_ok
private def d59 : DesubTree := (DG 0 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 4) d59 = true := rfl
private def d54_l4 : List DesubTree := d59 :: d54_l5
private theorem d54_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 4 d54_l4 = true := checkDesubChildren_cons_of d59_ok d54_l5_ok
private def d60 : DesubTree := (DG 0 0)
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 3) d60 = true := rfl
private def d54_l3 : List DesubTree := d60 :: d54_l4
private theorem d54_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 3 d54_l3 = true := checkDesubChildren_cons_of d60_ok d54_l4_ok
private def d61 : DesubTree := (DG 0 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 2) d61 = true := rfl
private def d54_l2 : List DesubTree := d61 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 2 d54_l2 = true := checkDesubChildren_cons_of d61_ok d54_l3_ok
private def d62 : DesubTree := (DG 0 0)
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 1) d62 = true := rfl
private def d54_l1 : List DesubTree := d62 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 1 d54_l1 = true := checkDesubChildren_cons_of d62_ok d54_l2_ok
private def d63 : DesubTree := (DG 0 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 0) d63 = true := rfl
private def d54_l0 : List DesubTree := d63 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 0 d54_l0 = true := checkDesubChildren_cons_of d63_ok d54_l1_ok
private def d54 : DesubTree := BS 1 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d54 = true := checkDesubTree_branchS_of rfl d54_l0_ok
private def d53_l1 : List DesubTree := d54 :: d53_tl
private theorem d53_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d53_l1 = true := checkDesubChildren_cons_of d54_ok d53_tl_ok
private def d64 : DesubTree := (DG 1 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d64 = true := rfl
private def d53_l0 : List DesubTree := d64 :: d53_l1
private theorem d53_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d53_l0 = true := checkDesubChildren_cons_of d64_ok d53_l1_ok
private def d53 : DesubTree := BP 0 d53_l0
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 10) d53 = true := checkDesubTree_branchP_of rfl d53_l0_ok
private def d52_l10 : List DesubTree := d53 :: d52_tl
private theorem d52_l10_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 10 d52_l10 = true := checkDesubChildren_cons_of d53_ok d52_tl_ok
private def d65 : DesubTree := (DG 4 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 9) d65 = true := rfl
private def d52_l9 : List DesubTree := d65 :: d52_l10
private theorem d52_l9_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 9 d52_l9 = true := checkDesubChildren_cons_of d65_ok d52_l10_ok
private def d66_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d66_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d66_tl = true := rfl
private def d67_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 9 d67_tl = true := rfl
private def d68 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 8) d68 = true := rfl
private def d67_l8 : List DesubTree := d68 :: d67_tl
private theorem d67_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 8 d67_l8 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (DG 0 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 7) d69 = true := rfl
private def d67_l7 : List DesubTree := d69 :: d67_l8
private theorem d67_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 7 d67_l7 = true := checkDesubChildren_cons_of d69_ok d67_l8_ok
private def d70 : DesubTree := (DG 0 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 6) d70 = true := rfl
private def d67_l6 : List DesubTree := d70 :: d67_l7
private theorem d67_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 6 d67_l6 = true := checkDesubChildren_cons_of d70_ok d67_l7_ok
private def d71 : DesubTree := (DG 0 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 5) d71 = true := rfl
private def d67_l5 : List DesubTree := d71 :: d67_l6
private theorem d67_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 5 d67_l5 = true := checkDesubChildren_cons_of d71_ok d67_l6_ok
private def d72 : DesubTree := (DG 0 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 4) d72 = true := rfl
private def d67_l4 : List DesubTree := d72 :: d67_l5
private theorem d67_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 4 d67_l4 = true := checkDesubChildren_cons_of d72_ok d67_l5_ok
private def d73 : DesubTree := (DG 0 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 3) d73 = true := rfl
private def d67_l3 : List DesubTree := d73 :: d67_l4
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 3 d67_l3 = true := checkDesubChildren_cons_of d73_ok d67_l4_ok
private def d74 : DesubTree := (DG 0 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 2) d74 = true := rfl
private def d67_l2 : List DesubTree := d74 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 2 d67_l2 = true := checkDesubChildren_cons_of d74_ok d67_l3_ok
private def d75 : DesubTree := (DG 0 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 1) d75 = true := rfl
private def d67_l1 : List DesubTree := d75 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 1 d67_l1 = true := checkDesubChildren_cons_of d75_ok d67_l2_ok
private def d76 : DesubTree := (DG 0 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 0) d76 = true := rfl
private def d67_l0 : List DesubTree := d76 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 0 d67_l0 = true := checkDesubChildren_cons_of d76_ok d67_l1_ok
private def d67 : DesubTree := BS 1 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d67 = true := checkDesubTree_branchS_of rfl d67_l0_ok
private def d66_l1 : List DesubTree := d67 :: d66_tl
private theorem d66_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d66_l1 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d77 : DesubTree := (DG 1 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d77 = true := rfl
private def d66_l0 : List DesubTree := d77 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d66_l0 = true := checkDesubChildren_cons_of d77_ok d66_l1_ok
private def d66 : DesubTree := BP 0 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 8) d66 = true := checkDesubTree_branchP_of rfl d66_l0_ok
private def d52_l8 : List DesubTree := d66 :: d52_l9
private theorem d52_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 8 d52_l8 = true := checkDesubChildren_cons_of d66_ok d52_l9_ok
private def d78 : DesubTree := (DG 4 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 7) d78 = true := rfl
private def d52_l7 : List DesubTree := d78 :: d52_l8
private theorem d52_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 7 d52_l7 = true := checkDesubChildren_cons_of d78_ok d52_l8_ok
private def d79 : DesubTree := (DG 4 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 6) d79 = true := rfl
private def d52_l6 : List DesubTree := d79 :: d52_l7
private theorem d52_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 6 d52_l6 = true := checkDesubChildren_cons_of d79_ok d52_l7_ok
private def d80 : DesubTree := (DG 4 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 5) d80 = true := rfl
private def d52_l5 : List DesubTree := d80 :: d52_l6
private theorem d52_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 5 d52_l5 = true := checkDesubChildren_cons_of d80_ok d52_l6_ok
private def d81 : DesubTree := (DG 4 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 4) d81 = true := rfl
private def d52_l4 : List DesubTree := d81 :: d52_l5
private theorem d52_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 4 d52_l4 = true := checkDesubChildren_cons_of d81_ok d52_l5_ok
private def d82 : DesubTree := (DG 4 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 3) d82 = true := rfl
private def d52_l3 : List DesubTree := d82 :: d52_l4
private theorem d52_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 3 d52_l3 = true := checkDesubChildren_cons_of d82_ok d52_l4_ok
private def d83 : DesubTree := (DG 4 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 2) d83 = true := rfl
private def d52_l2 : List DesubTree := d83 :: d52_l3
private theorem d52_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 2 d52_l2 = true := checkDesubChildren_cons_of d83_ok d52_l3_ok
private def d84 : DesubTree := (DG 4 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 1) d84 = true := rfl
private def d52_l1 : List DesubTree := d84 :: d52_l2
private theorem d52_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 1 d52_l1 = true := checkDesubChildren_cons_of d84_ok d52_l2_ok
private def d85 : DesubTree := (DG 4 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 10).setP 1 1).setS 2 0) d85 = true := rfl
private def d52_l0 : List DesubTree := d85 :: d52_l1
private theorem d52_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) 2 T 0 d52_l0 = true := checkDesubChildren_cons_of d85_ok d52_l1_ok
private def d52 : DesubTree := BS 2 d52_l0
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 1) d52 = true := checkDesubTree_branchS_of rfl d52_l0_ok
private def d51_l1 : List DesubTree := d52 :: d51_tl
private theorem d51_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 10) 1 F 1 d51_l1 = true := checkDesubChildren_cons_of d52_ok d51_tl_ok
private def d86 : DesubTree := (DG 0 1)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 10).setP 1 0) d86 = true := rfl
private def d51_l0 : List DesubTree := d86 :: d51_l1
private theorem d51_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 10) 1 F 0 d51_l0 = true := checkDesubChildren_cons_of d86_ok d51_l1_ok
private def d51 : DesubTree := BP 1 d51_l0
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 10) d51 = true := checkDesubTree_branchP_of rfl d51_l0_ok
private def d50_l10 : List DesubTree := d51 :: d50_tl
private theorem d50_l10_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 10 d50_l10 = true := checkDesubChildren_cons_of d51_ok d50_tl_ok
private def d87_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 9) 1 F 4 d87_tl = true := rfl
private def d88_tl : List DesubTree := [(DG 4 0)]
private theorem d88_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 10 d88_tl = true := rfl
private def d89_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d89_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 4 d89_tl = true := rfl
private def d90_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]
private theorem d90_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 3) 1 T 0 d90_tl = true := rfl
private def d90 : DesubTree := BS 1 d90_tl
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 3) d90 = true := checkDesubTree_branchS_of rfl d90_tl_ok
private def d89_l3 : List DesubTree := d90 :: d89_tl
private theorem d89_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 3 d89_l3 = true := checkDesubChildren_cons_of d90_ok d89_tl_ok
private def d91 : DesubTree := (DG 1 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 2) d91 = true := rfl
private def d89_l2 : List DesubTree := d91 :: d89_l3
private theorem d89_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 2 d89_l2 = true := checkDesubChildren_cons_of d91_ok d89_l3_ok
private def d92 : DesubTree := (DG 1 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 1) d92 = true := rfl
private def d89_l1 : List DesubTree := d92 :: d89_l2
private theorem d89_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 1 d89_l1 = true := checkDesubChildren_cons_of d92_ok d89_l2_ok
private def d93 : DesubTree := (DG 1 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 0) d93 = true := rfl
private def d89_l0 : List DesubTree := d93 :: d89_l1
private theorem d89_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 0 d89_l0 = true := checkDesubChildren_cons_of d93_ok d89_l1_ok
private def d89 : DesubTree := BP 0 d89_l0
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 9) d89 = true := checkDesubTree_branchP_of rfl d89_l0_ok
private def d88_l9 : List DesubTree := d89 :: d88_tl
private theorem d88_l9_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 9 d88_l9 = true := checkDesubChildren_cons_of d89_ok d88_tl_ok
private def d94 : DesubTree := (DG 4 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 8) d94 = true := rfl
private def d88_l8 : List DesubTree := d94 :: d88_l9
private theorem d88_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 8 d88_l8 = true := checkDesubChildren_cons_of d94_ok d88_l9_ok
private def d95 : DesubTree := (DG 4 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 7) d95 = true := rfl
private def d88_l7 : List DesubTree := d95 :: d88_l8
private theorem d88_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 7 d88_l7 = true := checkDesubChildren_cons_of d95_ok d88_l8_ok
private def d96 : DesubTree := (DG 4 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 6) d96 = true := rfl
private def d88_l6 : List DesubTree := d96 :: d88_l7
private theorem d88_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 6 d88_l6 = true := checkDesubChildren_cons_of d96_ok d88_l7_ok
private def d97 : DesubTree := (DG 4 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 5) d97 = true := rfl
private def d88_l5 : List DesubTree := d97 :: d88_l6
private theorem d88_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 5 d88_l5 = true := checkDesubChildren_cons_of d97_ok d88_l6_ok
private def d98 : DesubTree := (DG 4 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 4) d98 = true := rfl
private def d88_l4 : List DesubTree := d98 :: d88_l5
private theorem d88_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 4 d88_l4 = true := checkDesubChildren_cons_of d98_ok d88_l5_ok
private def d99 : DesubTree := (DG 4 0)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 3) d99 = true := rfl
private def d88_l3 : List DesubTree := d99 :: d88_l4
private theorem d88_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 3 d88_l3 = true := checkDesubChildren_cons_of d99_ok d88_l4_ok
private def d100 : DesubTree := (DG 4 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 2) d100 = true := rfl
private def d88_l2 : List DesubTree := d100 :: d88_l3
private theorem d88_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 2 d88_l2 = true := checkDesubChildren_cons_of d100_ok d88_l3_ok
private def d101 : DesubTree := (DG 4 0)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 1) d101 = true := rfl
private def d88_l1 : List DesubTree := d101 :: d88_l2
private theorem d88_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 1 d88_l1 = true := checkDesubChildren_cons_of d101_ok d88_l2_ok
private def d102 : DesubTree := (DG 4 0)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 9).setP 1 3).setS 2 0) d102 = true := rfl
private def d88_l0 : List DesubTree := d102 :: d88_l1
private theorem d88_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) 2 T 0 d88_l0 = true := checkDesubChildren_cons_of d102_ok d88_l1_ok
private def d88 : DesubTree := BS 2 d88_l0
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 3) d88 = true := checkDesubTree_branchS_of rfl d88_l0_ok
private def d87_l3 : List DesubTree := d88 :: d87_tl
private theorem d87_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 9) 1 F 3 d87_l3 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d103 : DesubTree := (DG 0 1)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 2) d103 = true := rfl
private def d87_l2 : List DesubTree := d103 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 9) 1 F 2 d87_l2 = true := checkDesubChildren_cons_of d103_ok d87_l3_ok
private def d104 : DesubTree := (DG 0 1)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 1) d104 = true := rfl
private def d87_l1 : List DesubTree := d104 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 9) 1 F 1 d87_l1 = true := checkDesubChildren_cons_of d104_ok d87_l2_ok
private def d105 : DesubTree := (DG 0 1)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 9).setP 1 0) d105 = true := rfl
private def d87_l0 : List DesubTree := d105 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 9) 1 F 0 d87_l0 = true := checkDesubChildren_cons_of d105_ok d87_l1_ok
private def d87 : DesubTree := BP 1 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 9) d87 = true := checkDesubTree_branchP_of rfl d87_l0_ok
private def d50_l9 : List DesubTree := d87 :: d50_l10
private theorem d50_l9_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 9 d50_l9 = true := checkDesubChildren_cons_of d87_ok d50_l10_ok
private def d106_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d106_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 8) 1 F 2 d106_tl = true := rfl
private def d107_tl : List DesubTree := []
private theorem d107_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 11 d107_tl = true := rfl
private def d108_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d108_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d108_tl = true := rfl
private def d109_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d109_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 9 d109_tl = true := rfl
private def d110 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 8) d110 = true := rfl
private def d109_l8 : List DesubTree := d110 :: d109_tl
private theorem d109_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 8 d109_l8 = true := checkDesubChildren_cons_of d110_ok d109_tl_ok
private def d111 : DesubTree := (DG 0 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 7) d111 = true := rfl
private def d109_l7 : List DesubTree := d111 :: d109_l8
private theorem d109_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 7 d109_l7 = true := checkDesubChildren_cons_of d111_ok d109_l8_ok
private def d112 : DesubTree := (DG 0 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 6) d112 = true := rfl
private def d109_l6 : List DesubTree := d112 :: d109_l7
private theorem d109_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 6 d109_l6 = true := checkDesubChildren_cons_of d112_ok d109_l7_ok
private def d113 : DesubTree := (DG 0 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 5) d113 = true := rfl
private def d109_l5 : List DesubTree := d113 :: d109_l6
private theorem d109_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 5 d109_l5 = true := checkDesubChildren_cons_of d113_ok d109_l6_ok
private def d114 : DesubTree := (DG 0 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 4) d114 = true := rfl
private def d109_l4 : List DesubTree := d114 :: d109_l5
private theorem d109_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 4 d109_l4 = true := checkDesubChildren_cons_of d114_ok d109_l5_ok
private def d115 : DesubTree := (DG 0 0)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 3) d115 = true := rfl
private def d109_l3 : List DesubTree := d115 :: d109_l4
private theorem d109_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 3 d109_l3 = true := checkDesubChildren_cons_of d115_ok d109_l4_ok
private def d116 : DesubTree := (DG 0 0)
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 2) d116 = true := rfl
private def d109_l2 : List DesubTree := d116 :: d109_l3
private theorem d109_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 2 d109_l2 = true := checkDesubChildren_cons_of d116_ok d109_l3_ok
private def d117 : DesubTree := (DG 0 0)
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 1) d117 = true := rfl
private def d109_l1 : List DesubTree := d117 :: d109_l2
private theorem d109_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 1 d109_l1 = true := checkDesubChildren_cons_of d117_ok d109_l2_ok
private def d118 : DesubTree := (DG 0 0)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 0) d118 = true := rfl
private def d109_l0 : List DesubTree := d118 :: d109_l1
private theorem d109_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 0 d109_l0 = true := checkDesubChildren_cons_of d118_ok d109_l1_ok
private def d109 : DesubTree := BS 1 d109_l0
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d109 = true := checkDesubTree_branchS_of rfl d109_l0_ok
private def d108_l1 : List DesubTree := d109 :: d108_tl
private theorem d108_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d108_l1 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d119 : DesubTree := (DG 1 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d119 = true := rfl
private def d108_l0 : List DesubTree := d119 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d108_l0 = true := checkDesubChildren_cons_of d119_ok d108_l1_ok
private def d108 : DesubTree := BP 0 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 10) d108 = true := checkDesubTree_branchP_of rfl d108_l0_ok
private def d107_l10 : List DesubTree := d108 :: d107_tl
private theorem d107_l10_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 10 d107_l10 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d120 : DesubTree := (DG 4 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 9) d120 = true := rfl
private def d107_l9 : List DesubTree := d120 :: d107_l10
private theorem d107_l9_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 9 d107_l9 = true := checkDesubChildren_cons_of d120_ok d107_l10_ok
private def d121_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d121_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d121_tl = true := rfl
private def d122_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d122_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 9 d122_tl = true := rfl
private def d123 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 8) d123 = true := rfl
private def d122_l8 : List DesubTree := d123 :: d122_tl
private theorem d122_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 8 d122_l8 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d124 : DesubTree := (DG 0 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 7) d124 = true := rfl
private def d122_l7 : List DesubTree := d124 :: d122_l8
private theorem d122_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 7 d122_l7 = true := checkDesubChildren_cons_of d124_ok d122_l8_ok
private def d125 : DesubTree := (DG 0 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 6) d125 = true := rfl
private def d122_l6 : List DesubTree := d125 :: d122_l7
private theorem d122_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 6 d122_l6 = true := checkDesubChildren_cons_of d125_ok d122_l7_ok
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 5) d126 = true := rfl
private def d122_l5 : List DesubTree := d126 :: d122_l6
private theorem d122_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 5 d122_l5 = true := checkDesubChildren_cons_of d126_ok d122_l6_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 4) d127 = true := rfl
private def d122_l4 : List DesubTree := d127 :: d122_l5
private theorem d122_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 4 d122_l4 = true := checkDesubChildren_cons_of d127_ok d122_l5_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 3) d128 = true := rfl
private def d122_l3 : List DesubTree := d128 :: d122_l4
private theorem d122_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 3 d122_l3 = true := checkDesubChildren_cons_of d128_ok d122_l4_ok
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 2) d129 = true := rfl
private def d122_l2 : List DesubTree := d129 :: d122_l3
private theorem d122_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 2 d122_l2 = true := checkDesubChildren_cons_of d129_ok d122_l3_ok
private def d130 : DesubTree := (DG 0 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 1) d130 = true := rfl
private def d122_l1 : List DesubTree := d130 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 1 d122_l1 = true := checkDesubChildren_cons_of d130_ok d122_l2_ok
private def d131 : DesubTree := (DG 0 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 0) d131 = true := rfl
private def d122_l0 : List DesubTree := d131 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 0 d122_l0 = true := checkDesubChildren_cons_of d131_ok d122_l1_ok
private def d122 : DesubTree := BS 1 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d122 = true := checkDesubTree_branchS_of rfl d122_l0_ok
private def d121_l1 : List DesubTree := d122 :: d121_tl
private theorem d121_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d121_l1 = true := checkDesubChildren_cons_of d122_ok d121_tl_ok
private def d132 : DesubTree := (DG 1 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d132 = true := rfl
private def d121_l0 : List DesubTree := d132 :: d121_l1
private theorem d121_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d121_l0 = true := checkDesubChildren_cons_of d132_ok d121_l1_ok
private def d121 : DesubTree := BP 0 d121_l0
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 8) d121 = true := checkDesubTree_branchP_of rfl d121_l0_ok
private def d107_l8 : List DesubTree := d121 :: d107_l9
private theorem d107_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 8 d107_l8 = true := checkDesubChildren_cons_of d121_ok d107_l9_ok
private def d133 : DesubTree := (DG 4 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 7) d133 = true := rfl
private def d107_l7 : List DesubTree := d133 :: d107_l8
private theorem d107_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 7 d107_l7 = true := checkDesubChildren_cons_of d133_ok d107_l8_ok
private def d134 : DesubTree := (DG 4 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 6) d134 = true := rfl
private def d107_l6 : List DesubTree := d134 :: d107_l7
private theorem d107_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 6 d107_l6 = true := checkDesubChildren_cons_of d134_ok d107_l7_ok
private def d135 : DesubTree := (DG 4 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 5) d135 = true := rfl
private def d107_l5 : List DesubTree := d135 :: d107_l6
private theorem d107_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 5 d107_l5 = true := checkDesubChildren_cons_of d135_ok d107_l6_ok
private def d136 : DesubTree := (DG 4 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 4) d136 = true := rfl
private def d107_l4 : List DesubTree := d136 :: d107_l5
private theorem d107_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 4 d107_l4 = true := checkDesubChildren_cons_of d136_ok d107_l5_ok
private def d137 : DesubTree := (DG 4 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 3) d137 = true := rfl
private def d107_l3 : List DesubTree := d137 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 3 d107_l3 = true := checkDesubChildren_cons_of d137_ok d107_l4_ok
private def d138 : DesubTree := (DG 4 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 2) d138 = true := rfl
private def d107_l2 : List DesubTree := d138 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 2 d107_l2 = true := checkDesubChildren_cons_of d138_ok d107_l3_ok
private def d139 : DesubTree := (DG 4 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 1) d139 = true := rfl
private def d107_l1 : List DesubTree := d139 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 1 d107_l1 = true := checkDesubChildren_cons_of d139_ok d107_l2_ok
private def d140 : DesubTree := (DG 4 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 8).setP 1 1).setS 2 0) d140 = true := rfl
private def d107_l0 : List DesubTree := d140 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) 2 T 0 d107_l0 = true := checkDesubChildren_cons_of d140_ok d107_l1_ok
private def d107 : DesubTree := BS 2 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 1) d107 = true := checkDesubTree_branchS_of rfl d107_l0_ok
private def d106_l1 : List DesubTree := d107 :: d106_tl
private theorem d106_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 8) 1 F 1 d106_l1 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d141 : DesubTree := (DG 0 1)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 8).setP 1 0) d141 = true := rfl
private def d106_l0 : List DesubTree := d141 :: d106_l1
private theorem d106_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 8) 1 F 0 d106_l0 = true := checkDesubChildren_cons_of d141_ok d106_l1_ok
private def d106 : DesubTree := BP 1 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 8) d106 = true := checkDesubTree_branchP_of rfl d106_l0_ok
private def d50_l8 : List DesubTree := d106 :: d50_l9
private theorem d50_l8_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 8 d50_l8 = true := checkDesubChildren_cons_of d106_ok d50_l9_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 7) d142 = true := rfl
private def d50_l7 : List DesubTree := d142 :: d50_l8
private theorem d50_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 7 d50_l7 = true := checkDesubChildren_cons_of d142_ok d50_l8_ok
private def d143_tl : List DesubTree := [(DG 0 1)]
private theorem d143_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 8 d143_tl = true := rfl
private def d144_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 7 d144_tl = true := rfl
private def d145_tl : List DesubTree := [(DG 1 0)]
private theorem d145_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 8 d145_tl = true := rfl
private def d146_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 7) 1 T 0 d146_tl = true := rfl
private def d146 : DesubTree := BS 1 d146_tl
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 7) d146 = true := checkDesubTree_branchS_of rfl d146_tl_ok
private def d145_l7 : List DesubTree := d146 :: d145_tl
private theorem d145_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 7 d145_l7 = true := checkDesubChildren_cons_of d146_ok d145_tl_ok
private def d147 : DesubTree := (DG 1 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 6) d147 = true := rfl
private def d145_l6 : List DesubTree := d147 :: d145_l7
private theorem d145_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 6 d145_l6 = true := checkDesubChildren_cons_of d147_ok d145_l7_ok
private def d148 : DesubTree := (DG 1 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 5) d148 = true := rfl
private def d145_l5 : List DesubTree := d148 :: d145_l6
private theorem d145_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 5 d145_l5 = true := checkDesubChildren_cons_of d148_ok d145_l6_ok
private def d149 : DesubTree := (DG 1 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 4) d149 = true := rfl
private def d145_l4 : List DesubTree := d149 :: d145_l5
private theorem d145_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 4 d145_l4 = true := checkDesubChildren_cons_of d149_ok d145_l5_ok
private def d150 : DesubTree := (DG 1 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 3) d150 = true := rfl
private def d145_l3 : List DesubTree := d150 :: d145_l4
private theorem d145_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 3 d145_l3 = true := checkDesubChildren_cons_of d150_ok d145_l4_ok
private def d151 : DesubTree := (DG 1 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 2) d151 = true := rfl
private def d145_l2 : List DesubTree := d151 :: d145_l3
private theorem d145_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 2 d145_l2 = true := checkDesubChildren_cons_of d151_ok d145_l3_ok
private def d152 : DesubTree := (DG 1 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 1) d152 = true := rfl
private def d145_l1 : List DesubTree := d152 :: d145_l2
private theorem d145_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 1 d145_l1 = true := checkDesubChildren_cons_of d152_ok d145_l2_ok
private def d153 : DesubTree := (DG 1 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 0) d153 = true := rfl
private def d145_l0 : List DesubTree := d153 :: d145_l1
private theorem d145_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 0 d145_l0 = true := checkDesubChildren_cons_of d153_ok d145_l1_ok
private def d145 : DesubTree := BP 0 d145_l0
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 6) d145 = true := checkDesubTree_branchP_of rfl d145_l0_ok
private def d144_l6 : List DesubTree := d145 :: d144_tl
private theorem d144_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 6 d144_l6 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d154 : DesubTree := (DG 4 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 5) d154 = true := rfl
private def d144_l5 : List DesubTree := d154 :: d144_l6
private theorem d144_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 5 d144_l5 = true := checkDesubChildren_cons_of d154_ok d144_l6_ok
private def d155 : DesubTree := (DG 4 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 4) d155 = true := rfl
private def d144_l4 : List DesubTree := d155 :: d144_l5
private theorem d144_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 4 d144_l4 = true := checkDesubChildren_cons_of d155_ok d144_l5_ok
private def d156 : DesubTree := (DG 4 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 3) d156 = true := rfl
private def d144_l3 : List DesubTree := d156 :: d144_l4
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 3 d144_l3 = true := checkDesubChildren_cons_of d156_ok d144_l4_ok
private def d157 : DesubTree := (DG 4 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 2) d157 = true := rfl
private def d144_l2 : List DesubTree := d157 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 2 d144_l2 = true := checkDesubChildren_cons_of d157_ok d144_l3_ok
private def d158 : DesubTree := (DG 4 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 1) d158 = true := rfl
private def d144_l1 : List DesubTree := d158 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 1 d144_l1 = true := checkDesubChildren_cons_of d158_ok d144_l2_ok
private def d159 : DesubTree := (DG 4 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 6).setP 1 7).setS 2 0) d159 = true := rfl
private def d144_l0 : List DesubTree := d159 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) 2 T 0 d144_l0 = true := checkDesubChildren_cons_of d159_ok d144_l1_ok
private def d144 : DesubTree := BS 2 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 7) d144 = true := checkDesubTree_branchS_of rfl d144_l0_ok
private def d143_l7 : List DesubTree := d144 :: d143_tl
private theorem d143_l7_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 7 d143_l7 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d160 : DesubTree := (DG 0 1)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 6) d160 = true := rfl
private def d143_l6 : List DesubTree := d160 :: d143_l7
private theorem d143_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 6 d143_l6 = true := checkDesubChildren_cons_of d160_ok d143_l7_ok
private def d161 : DesubTree := (DG 0 1)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 5) d161 = true := rfl
private def d143_l5 : List DesubTree := d161 :: d143_l6
private theorem d143_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 5 d143_l5 = true := checkDesubChildren_cons_of d161_ok d143_l6_ok
private def d162 : DesubTree := (DG 0 1)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 4) d162 = true := rfl
private def d143_l4 : List DesubTree := d162 :: d143_l5
private theorem d143_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 4 d143_l4 = true := checkDesubChildren_cons_of d162_ok d143_l5_ok
private def d163 : DesubTree := (DG 0 1)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 3) d163 = true := rfl
private def d143_l3 : List DesubTree := d163 :: d143_l4
private theorem d143_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 3 d143_l3 = true := checkDesubChildren_cons_of d163_ok d143_l4_ok
private def d164 : DesubTree := (DG 0 1)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 2) d164 = true := rfl
private def d143_l2 : List DesubTree := d164 :: d143_l3
private theorem d143_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 2 d143_l2 = true := checkDesubChildren_cons_of d164_ok d143_l3_ok
private def d165 : DesubTree := (DG 0 1)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 1) d165 = true := rfl
private def d143_l1 : List DesubTree := d165 :: d143_l2
private theorem d143_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 1 d143_l1 = true := checkDesubChildren_cons_of d165_ok d143_l2_ok
private def d166 : DesubTree := (DG 0 1)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 6).setP 1 0) d166 = true := rfl
private def d143_l0 : List DesubTree := d166 :: d143_l1
private theorem d143_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 6) 1 F 0 d143_l0 = true := checkDesubChildren_cons_of d166_ok d143_l1_ok
private def d143 : DesubTree := BP 1 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 6) d143 = true := checkDesubTree_branchP_of rfl d143_l0_ok
private def d50_l6 : List DesubTree := d143 :: d50_l7
private theorem d50_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 6 d50_l6 = true := checkDesubChildren_cons_of d143_ok d50_l7_ok
private def d167_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 5) 1 F 1 d167_tl = true := rfl
private def d168_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 6 d168_tl = true := rfl
private def d169_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d169_tl = true := rfl
private def d170_tl : List DesubTree := [(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 5 d170_tl = true := rfl
private def d171 : DesubTree := (DG 0 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 4) d171 = true := rfl
private def d170_l4 : List DesubTree := d171 :: d170_tl
private theorem d170_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 4 d170_l4 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d172 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 3) d172 = true := rfl
private def d170_l3 : List DesubTree := d172 :: d170_l4
private theorem d170_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 3 d170_l3 = true := checkDesubChildren_cons_of d172_ok d170_l4_ok
private def d173 : DesubTree := (DG 0 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 2) d173 = true := rfl
private def d170_l2 : List DesubTree := d173 :: d170_l3
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 2 d170_l2 = true := checkDesubChildren_cons_of d173_ok d170_l3_ok
private def d174 : DesubTree := (DG 0 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 1) d174 = true := rfl
private def d170_l1 : List DesubTree := d174 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 1 d170_l1 = true := checkDesubChildren_cons_of d174_ok d170_l2_ok
private def d175 : DesubTree := (DG 0 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 0) d175 = true := rfl
private def d170_l0 : List DesubTree := d175 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 0 d170_l0 = true := checkDesubChildren_cons_of d175_ok d170_l1_ok
private def d170 : DesubTree := BS 1 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d170 = true := checkDesubTree_branchS_of rfl d170_l0_ok
private def d169_l0 : List DesubTree := d170 :: d169_tl
private theorem d169_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d169_l0 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d169 : DesubTree := BP 0 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 5) d169 = true := checkDesubTree_branchP_of rfl d169_l0_ok
private def d168_l5 : List DesubTree := d169 :: d168_tl
private theorem d168_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 5 d168_l5 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d176 : DesubTree := (DG 4 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 4) d176 = true := rfl
private def d168_l4 : List DesubTree := d176 :: d168_l5
private theorem d168_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 4 d168_l4 = true := checkDesubChildren_cons_of d176_ok d168_l5_ok
private def d177_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d177_tl = true := rfl
private def d178_tl : List DesubTree := [(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d178_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 5 d178_tl = true := rfl
private def d179 : DesubTree := (DG 0 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 4) d179 = true := rfl
private def d178_l4 : List DesubTree := d179 :: d178_tl
private theorem d178_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 4 d178_l4 = true := checkDesubChildren_cons_of d179_ok d178_tl_ok
private def d180 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 3) d180 = true := rfl
private def d178_l3 : List DesubTree := d180 :: d178_l4
private theorem d178_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 3 d178_l3 = true := checkDesubChildren_cons_of d180_ok d178_l4_ok
private def d181 : DesubTree := (DG 0 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 2) d181 = true := rfl
private def d178_l2 : List DesubTree := d181 :: d178_l3
private theorem d178_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 2 d178_l2 = true := checkDesubChildren_cons_of d181_ok d178_l3_ok
private def d182 : DesubTree := (DG 0 0)
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 1) d182 = true := rfl
private def d178_l1 : List DesubTree := d182 :: d178_l2
private theorem d178_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 1 d178_l1 = true := checkDesubChildren_cons_of d182_ok d178_l2_ok
private def d183 : DesubTree := (DG 0 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 0) d183 = true := rfl
private def d178_l0 : List DesubTree := d183 :: d178_l1
private theorem d178_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 0 d178_l0 = true := checkDesubChildren_cons_of d183_ok d178_l1_ok
private def d178 : DesubTree := BS 1 d178_l0
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d178 = true := checkDesubTree_branchS_of rfl d178_l0_ok
private def d177_l0 : List DesubTree := d178 :: d177_tl
private theorem d177_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d177_l0 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d177 : DesubTree := BP 0 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 3) d177 = true := checkDesubTree_branchP_of rfl d177_l0_ok
private def d168_l3 : List DesubTree := d177 :: d168_l4
private theorem d168_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 3 d168_l3 = true := checkDesubChildren_cons_of d177_ok d168_l4_ok
private def d184 : DesubTree := (DG 4 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 2) d184 = true := rfl
private def d168_l2 : List DesubTree := d184 :: d168_l3
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 2 d168_l2 = true := checkDesubChildren_cons_of d184_ok d168_l3_ok
private def d185 : DesubTree := (DG 4 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 1) d185 = true := rfl
private def d168_l1 : List DesubTree := d185 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 1 d168_l1 = true := checkDesubChildren_cons_of d185_ok d168_l2_ok
private def d186 : DesubTree := (DG 4 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 5).setP 1 0).setS 2 0) d186 = true := rfl
private def d168_l0 : List DesubTree := d186 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) 2 T 0 d168_l0 = true := checkDesubChildren_cons_of d186_ok d168_l1_ok
private def d168 : DesubTree := BS 2 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 5).setP 1 0) d168 = true := checkDesubTree_branchS_of rfl d168_l0_ok
private def d167_l0 : List DesubTree := d168 :: d167_tl
private theorem d167_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 5) 1 F 0 d167_l0 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d167 : DesubTree := BP 1 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 5) d167 = true := checkDesubTree_branchP_of rfl d167_l0_ok
private def d50_l5 : List DesubTree := d167 :: d50_l6
private theorem d50_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 5 d50_l5 = true := checkDesubChildren_cons_of d167_ok d50_l6_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 4) d187 = true := rfl
private def d50_l4 : List DesubTree := d187 :: d50_l5
private theorem d50_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 4 d50_l4 = true := checkDesubChildren_cons_of d187_ok d50_l5_ok
private def d188_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 3) 1 F 1 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 6 d189_tl = true := rfl
private def d190_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d190_tl = true := rfl
private def d191_tl : List DesubTree := [(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d191_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 5 d191_tl = true := rfl
private def d192 : DesubTree := (DG 0 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 4) d192 = true := rfl
private def d191_l4 : List DesubTree := d192 :: d191_tl
private theorem d191_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 4 d191_l4 = true := checkDesubChildren_cons_of d192_ok d191_tl_ok
private def d193 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 3) d193 = true := rfl
private def d191_l3 : List DesubTree := d193 :: d191_l4
private theorem d191_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 3 d191_l3 = true := checkDesubChildren_cons_of d193_ok d191_l4_ok
private def d194 : DesubTree := (DG 0 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 2) d194 = true := rfl
private def d191_l2 : List DesubTree := d194 :: d191_l3
private theorem d191_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 2 d191_l2 = true := checkDesubChildren_cons_of d194_ok d191_l3_ok
private def d195 : DesubTree := (DG 0 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 1) d195 = true := rfl
private def d191_l1 : List DesubTree := d195 :: d191_l2
private theorem d191_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 1 d191_l1 = true := checkDesubChildren_cons_of d195_ok d191_l2_ok
private def d196 : DesubTree := (DG 0 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 0) d196 = true := rfl
private def d191_l0 : List DesubTree := d196 :: d191_l1
private theorem d191_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 0 d191_l0 = true := checkDesubChildren_cons_of d196_ok d191_l1_ok
private def d191 : DesubTree := BS 1 d191_l0
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d191 = true := checkDesubTree_branchS_of rfl d191_l0_ok
private def d190_l0 : List DesubTree := d191 :: d190_tl
private theorem d190_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d190_l0 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d190 : DesubTree := BP 0 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 5) d190 = true := checkDesubTree_branchP_of rfl d190_l0_ok
private def d189_l5 : List DesubTree := d190 :: d189_tl
private theorem d189_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 5 d189_l5 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d197 : DesubTree := (DG 4 0)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 4) d197 = true := rfl
private def d189_l4 : List DesubTree := d197 :: d189_l5
private theorem d189_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 4 d189_l4 = true := checkDesubChildren_cons_of d197_ok d189_l5_ok
private def d198_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d198_tl = true := rfl
private def d199_tl : List DesubTree := [(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d199_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 5 d199_tl = true := rfl
private def d200 : DesubTree := (DG 0 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 4) d200 = true := rfl
private def d199_l4 : List DesubTree := d200 :: d199_tl
private theorem d199_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 4 d199_l4 = true := checkDesubChildren_cons_of d200_ok d199_tl_ok
private def d201 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 3) d201 = true := rfl
private def d199_l3 : List DesubTree := d201 :: d199_l4
private theorem d199_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 3 d199_l3 = true := checkDesubChildren_cons_of d201_ok d199_l4_ok
private def d202 : DesubTree := (DG 0 0)
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 2) d202 = true := rfl
private def d199_l2 : List DesubTree := d202 :: d199_l3
private theorem d199_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 2 d199_l2 = true := checkDesubChildren_cons_of d202_ok d199_l3_ok
private def d203 : DesubTree := (DG 0 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 1) d203 = true := rfl
private def d199_l1 : List DesubTree := d203 :: d199_l2
private theorem d199_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 1 d199_l1 = true := checkDesubChildren_cons_of d203_ok d199_l2_ok
private def d204 : DesubTree := (DG 0 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2148 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 0) d204 = true := rfl
private def d199_l0 : List DesubTree := d204 :: d199_l1
private theorem d199_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 0 d199_l0 = true := checkDesubChildren_cons_of d204_ok d199_l1_ok
private def d199 : DesubTree := BS 1 d199_l0
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d199 = true := checkDesubTree_branchS_of rfl d199_l0_ok
private def d198_l0 : List DesubTree := d199 :: d198_tl
private theorem d198_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d198_l0 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d198 : DesubTree := BP 0 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 3) d198 = true := checkDesubTree_branchP_of rfl d198_l0_ok
private def d189_l3 : List DesubTree := d198 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 3 d189_l3 = true := checkDesubChildren_cons_of d198_ok d189_l4_ok
private def d205 : DesubTree := (DG 4 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 2) d205 = true := rfl
private def d189_l2 : List DesubTree := d205 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 2 d189_l2 = true := checkDesubChildren_cons_of d205_ok d189_l3_ok
private def d206 : DesubTree := (DG 4 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 1) d206 = true := rfl
private def d189_l1 : List DesubTree := d206 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 1 d189_l1 = true := checkDesubChildren_cons_of d206_ok d189_l2_ok
private def d207 : DesubTree := (DG 4 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 3).setP 1 0).setS 2 0) d207 = true := rfl
private def d189_l0 : List DesubTree := d207 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) 2 T 0 d189_l0 = true := checkDesubChildren_cons_of d207_ok d189_l1_ok
private def d189 : DesubTree := BS 2 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 3).setP 1 0) d189 = true := checkDesubTree_branchS_of rfl d189_l0_ok
private def d188_l0 : List DesubTree := d189 :: d188_tl
private theorem d188_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 3) 1 F 0 d188_l0 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d188 : DesubTree := BP 1 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 3) d188 = true := checkDesubTree_branchP_of rfl d188_l0_ok
private def d50_l3 : List DesubTree := d188 :: d50_l4
private theorem d50_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 3 d50_l3 = true := checkDesubChildren_cons_of d188_ok d50_l4_ok
private def d208_tl : List DesubTree := [(DG 0 1),(DG 0 1)]
private theorem d208_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 7 d208_tl = true := rfl
private def d209_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d209_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 6) 2 T 3 d209_tl = true := rfl
private def d210_tl : List DesubTree := [(DG 1 0),(DG 1 0)]
private theorem d210_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 7 d210_tl = true := rfl
private def d211_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d211_tl_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 6) 1 T 0 d211_tl = true := rfl
private def d211 : DesubTree := BS 1 d211_tl
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 6) d211 = true := checkDesubTree_branchS_of rfl d211_tl_ok
private def d210_l6 : List DesubTree := d211 :: d210_tl
private theorem d210_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 6 d210_l6 = true := checkDesubChildren_cons_of d211_ok d210_tl_ok
private def d212 : DesubTree := (DG 1 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 5) d212 = true := rfl
private def d210_l5 : List DesubTree := d212 :: d210_l6
private theorem d210_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 5 d210_l5 = true := checkDesubChildren_cons_of d212_ok d210_l6_ok
private def d213 : DesubTree := (DG 1 0)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 4) d213 = true := rfl
private def d210_l4 : List DesubTree := d213 :: d210_l5
private theorem d210_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 4 d210_l4 = true := checkDesubChildren_cons_of d213_ok d210_l5_ok
private def d214 : DesubTree := (DG 1 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 3) d214 = true := rfl
private def d210_l3 : List DesubTree := d214 :: d210_l4
private theorem d210_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 3 d210_l3 = true := checkDesubChildren_cons_of d214_ok d210_l4_ok
private def d215 : DesubTree := (DG 1 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 2) d215 = true := rfl
private def d210_l2 : List DesubTree := d215 :: d210_l3
private theorem d210_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 2 d210_l2 = true := checkDesubChildren_cons_of d215_ok d210_l3_ok
private def d216 : DesubTree := (DG 1 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 1) d216 = true := rfl
private def d210_l1 : List DesubTree := d216 :: d210_l2
private theorem d210_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 1 d210_l1 = true := checkDesubChildren_cons_of d216_ok d210_l2_ok
private def d217 : DesubTree := (DG 1 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2148 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 0) d217 = true := rfl
private def d210_l0 : List DesubTree := d217 :: d210_l1
private theorem d210_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 0 d210_l0 = true := checkDesubChildren_cons_of d217_ok d210_l1_ok
private def d210 : DesubTree := BP 0 d210_l0
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 2) d210 = true := checkDesubTree_branchP_of rfl d210_l0_ok
private def d209_l2 : List DesubTree := d210 :: d209_tl
private theorem d209_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 6) 2 T 2 d209_l2 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d218 : DesubTree := (DG 4 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 1) d218 = true := rfl
private def d209_l1 : List DesubTree := d218 :: d209_l2
private theorem d209_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 6) 2 T 1 d209_l1 = true := checkDesubChildren_cons_of d218_ok d209_l2_ok
private def d219 : DesubTree := (DG 4 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2148 (((A0.setS 0 2).setP 1 6).setS 2 0) d219 = true := rfl
private def d209_l0 : List DesubTree := d219 :: d209_l1
private theorem d209_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 6) 2 T 0 d209_l0 = true := checkDesubChildren_cons_of d219_ok d209_l1_ok
private def d209 : DesubTree := BS 2 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 6) d209 = true := checkDesubTree_branchS_of rfl d209_l0_ok
private def d208_l6 : List DesubTree := d209 :: d208_tl
private theorem d208_l6_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 6 d208_l6 = true := checkDesubChildren_cons_of d209_ok d208_tl_ok
private def d220 : DesubTree := (DG 0 1)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 5) d220 = true := rfl
private def d208_l5 : List DesubTree := d220 :: d208_l6
private theorem d208_l5_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 5 d208_l5 = true := checkDesubChildren_cons_of d220_ok d208_l6_ok
private def d221 : DesubTree := (DG 0 1)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 4) d221 = true := rfl
private def d208_l4 : List DesubTree := d221 :: d208_l5
private theorem d208_l4_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 4 d208_l4 = true := checkDesubChildren_cons_of d221_ok d208_l5_ok
private def d222 : DesubTree := (DG 0 1)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 3) d222 = true := rfl
private def d208_l3 : List DesubTree := d222 :: d208_l4
private theorem d208_l3_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 3 d208_l3 = true := checkDesubChildren_cons_of d222_ok d208_l4_ok
private def d223 : DesubTree := (DG 0 1)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 2) d223 = true := rfl
private def d208_l2 : List DesubTree := d223 :: d208_l3
private theorem d208_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 2 d208_l2 = true := checkDesubChildren_cons_of d223_ok d208_l3_ok
private def d224 : DesubTree := (DG 0 1)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 1) d224 = true := rfl
private def d208_l1 : List DesubTree := d224 :: d208_l2
private theorem d208_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 1 d208_l1 = true := checkDesubChildren_cons_of d224_ok d208_l2_ok
private def d225 : DesubTree := (DG 0 1)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2148 ((A0.setS 0 2).setP 1 0) d225 = true := rfl
private def d208_l0 : List DesubTree := d225 :: d208_l1
private theorem d208_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 (A0.setS 0 2) 1 F 0 d208_l0 = true := checkDesubChildren_cons_of d225_ok d208_l1_ok
private def d208 : DesubTree := BP 1 d208_l0
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 2) d208 = true := checkDesubTree_branchP_of rfl d208_l0_ok
private def d50_l2 : List DesubTree := d208 :: d50_l3
private theorem d50_l2_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 2 d50_l2 = true := checkDesubChildren_cons_of d208_ok d50_l3_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 1) d226 = true := rfl
private def d50_l1 : List DesubTree := d226 :: d50_l2
private theorem d50_l1_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 1 d50_l1 = true := checkDesubChildren_cons_of d226_ok d50_l2_ok
private def d227 : DesubTree := (DL 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2148 (A0.setS 0 0) d227 = true := rfl
private def d50_l0 : List DesubTree := d227 :: d50_l1
private theorem d50_l0_ok : checkDesubChildren certSigmaS1Tbl st_2148 A0 0 T 0 d50_l0 = true := checkDesubChildren_cons_of d227_ok d50_l1_ok
private def d50 : DesubTree := BS 0 d50_l0
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2148 A0 d50 = true := checkDesubTree_branchS_of rfl d50_l0_ok
private theorem st_2148_ok : ∃ st mv, certSigmaS1Tbl.get 2148 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2148) (mv := MD d50) rfl (checkSigmaMove_desub_of rfl d50_ok)

private def st_2149 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d228_tl : List DesubTree := []
private theorem d228_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 11 d228_tl = true := rfl
private def d229_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d229_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 10) 1 F 2 d229_tl = true := rfl
private def d230_tl : List DesubTree := []
private theorem d230_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 11 d230_tl = true := rfl
private def d231_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d231_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d231_tl = true := rfl
private def d232 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d232 = true := rfl
private def d231_l1 : List DesubTree := d232 :: d231_tl
private theorem d231_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d231_l1 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d233 = true := rfl
private def d231_l0 : List DesubTree := d233 :: d231_l1
private theorem d231_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d231_l0 = true := checkDesubChildren_cons_of d233_ok d231_l1_ok
private def d231 : DesubTree := BP 0 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 10) d231 = true := checkDesubTree_branchP_of rfl d231_l0_ok
private def d230_l10 : List DesubTree := d231 :: d230_tl
private theorem d230_l10_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 10 d230_l10 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d234 : DesubTree := (DG 5 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 9) d234 = true := rfl
private def d230_l9 : List DesubTree := d234 :: d230_l10
private theorem d230_l9_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 9 d230_l9 = true := checkDesubChildren_cons_of d234_ok d230_l10_ok
private def d235_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d235_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d235_tl = true := rfl
private def d236 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d236 = true := rfl
private def d235_l1 : List DesubTree := d236 :: d235_tl
private theorem d235_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d235_l1 = true := checkDesubChildren_cons_of d236_ok d235_tl_ok
private def d237 : DesubTree := (DG 0 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d237 = true := rfl
private def d235_l0 : List DesubTree := d237 :: d235_l1
private theorem d235_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d235_l0 = true := checkDesubChildren_cons_of d237_ok d235_l1_ok
private def d235 : DesubTree := BP 0 d235_l0
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 8) d235 = true := checkDesubTree_branchP_of rfl d235_l0_ok
private def d230_l8 : List DesubTree := d235 :: d230_l9
private theorem d230_l8_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 8 d230_l8 = true := checkDesubChildren_cons_of d235_ok d230_l9_ok
private def d238 : DesubTree := (DG 5 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 7) d238 = true := rfl
private def d230_l7 : List DesubTree := d238 :: d230_l8
private theorem d230_l7_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 7 d230_l7 = true := checkDesubChildren_cons_of d238_ok d230_l8_ok
private def d239 : DesubTree := (DG 5 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 6) d239 = true := rfl
private def d230_l6 : List DesubTree := d239 :: d230_l7
private theorem d230_l6_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 6 d230_l6 = true := checkDesubChildren_cons_of d239_ok d230_l7_ok
private def d240 : DesubTree := (DG 5 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 5) d240 = true := rfl
private def d230_l5 : List DesubTree := d240 :: d230_l6
private theorem d230_l5_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 5 d230_l5 = true := checkDesubChildren_cons_of d240_ok d230_l6_ok
private def d241 : DesubTree := (DG 5 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 4) d241 = true := rfl
private def d230_l4 : List DesubTree := d241 :: d230_l5
private theorem d230_l4_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 4 d230_l4 = true := checkDesubChildren_cons_of d241_ok d230_l5_ok
private def d242 : DesubTree := (DG 5 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 3) d242 = true := rfl
private def d230_l3 : List DesubTree := d242 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 3 d230_l3 = true := checkDesubChildren_cons_of d242_ok d230_l4_ok
private def d243 : DesubTree := (DG 5 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 2) d243 = true := rfl
private def d230_l2 : List DesubTree := d243 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 2 d230_l2 = true := checkDesubChildren_cons_of d243_ok d230_l3_ok
private def d244 : DesubTree := (DG 5 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 1) d244 = true := rfl
private def d230_l1 : List DesubTree := d244 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 1 d230_l1 = true := checkDesubChildren_cons_of d244_ok d230_l2_ok
private def d245 : DesubTree := (DG 5 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 10).setP 1 1).setS 2 0) d245 = true := rfl
private def d230_l0 : List DesubTree := d245 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) 2 T 0 d230_l0 = true := checkDesubChildren_cons_of d245_ok d230_l1_ok
private def d230 : DesubTree := BS 2 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 1) d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def d229_l1 : List DesubTree := d230 :: d229_tl
private theorem d229_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 10) 1 F 1 d229_l1 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d246 : DesubTree := (DG 1 1)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2149 ((A0.setS 0 10).setP 1 0) d246 = true := rfl
private def d229_l0 : List DesubTree := d246 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 10) 1 F 0 d229_l0 = true := checkDesubChildren_cons_of d246_ok d229_l1_ok
private def d229 : DesubTree := BP 1 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 10) d229 = true := checkDesubTree_branchP_of rfl d229_l0_ok
private def d228_l10 : List DesubTree := d229 :: d228_tl
private theorem d228_l10_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 10 d228_l10 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d247 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 9) d247 = true := rfl
private def d228_l9 : List DesubTree := d247 :: d228_l10
private theorem d228_l9_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 9 d228_l9 = true := checkDesubChildren_cons_of d247_ok d228_l10_ok
private def d248_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 8) 1 F 2 d248_tl = true := rfl
private def d249_tl : List DesubTree := []
private theorem d249_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 11 d249_tl = true := rfl
private def d250_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d250_tl = true := rfl
private def d251 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d251 = true := rfl
private def d250_l1 : List DesubTree := d251 :: d250_tl
private theorem d250_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d250_l1 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d252 : DesubTree := (DG 0 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d252 = true := rfl
private def d250_l0 : List DesubTree := d252 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d250_l0 = true := checkDesubChildren_cons_of d252_ok d250_l1_ok
private def d250 : DesubTree := BP 0 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 10) d250 = true := checkDesubTree_branchP_of rfl d250_l0_ok
private def d249_l10 : List DesubTree := d250 :: d249_tl
private theorem d249_l10_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 10 d249_l10 = true := checkDesubChildren_cons_of d250_ok d249_tl_ok
private def d253 : DesubTree := (DG 5 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 9) d253 = true := rfl
private def d249_l9 : List DesubTree := d253 :: d249_l10
private theorem d249_l9_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 9 d249_l9 = true := checkDesubChildren_cons_of d253_ok d249_l10_ok
private def d254_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d254_tl = true := rfl
private def d255 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d255 = true := rfl
private def d254_l1 : List DesubTree := d255 :: d254_tl
private theorem d254_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d254_l1 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d256 : DesubTree := (DG 0 0)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2149 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d256 = true := rfl
private def d254_l0 : List DesubTree := d256 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d254_l0 = true := checkDesubChildren_cons_of d256_ok d254_l1_ok
private def d254 : DesubTree := BP 0 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 8) d254 = true := checkDesubTree_branchP_of rfl d254_l0_ok
private def d249_l8 : List DesubTree := d254 :: d249_l9
private theorem d249_l8_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 8 d249_l8 = true := checkDesubChildren_cons_of d254_ok d249_l9_ok
private def d257 : DesubTree := (DG 5 0)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 7) d257 = true := rfl
private def d249_l7 : List DesubTree := d257 :: d249_l8
private theorem d249_l7_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 7 d249_l7 = true := checkDesubChildren_cons_of d257_ok d249_l8_ok
private def d258 : DesubTree := (DG 5 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 6) d258 = true := rfl
private def d249_l6 : List DesubTree := d258 :: d249_l7
private theorem d249_l6_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 6 d249_l6 = true := checkDesubChildren_cons_of d258_ok d249_l7_ok
private def d259 : DesubTree := (DG 5 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 5) d259 = true := rfl
private def d249_l5 : List DesubTree := d259 :: d249_l6
private theorem d249_l5_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 5 d249_l5 = true := checkDesubChildren_cons_of d259_ok d249_l6_ok
private def d260 : DesubTree := (DG 5 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 4) d260 = true := rfl
private def d249_l4 : List DesubTree := d260 :: d249_l5
private theorem d249_l4_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 4 d249_l4 = true := checkDesubChildren_cons_of d260_ok d249_l5_ok
private def d261 : DesubTree := (DG 5 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 3) d261 = true := rfl
private def d249_l3 : List DesubTree := d261 :: d249_l4
private theorem d249_l3_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 3 d249_l3 = true := checkDesubChildren_cons_of d261_ok d249_l4_ok
private def d262 : DesubTree := (DG 5 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 2) d262 = true := rfl
private def d249_l2 : List DesubTree := d262 :: d249_l3
private theorem d249_l2_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 2 d249_l2 = true := checkDesubChildren_cons_of d262_ok d249_l3_ok
private def d263 : DesubTree := (DG 5 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 1) d263 = true := rfl
private def d249_l1 : List DesubTree := d263 :: d249_l2
private theorem d249_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 1 d249_l1 = true := checkDesubChildren_cons_of d263_ok d249_l2_ok
private def d264 : DesubTree := (DG 5 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2149 (((A0.setS 0 8).setP 1 1).setS 2 0) d264 = true := rfl
private def d249_l0 : List DesubTree := d264 :: d249_l1
private theorem d249_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) 2 T 0 d249_l0 = true := checkDesubChildren_cons_of d264_ok d249_l1_ok
private def d249 : DesubTree := BS 2 d249_l0
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 1) d249 = true := checkDesubTree_branchS_of rfl d249_l0_ok
private def d248_l1 : List DesubTree := d249 :: d248_tl
private theorem d248_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 8) 1 F 1 d248_l1 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d265 : DesubTree := (DG 1 1)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2149 ((A0.setS 0 8).setP 1 0) d265 = true := rfl
private def d248_l0 : List DesubTree := d265 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 (A0.setS 0 8) 1 F 0 d248_l0 = true := checkDesubChildren_cons_of d265_ok d248_l1_ok
private def d248 : DesubTree := BP 1 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 8) d248 = true := checkDesubTree_branchP_of rfl d248_l0_ok
private def d228_l8 : List DesubTree := d248 :: d228_l9
private theorem d228_l8_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 8 d228_l8 = true := checkDesubChildren_cons_of d248_ok d228_l9_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 7) d266 = true := rfl
private def d228_l7 : List DesubTree := d266 :: d228_l8
private theorem d228_l7_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 7 d228_l7 = true := checkDesubChildren_cons_of d266_ok d228_l8_ok
private def d267 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 6) d267 = true := rfl
private def d228_l6 : List DesubTree := d267 :: d228_l7
private theorem d228_l6_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 6 d228_l6 = true := checkDesubChildren_cons_of d267_ok d228_l7_ok
private def d268 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 5) d268 = true := rfl
private def d228_l5 : List DesubTree := d268 :: d228_l6
private theorem d228_l5_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 5 d228_l5 = true := checkDesubChildren_cons_of d268_ok d228_l6_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 4) d269 = true := rfl
private def d228_l4 : List DesubTree := d269 :: d228_l5
private theorem d228_l4_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 4 d228_l4 = true := checkDesubChildren_cons_of d269_ok d228_l5_ok
private def d270 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 3) d270 = true := rfl
private def d228_l3 : List DesubTree := d270 :: d228_l4
private theorem d228_l3_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 3 d228_l3 = true := checkDesubChildren_cons_of d270_ok d228_l4_ok
private def d271 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 2) d271 = true := rfl
private def d228_l2 : List DesubTree := d271 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 2 d228_l2 = true := checkDesubChildren_cons_of d271_ok d228_l3_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 1) d272 = true := rfl
private def d228_l1 : List DesubTree := d272 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 1 d228_l1 = true := checkDesubChildren_cons_of d272_ok d228_l2_ok
private def d273 : DesubTree := (DL 0)
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2149 (A0.setS 0 0) d273 = true := rfl
private def d228_l0 : List DesubTree := d273 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS1Tbl st_2149 A0 0 T 0 d228_l0 = true := checkDesubChildren_cons_of d273_ok d228_l1_ok
private def d228 : DesubTree := BS 0 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2149 A0 d228 = true := checkDesubTree_branchS_of rfl d228_l0_ok
private theorem st_2149_ok : ∃ st mv, certSigmaS1Tbl.get 2149 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2149) (mv := MD d228) rfl (checkSigmaMove_desub_of rfl d228_ok)

private def st_2150 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d274_tl : List DesubTree := []
private theorem d274_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 11 d274_tl = true := rfl
private def d275_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d275_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 10) 1 F 2 d275_tl = true := rfl
private def d276_tl : List DesubTree := []
private theorem d276_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 11 d276_tl = true := rfl
private def d277_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d277_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d277_tl = true := rfl
private def d278 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d278 = true := rfl
private def d277_l1 : List DesubTree := d278 :: d277_tl
private theorem d277_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d277_l1 = true := checkDesubChildren_cons_of d278_ok d277_tl_ok
private def d279 : DesubTree := (DG 0 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d279 = true := rfl
private def d277_l0 : List DesubTree := d279 :: d277_l1
private theorem d277_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d277_l0 = true := checkDesubChildren_cons_of d279_ok d277_l1_ok
private def d277 : DesubTree := BP 0 d277_l0
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 10) d277 = true := checkDesubTree_branchP_of rfl d277_l0_ok
private def d276_l10 : List DesubTree := d277 :: d276_tl
private theorem d276_l10_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 10 d276_l10 = true := checkDesubChildren_cons_of d277_ok d276_tl_ok
private def d280 : DesubTree := (DG 5 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 9) d280 = true := rfl
private def d276_l9 : List DesubTree := d280 :: d276_l10
private theorem d276_l9_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 9 d276_l9 = true := checkDesubChildren_cons_of d280_ok d276_l10_ok
private def d281_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d281_tl = true := rfl
private def d282 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d282 = true := rfl
private def d281_l1 : List DesubTree := d282 :: d281_tl
private theorem d281_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d281_l1 = true := checkDesubChildren_cons_of d282_ok d281_tl_ok
private def d283 : DesubTree := (DG 0 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d283 = true := rfl
private def d281_l0 : List DesubTree := d283 :: d281_l1
private theorem d281_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d281_l0 = true := checkDesubChildren_cons_of d283_ok d281_l1_ok
private def d281 : DesubTree := BP 0 d281_l0
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 8) d281 = true := checkDesubTree_branchP_of rfl d281_l0_ok
private def d276_l8 : List DesubTree := d281 :: d276_l9
private theorem d276_l8_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 8 d276_l8 = true := checkDesubChildren_cons_of d281_ok d276_l9_ok
private def d284 : DesubTree := (DG 5 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 7) d284 = true := rfl
private def d276_l7 : List DesubTree := d284 :: d276_l8
private theorem d276_l7_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 7 d276_l7 = true := checkDesubChildren_cons_of d284_ok d276_l8_ok
private def d285 : DesubTree := (DG 5 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 6) d285 = true := rfl
private def d276_l6 : List DesubTree := d285 :: d276_l7
private theorem d276_l6_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 6 d276_l6 = true := checkDesubChildren_cons_of d285_ok d276_l7_ok
private def d286 : DesubTree := (DG 5 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 5) d286 = true := rfl
private def d276_l5 : List DesubTree := d286 :: d276_l6
private theorem d276_l5_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 5 d276_l5 = true := checkDesubChildren_cons_of d286_ok d276_l6_ok
private def d287 : DesubTree := (DG 5 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 4) d287 = true := rfl
private def d276_l4 : List DesubTree := d287 :: d276_l5
private theorem d276_l4_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 4 d276_l4 = true := checkDesubChildren_cons_of d287_ok d276_l5_ok
private def d288 : DesubTree := (DG 5 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 3) d288 = true := rfl
private def d276_l3 : List DesubTree := d288 :: d276_l4
private theorem d276_l3_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 3 d276_l3 = true := checkDesubChildren_cons_of d288_ok d276_l4_ok
private def d289 : DesubTree := (DG 5 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 2) d289 = true := rfl
private def d276_l2 : List DesubTree := d289 :: d276_l3
private theorem d276_l2_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 2 d276_l2 = true := checkDesubChildren_cons_of d289_ok d276_l3_ok
private def d290 : DesubTree := (DG 5 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 1) d290 = true := rfl
private def d276_l1 : List DesubTree := d290 :: d276_l2
private theorem d276_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 1 d276_l1 = true := checkDesubChildren_cons_of d290_ok d276_l2_ok
private def d291 : DesubTree := (DG 5 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 10).setP 1 1).setS 2 0) d291 = true := rfl
private def d276_l0 : List DesubTree := d291 :: d276_l1
private theorem d276_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) 2 T 0 d276_l0 = true := checkDesubChildren_cons_of d291_ok d276_l1_ok
private def d276 : DesubTree := BS 2 d276_l0
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 1) d276 = true := checkDesubTree_branchS_of rfl d276_l0_ok
private def d275_l1 : List DesubTree := d276 :: d275_tl
private theorem d275_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 10) 1 F 1 d275_l1 = true := checkDesubChildren_cons_of d276_ok d275_tl_ok
private def d292 : DesubTree := (DG 1 1)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2150 ((A0.setS 0 10).setP 1 0) d292 = true := rfl
private def d275_l0 : List DesubTree := d292 :: d275_l1
private theorem d275_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 10) 1 F 0 d275_l0 = true := checkDesubChildren_cons_of d292_ok d275_l1_ok
private def d275 : DesubTree := BP 1 d275_l0
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 10) d275 = true := checkDesubTree_branchP_of rfl d275_l0_ok
private def d274_l10 : List DesubTree := d275 :: d274_tl
private theorem d274_l10_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 10 d274_l10 = true := checkDesubChildren_cons_of d275_ok d274_tl_ok
private def d293 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 9) d293 = true := rfl
private def d274_l9 : List DesubTree := d293 :: d274_l10
private theorem d274_l9_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 9 d274_l9 = true := checkDesubChildren_cons_of d293_ok d274_l10_ok
private def d294_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d294_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 8) 1 F 2 d294_tl = true := rfl
private def d295_tl : List DesubTree := []
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 11 d295_tl = true := rfl
private def d296_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d296_tl = true := rfl
private def d297 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d297 = true := rfl
private def d296_l1 : List DesubTree := d297 :: d296_tl
private theorem d296_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d296_l1 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d298 : DesubTree := (DG 0 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d298 = true := rfl
private def d296_l0 : List DesubTree := d298 :: d296_l1
private theorem d296_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d296_l0 = true := checkDesubChildren_cons_of d298_ok d296_l1_ok
private def d296 : DesubTree := BP 0 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 10) d296 = true := checkDesubTree_branchP_of rfl d296_l0_ok
private def d295_l10 : List DesubTree := d296 :: d295_tl
private theorem d295_l10_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 10 d295_l10 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d299 : DesubTree := (DG 5 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 9) d299 = true := rfl
private def d295_l9 : List DesubTree := d299 :: d295_l10
private theorem d295_l9_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 9 d295_l9 = true := checkDesubChildren_cons_of d299_ok d295_l10_ok
private def d300_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d300_tl = true := rfl
private def d301 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d301 = true := rfl
private def d300_l1 : List DesubTree := d301 :: d300_tl
private theorem d300_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d300_l1 = true := checkDesubChildren_cons_of d301_ok d300_tl_ok
private def d302 : DesubTree := (DG 0 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2150 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d302 = true := rfl
private def d300_l0 : List DesubTree := d302 :: d300_l1
private theorem d300_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d300_l0 = true := checkDesubChildren_cons_of d302_ok d300_l1_ok
private def d300 : DesubTree := BP 0 d300_l0
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 8) d300 = true := checkDesubTree_branchP_of rfl d300_l0_ok
private def d295_l8 : List DesubTree := d300 :: d295_l9
private theorem d295_l8_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 8 d295_l8 = true := checkDesubChildren_cons_of d300_ok d295_l9_ok
private def d303 : DesubTree := (DG 5 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 7) d303 = true := rfl
private def d295_l7 : List DesubTree := d303 :: d295_l8
private theorem d295_l7_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 7 d295_l7 = true := checkDesubChildren_cons_of d303_ok d295_l8_ok
private def d304 : DesubTree := (DG 5 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 6) d304 = true := rfl
private def d295_l6 : List DesubTree := d304 :: d295_l7
private theorem d295_l6_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 6 d295_l6 = true := checkDesubChildren_cons_of d304_ok d295_l7_ok
private def d305 : DesubTree := (DG 5 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 5) d305 = true := rfl
private def d295_l5 : List DesubTree := d305 :: d295_l6
private theorem d295_l5_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 5 d295_l5 = true := checkDesubChildren_cons_of d305_ok d295_l6_ok
private def d306 : DesubTree := (DG 5 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 4) d306 = true := rfl
private def d295_l4 : List DesubTree := d306 :: d295_l5
private theorem d295_l4_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 4 d295_l4 = true := checkDesubChildren_cons_of d306_ok d295_l5_ok
private def d307 : DesubTree := (DG 5 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 3) d307 = true := rfl
private def d295_l3 : List DesubTree := d307 :: d295_l4
private theorem d295_l3_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 3 d295_l3 = true := checkDesubChildren_cons_of d307_ok d295_l4_ok
private def d308 : DesubTree := (DG 5 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 2) d308 = true := rfl
private def d295_l2 : List DesubTree := d308 :: d295_l3
private theorem d295_l2_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 2 d295_l2 = true := checkDesubChildren_cons_of d308_ok d295_l3_ok
private def d309 : DesubTree := (DG 5 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 1) d309 = true := rfl
private def d295_l1 : List DesubTree := d309 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 1 d295_l1 = true := checkDesubChildren_cons_of d309_ok d295_l2_ok
private def d310 : DesubTree := (DG 5 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2150 (((A0.setS 0 8).setP 1 1).setS 2 0) d310 = true := rfl
private def d295_l0 : List DesubTree := d310 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) 2 T 0 d295_l0 = true := checkDesubChildren_cons_of d310_ok d295_l1_ok
private def d295 : DesubTree := BS 2 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 1) d295 = true := checkDesubTree_branchS_of rfl d295_l0_ok
private def d294_l1 : List DesubTree := d295 :: d294_tl
private theorem d294_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 8) 1 F 1 d294_l1 = true := checkDesubChildren_cons_of d295_ok d294_tl_ok
private def d311 : DesubTree := (DG 1 1)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2150 ((A0.setS 0 8).setP 1 0) d311 = true := rfl
private def d294_l0 : List DesubTree := d311 :: d294_l1
private theorem d294_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 (A0.setS 0 8) 1 F 0 d294_l0 = true := checkDesubChildren_cons_of d311_ok d294_l1_ok
private def d294 : DesubTree := BP 1 d294_l0
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 8) d294 = true := checkDesubTree_branchP_of rfl d294_l0_ok
private def d274_l8 : List DesubTree := d294 :: d274_l9
private theorem d274_l8_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 8 d274_l8 = true := checkDesubChildren_cons_of d294_ok d274_l9_ok
private def d312 : DesubTree := (DL 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 7) d312 = true := rfl
private def d274_l7 : List DesubTree := d312 :: d274_l8
private theorem d274_l7_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 7 d274_l7 = true := checkDesubChildren_cons_of d312_ok d274_l8_ok
private def d313 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 6) d313 = true := rfl
private def d274_l6 : List DesubTree := d313 :: d274_l7
private theorem d274_l6_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 6 d274_l6 = true := checkDesubChildren_cons_of d313_ok d274_l7_ok
private def d314 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 5) d314 = true := rfl
private def d274_l5 : List DesubTree := d314 :: d274_l6
private theorem d274_l5_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 5 d274_l5 = true := checkDesubChildren_cons_of d314_ok d274_l6_ok
private def d315 : DesubTree := (DL 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 4) d315 = true := rfl
private def d274_l4 : List DesubTree := d315 :: d274_l5
private theorem d274_l4_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 4 d274_l4 = true := checkDesubChildren_cons_of d315_ok d274_l5_ok
private def d316 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 3) d316 = true := rfl
private def d274_l3 : List DesubTree := d316 :: d274_l4
private theorem d274_l3_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 3 d274_l3 = true := checkDesubChildren_cons_of d316_ok d274_l4_ok
private def d317 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 2) d317 = true := rfl
private def d274_l2 : List DesubTree := d317 :: d274_l3
private theorem d274_l2_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 2 d274_l2 = true := checkDesubChildren_cons_of d317_ok d274_l3_ok
private def d318 : DesubTree := (DL 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 1) d318 = true := rfl
private def d274_l1 : List DesubTree := d318 :: d274_l2
private theorem d274_l1_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 1 d274_l1 = true := checkDesubChildren_cons_of d318_ok d274_l2_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2150 (A0.setS 0 0) d319 = true := rfl
private def d274_l0 : List DesubTree := d319 :: d274_l1
private theorem d274_l0_ok : checkDesubChildren certSigmaS1Tbl st_2150 A0 0 T 0 d274_l0 = true := checkDesubChildren_cons_of d319_ok d274_l1_ok
private def d274 : DesubTree := BS 0 d274_l0
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2150 A0 d274 = true := checkDesubTree_branchS_of rfl d274_l0_ok
private theorem st_2150_ok : ∃ st mv, certSigmaS1Tbl.get 2150 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2150) (mv := MD d274) rfl (checkSigmaMove_desub_of rfl d274_ok)

private def st_2151 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d320_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d320_tl_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 10 d320_tl = true := rfl
private def d321 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 9) d321 = true := rfl
private def d320_l9 : List DesubTree := d321 :: d320_tl
private theorem d320_l9_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 9 d320_l9 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d322 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 8) d322 = true := rfl
private def d320_l8 : List DesubTree := d322 :: d320_l9
private theorem d320_l8_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 8 d320_l8 = true := checkDesubChildren_cons_of d322_ok d320_l9_ok
private def d323 : DesubTree := (DL 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 7) d323 = true := rfl
private def d320_l7 : List DesubTree := d323 :: d320_l8
private theorem d320_l7_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 7 d320_l7 = true := checkDesubChildren_cons_of d323_ok d320_l8_ok
private def d324_tl : List DesubTree := [(DG 1 1)]
private theorem d324_tl_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 8 d324_tl = true := rfl
private def d325_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d325_tl_ok : checkDesubChildren certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 7) 2 T 0 d325_tl = true := rfl
private def d325 : DesubTree := BS 2 d325_tl
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 7) d325 = true := checkDesubTree_branchS_of rfl d325_tl_ok
private def d324_l7 : List DesubTree := d325 :: d324_tl
private theorem d324_l7_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 7 d324_l7 = true := checkDesubChildren_cons_of d325_ok d324_tl_ok
private def d326 : DesubTree := (DG 1 1)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 6) d326 = true := rfl
private def d324_l6 : List DesubTree := d326 :: d324_l7
private theorem d324_l6_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 6 d324_l6 = true := checkDesubChildren_cons_of d326_ok d324_l7_ok
private def d327 : DesubTree := (DG 1 1)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 5) d327 = true := rfl
private def d324_l5 : List DesubTree := d327 :: d324_l6
private theorem d324_l5_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 5 d324_l5 = true := checkDesubChildren_cons_of d327_ok d324_l6_ok
private def d328 : DesubTree := (DG 1 1)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 4) d328 = true := rfl
private def d324_l4 : List DesubTree := d328 :: d324_l5
private theorem d324_l4_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 4 d324_l4 = true := checkDesubChildren_cons_of d328_ok d324_l5_ok
private def d329 : DesubTree := (DG 1 1)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 3) d329 = true := rfl
private def d324_l3 : List DesubTree := d329 :: d324_l4
private theorem d324_l3_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 3 d324_l3 = true := checkDesubChildren_cons_of d329_ok d324_l4_ok
private def d330 : DesubTree := (DG 1 1)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 2) d330 = true := rfl
private def d324_l2 : List DesubTree := d330 :: d324_l3
private theorem d324_l2_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 2 d324_l2 = true := checkDesubChildren_cons_of d330_ok d324_l3_ok
private def d331 : DesubTree := (DG 1 1)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 1) d331 = true := rfl
private def d324_l1 : List DesubTree := d331 :: d324_l2
private theorem d324_l1_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 1 d324_l1 = true := checkDesubChildren_cons_of d331_ok d324_l2_ok
private def d332 : DesubTree := (DG 1 1)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2151 ((A0.setS 0 6).setP 1 0) d332 = true := rfl
private def d324_l0 : List DesubTree := d332 :: d324_l1
private theorem d324_l0_ok : checkDesubChildren certSigmaS1Tbl st_2151 (A0.setS 0 6) 1 F 0 d324_l0 = true := checkDesubChildren_cons_of d332_ok d324_l1_ok
private def d324 : DesubTree := BP 1 d324_l0
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 6) d324 = true := checkDesubTree_branchP_of rfl d324_l0_ok
private def d320_l6 : List DesubTree := d324 :: d320_l7
private theorem d320_l6_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 6 d320_l6 = true := checkDesubChildren_cons_of d324_ok d320_l7_ok
private def d333 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 5) d333 = true := rfl
private def d320_l5 : List DesubTree := d333 :: d320_l6
private theorem d320_l5_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 5 d320_l5 = true := checkDesubChildren_cons_of d333_ok d320_l6_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 4) d334 = true := rfl
private def d320_l4 : List DesubTree := d334 :: d320_l5
private theorem d320_l4_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 4 d320_l4 = true := checkDesubChildren_cons_of d334_ok d320_l5_ok
private def d335 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 3) d335 = true := rfl
private def d320_l3 : List DesubTree := d335 :: d320_l4
private theorem d320_l3_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 3 d320_l3 = true := checkDesubChildren_cons_of d335_ok d320_l4_ok
private def d336 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 2) d336 = true := rfl
private def d320_l2 : List DesubTree := d336 :: d320_l3
private theorem d320_l2_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 2 d320_l2 = true := checkDesubChildren_cons_of d336_ok d320_l3_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 1) d337 = true := rfl
private def d320_l1 : List DesubTree := d337 :: d320_l2
private theorem d320_l1_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 1 d320_l1 = true := checkDesubChildren_cons_of d337_ok d320_l2_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2151 (A0.setS 0 0) d338 = true := rfl
private def d320_l0 : List DesubTree := d338 :: d320_l1
private theorem d320_l0_ok : checkDesubChildren certSigmaS1Tbl st_2151 A0 0 T 0 d320_l0 = true := checkDesubChildren_cons_of d338_ok d320_l1_ok
private def d320 : DesubTree := BS 0 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2151 A0 d320 = true := checkDesubTree_branchS_of rfl d320_l0_ok
private theorem st_2151_ok : ∃ st mv, certSigmaS1Tbl.get 2151 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2151) (mv := MD d320) rfl (checkSigmaMove_desub_of rfl d320_ok)

private def st_2152 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d339_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d339_tl_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 10 d339_tl = true := rfl
private def d340 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 9) d340 = true := rfl
private def d339_l9 : List DesubTree := d340 :: d339_tl
private theorem d339_l9_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 9 d339_l9 = true := checkDesubChildren_cons_of d340_ok d339_tl_ok
private def d341 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 8) d341 = true := rfl
private def d339_l8 : List DesubTree := d341 :: d339_l9
private theorem d339_l8_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 8 d339_l8 = true := checkDesubChildren_cons_of d341_ok d339_l9_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 7) d342 = true := rfl
private def d339_l7 : List DesubTree := d342 :: d339_l8
private theorem d339_l7_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 7 d339_l7 = true := checkDesubChildren_cons_of d342_ok d339_l8_ok
private def d343_tl : List DesubTree := [(DG 1 1)]
private theorem d343_tl_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 8 d343_tl = true := rfl
private def d344_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2668 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d344_tl_ok : checkDesubChildren certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 7) 2 T 0 d344_tl = true := rfl
private def d344 : DesubTree := BS 2 d344_tl
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 7) d344 = true := checkDesubTree_branchS_of rfl d344_tl_ok
private def d343_l7 : List DesubTree := d344 :: d343_tl
private theorem d343_l7_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 7 d343_l7 = true := checkDesubChildren_cons_of d344_ok d343_tl_ok
private def d345 : DesubTree := (DG 1 1)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 6) d345 = true := rfl
private def d343_l6 : List DesubTree := d345 :: d343_l7
private theorem d343_l6_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 6 d343_l6 = true := checkDesubChildren_cons_of d345_ok d343_l7_ok
private def d346 : DesubTree := (DG 1 1)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 5) d346 = true := rfl
private def d343_l5 : List DesubTree := d346 :: d343_l6
private theorem d343_l5_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 5 d343_l5 = true := checkDesubChildren_cons_of d346_ok d343_l6_ok
private def d347 : DesubTree := (DG 1 1)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 4) d347 = true := rfl
private def d343_l4 : List DesubTree := d347 :: d343_l5
private theorem d343_l4_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 4 d343_l4 = true := checkDesubChildren_cons_of d347_ok d343_l5_ok
private def d348 : DesubTree := (DG 1 1)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 3) d348 = true := rfl
private def d343_l3 : List DesubTree := d348 :: d343_l4
private theorem d343_l3_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 3 d343_l3 = true := checkDesubChildren_cons_of d348_ok d343_l4_ok
private def d349 : DesubTree := (DG 1 1)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 2) d349 = true := rfl
private def d343_l2 : List DesubTree := d349 :: d343_l3
private theorem d343_l2_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 2 d343_l2 = true := checkDesubChildren_cons_of d349_ok d343_l3_ok
private def d350 : DesubTree := (DG 1 1)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 1) d350 = true := rfl
private def d343_l1 : List DesubTree := d350 :: d343_l2
private theorem d343_l1_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 1 d343_l1 = true := checkDesubChildren_cons_of d350_ok d343_l2_ok
private def d351 : DesubTree := (DG 1 1)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2152 ((A0.setS 0 6).setP 1 0) d351 = true := rfl
private def d343_l0 : List DesubTree := d351 :: d343_l1
private theorem d343_l0_ok : checkDesubChildren certSigmaS1Tbl st_2152 (A0.setS 0 6) 1 F 0 d343_l0 = true := checkDesubChildren_cons_of d351_ok d343_l1_ok
private def d343 : DesubTree := BP 1 d343_l0
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 6) d343 = true := checkDesubTree_branchP_of rfl d343_l0_ok
private def d339_l6 : List DesubTree := d343 :: d339_l7
private theorem d339_l6_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 6 d339_l6 = true := checkDesubChildren_cons_of d343_ok d339_l7_ok
private def d352 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 5) d352 = true := rfl
private def d339_l5 : List DesubTree := d352 :: d339_l6
private theorem d339_l5_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 5 d339_l5 = true := checkDesubChildren_cons_of d352_ok d339_l6_ok
private def d353 : DesubTree := (DL 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 4) d353 = true := rfl
private def d339_l4 : List DesubTree := d353 :: d339_l5
private theorem d339_l4_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 4 d339_l4 = true := checkDesubChildren_cons_of d353_ok d339_l5_ok
private def d354 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 3) d354 = true := rfl
private def d339_l3 : List DesubTree := d354 :: d339_l4
private theorem d339_l3_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 3 d339_l3 = true := checkDesubChildren_cons_of d354_ok d339_l4_ok
private def d355 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 2) d355 = true := rfl
private def d339_l2 : List DesubTree := d355 :: d339_l3
private theorem d339_l2_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 2 d339_l2 = true := checkDesubChildren_cons_of d355_ok d339_l3_ok
private def d356 : DesubTree := (DL 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 1) d356 = true := rfl
private def d339_l1 : List DesubTree := d356 :: d339_l2
private theorem d339_l1_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 1 d339_l1 = true := checkDesubChildren_cons_of d356_ok d339_l2_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2152 (A0.setS 0 0) d357 = true := rfl
private def d339_l0 : List DesubTree := d357 :: d339_l1
private theorem d339_l0_ok : checkDesubChildren certSigmaS1Tbl st_2152 A0 0 T 0 d339_l0 = true := checkDesubChildren_cons_of d357_ok d339_l1_ok
private def d339 : DesubTree := BS 0 d339_l0
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2152 A0 d339 = true := checkDesubTree_branchS_of rfl d339_l0_ok
private theorem st_2152_ok : ∃ st mv, certSigmaS1Tbl.get 2152 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2152) (mv := MD d339) rfl (checkSigmaMove_desub_of rfl d339_ok)

private def st_2153 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 7)
private def d358_tl : List DesubTree := []
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 11 d358_tl = true := rfl
private def d359_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d359_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 10) 1 F 2 d359_tl = true := rfl
private def d360_tl : List DesubTree := []
private theorem d360_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 11 d360_tl = true := rfl
private def d361_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d361_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d361_tl = true := rfl
private def d362 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d362 = true := rfl
private def d361_l1 : List DesubTree := d362 :: d361_tl
private theorem d361_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d361_l1 = true := checkDesubChildren_cons_of d362_ok d361_tl_ok
private def d363 : DesubTree := (DG 0 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d363 = true := rfl
private def d361_l0 : List DesubTree := d363 :: d361_l1
private theorem d361_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d361_l0 = true := checkDesubChildren_cons_of d363_ok d361_l1_ok
private def d361 : DesubTree := BP 0 d361_l0
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 10) d361 = true := checkDesubTree_branchP_of rfl d361_l0_ok
private def d360_l10 : List DesubTree := d361 :: d360_tl
private theorem d360_l10_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 10 d360_l10 = true := checkDesubChildren_cons_of d361_ok d360_tl_ok
private def d364 : DesubTree := (DG 5 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 9) d364 = true := rfl
private def d360_l9 : List DesubTree := d364 :: d360_l10
private theorem d360_l9_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 9 d360_l9 = true := checkDesubChildren_cons_of d364_ok d360_l10_ok
private def d365_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d365_tl = true := rfl
private def d366 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d366 = true := rfl
private def d365_l1 : List DesubTree := d366 :: d365_tl
private theorem d365_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d365_l1 = true := checkDesubChildren_cons_of d366_ok d365_tl_ok
private def d367 : DesubTree := (DG 0 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d367 = true := rfl
private def d365_l0 : List DesubTree := d367 :: d365_l1
private theorem d365_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d365_l0 = true := checkDesubChildren_cons_of d367_ok d365_l1_ok
private def d365 : DesubTree := BP 0 d365_l0
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 8) d365 = true := checkDesubTree_branchP_of rfl d365_l0_ok
private def d360_l8 : List DesubTree := d365 :: d360_l9
private theorem d360_l8_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 8 d360_l8 = true := checkDesubChildren_cons_of d365_ok d360_l9_ok
private def d368 : DesubTree := (DG 5 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 7) d368 = true := rfl
private def d360_l7 : List DesubTree := d368 :: d360_l8
private theorem d360_l7_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 7 d360_l7 = true := checkDesubChildren_cons_of d368_ok d360_l8_ok
private def d369 : DesubTree := (DG 5 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 6) d369 = true := rfl
private def d360_l6 : List DesubTree := d369 :: d360_l7
private theorem d360_l6_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 6 d360_l6 = true := checkDesubChildren_cons_of d369_ok d360_l7_ok
private def d370 : DesubTree := (DG 5 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 5) d370 = true := rfl
private def d360_l5 : List DesubTree := d370 :: d360_l6
private theorem d360_l5_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 5 d360_l5 = true := checkDesubChildren_cons_of d370_ok d360_l6_ok
private def d371 : DesubTree := (DG 5 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 4) d371 = true := rfl
private def d360_l4 : List DesubTree := d371 :: d360_l5
private theorem d360_l4_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 4 d360_l4 = true := checkDesubChildren_cons_of d371_ok d360_l5_ok
private def d372 : DesubTree := (DG 5 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 3) d372 = true := rfl
private def d360_l3 : List DesubTree := d372 :: d360_l4
private theorem d360_l3_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 3 d360_l3 = true := checkDesubChildren_cons_of d372_ok d360_l4_ok
private def d373 : DesubTree := (DG 5 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 2) d373 = true := rfl
private def d360_l2 : List DesubTree := d373 :: d360_l3
private theorem d360_l2_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 2 d360_l2 = true := checkDesubChildren_cons_of d373_ok d360_l3_ok
private def d374 : DesubTree := (DG 5 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 1) d374 = true := rfl
private def d360_l1 : List DesubTree := d374 :: d360_l2
private theorem d360_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 1 d360_l1 = true := checkDesubChildren_cons_of d374_ok d360_l2_ok
private def d375 : DesubTree := (DG 5 0)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 10).setP 1 1).setS 2 0) d375 = true := rfl
private def d360_l0 : List DesubTree := d375 :: d360_l1
private theorem d360_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) 2 T 0 d360_l0 = true := checkDesubChildren_cons_of d375_ok d360_l1_ok
private def d360 : DesubTree := BS 2 d360_l0
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 1) d360 = true := checkDesubTree_branchS_of rfl d360_l0_ok
private def d359_l1 : List DesubTree := d360 :: d359_tl
private theorem d359_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 10) 1 F 1 d359_l1 = true := checkDesubChildren_cons_of d360_ok d359_tl_ok
private def d376 : DesubTree := (DG 1 1)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2153 ((A0.setS 0 10).setP 1 0) d376 = true := rfl
private def d359_l0 : List DesubTree := d376 :: d359_l1
private theorem d359_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 10) 1 F 0 d359_l0 = true := checkDesubChildren_cons_of d376_ok d359_l1_ok
private def d359 : DesubTree := BP 1 d359_l0
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 10) d359 = true := checkDesubTree_branchP_of rfl d359_l0_ok
private def d358_l10 : List DesubTree := d359 :: d358_tl
private theorem d358_l10_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 10 d358_l10 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d377 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 9) d377 = true := rfl
private def d358_l9 : List DesubTree := d377 :: d358_l10
private theorem d358_l9_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 9 d358_l9 = true := checkDesubChildren_cons_of d377_ok d358_l10_ok
private def d378_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 8) 1 F 2 d378_tl = true := rfl
private def d379_tl : List DesubTree := []
private theorem d379_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 11 d379_tl = true := rfl
private def d380_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d380_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d380_tl = true := rfl
private def d381 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d381 = true := rfl
private def d380_l1 : List DesubTree := d381 :: d380_tl
private theorem d380_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d380_l1 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d382 : DesubTree := (DG 0 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d382 = true := rfl
private def d380_l0 : List DesubTree := d382 :: d380_l1
private theorem d380_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d380_l0 = true := checkDesubChildren_cons_of d382_ok d380_l1_ok
private def d380 : DesubTree := BP 0 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 10) d380 = true := checkDesubTree_branchP_of rfl d380_l0_ok
private def d379_l10 : List DesubTree := d380 :: d379_tl
private theorem d379_l10_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 10 d379_l10 = true := checkDesubChildren_cons_of d380_ok d379_tl_ok
private def d383 : DesubTree := (DG 5 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 9) d383 = true := rfl
private def d379_l9 : List DesubTree := d383 :: d379_l10
private theorem d379_l9_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 9 d379_l9 = true := checkDesubChildren_cons_of d383_ok d379_l10_ok
private def d384_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d384_tl = true := rfl
private def d385 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d385 = true := rfl
private def d384_l1 : List DesubTree := d385 :: d384_tl
private theorem d384_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d384_l1 = true := checkDesubChildren_cons_of d385_ok d384_tl_ok
private def d386 : DesubTree := (DG 0 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2153 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d386 = true := rfl
private def d384_l0 : List DesubTree := d386 :: d384_l1
private theorem d384_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d384_l0 = true := checkDesubChildren_cons_of d386_ok d384_l1_ok
private def d384 : DesubTree := BP 0 d384_l0
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 8) d384 = true := checkDesubTree_branchP_of rfl d384_l0_ok
private def d379_l8 : List DesubTree := d384 :: d379_l9
private theorem d379_l8_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 8 d379_l8 = true := checkDesubChildren_cons_of d384_ok d379_l9_ok
private def d387 : DesubTree := (DG 5 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 7) d387 = true := rfl
private def d379_l7 : List DesubTree := d387 :: d379_l8
private theorem d379_l7_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 7 d379_l7 = true := checkDesubChildren_cons_of d387_ok d379_l8_ok
private def d388 : DesubTree := (DG 5 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 6) d388 = true := rfl
private def d379_l6 : List DesubTree := d388 :: d379_l7
private theorem d379_l6_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 6 d379_l6 = true := checkDesubChildren_cons_of d388_ok d379_l7_ok
private def d389 : DesubTree := (DG 5 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 5) d389 = true := rfl
private def d379_l5 : List DesubTree := d389 :: d379_l6
private theorem d379_l5_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 5 d379_l5 = true := checkDesubChildren_cons_of d389_ok d379_l6_ok
private def d390 : DesubTree := (DG 5 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 4) d390 = true := rfl
private def d379_l4 : List DesubTree := d390 :: d379_l5
private theorem d379_l4_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 4 d379_l4 = true := checkDesubChildren_cons_of d390_ok d379_l5_ok
private def d391 : DesubTree := (DG 5 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 3) d391 = true := rfl
private def d379_l3 : List DesubTree := d391 :: d379_l4
private theorem d379_l3_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 3 d379_l3 = true := checkDesubChildren_cons_of d391_ok d379_l4_ok
private def d392 : DesubTree := (DG 5 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 2) d392 = true := rfl
private def d379_l2 : List DesubTree := d392 :: d379_l3
private theorem d379_l2_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 2 d379_l2 = true := checkDesubChildren_cons_of d392_ok d379_l3_ok
private def d393 : DesubTree := (DG 5 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 1) d393 = true := rfl
private def d379_l1 : List DesubTree := d393 :: d379_l2
private theorem d379_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 1 d379_l1 = true := checkDesubChildren_cons_of d393_ok d379_l2_ok
private def d394 : DesubTree := (DG 5 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2153 (((A0.setS 0 8).setP 1 1).setS 2 0) d394 = true := rfl
private def d379_l0 : List DesubTree := d394 :: d379_l1
private theorem d379_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) 2 T 0 d379_l0 = true := checkDesubChildren_cons_of d394_ok d379_l1_ok
private def d379 : DesubTree := BS 2 d379_l0
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 1) d379 = true := checkDesubTree_branchS_of rfl d379_l0_ok
private def d378_l1 : List DesubTree := d379 :: d378_tl
private theorem d378_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 8) 1 F 1 d378_l1 = true := checkDesubChildren_cons_of d379_ok d378_tl_ok
private def d395 : DesubTree := (DG 1 1)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2153 ((A0.setS 0 8).setP 1 0) d395 = true := rfl
private def d378_l0 : List DesubTree := d395 :: d378_l1
private theorem d378_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 (A0.setS 0 8) 1 F 0 d378_l0 = true := checkDesubChildren_cons_of d395_ok d378_l1_ok
private def d378 : DesubTree := BP 1 d378_l0
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 8) d378 = true := checkDesubTree_branchP_of rfl d378_l0_ok
private def d358_l8 : List DesubTree := d378 :: d358_l9
private theorem d358_l8_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 8 d358_l8 = true := checkDesubChildren_cons_of d378_ok d358_l9_ok
private def d396 : DesubTree := (DL 0)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 7) d396 = true := rfl
private def d358_l7 : List DesubTree := d396 :: d358_l8
private theorem d358_l7_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 7 d358_l7 = true := checkDesubChildren_cons_of d396_ok d358_l8_ok
private def d397 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 6) d397 = true := rfl
private def d358_l6 : List DesubTree := d397 :: d358_l7
private theorem d358_l6_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 6 d358_l6 = true := checkDesubChildren_cons_of d397_ok d358_l7_ok
private def d398 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 5) d398 = true := rfl
private def d358_l5 : List DesubTree := d398 :: d358_l6
private theorem d358_l5_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 5 d358_l5 = true := checkDesubChildren_cons_of d398_ok d358_l6_ok
private def d399 : DesubTree := (DL 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 4) d399 = true := rfl
private def d358_l4 : List DesubTree := d399 :: d358_l5
private theorem d358_l4_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 4 d358_l4 = true := checkDesubChildren_cons_of d399_ok d358_l5_ok
private def d400 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 3) d400 = true := rfl
private def d358_l3 : List DesubTree := d400 :: d358_l4
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 3 d358_l3 = true := checkDesubChildren_cons_of d400_ok d358_l4_ok
private def d401 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 2) d401 = true := rfl
private def d358_l2 : List DesubTree := d401 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 2 d358_l2 = true := checkDesubChildren_cons_of d401_ok d358_l3_ok
private def d402 : DesubTree := (DL 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 1) d402 = true := rfl
private def d358_l1 : List DesubTree := d402 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 1 d358_l1 = true := checkDesubChildren_cons_of d402_ok d358_l2_ok
private def d403 : DesubTree := (DL 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2153 (A0.setS 0 0) d403 = true := rfl
private def d358_l0 : List DesubTree := d403 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl st_2153 A0 0 T 0 d358_l0 = true := checkDesubChildren_cons_of d403_ok d358_l1_ok
private def d358 : DesubTree := BS 0 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2153 A0 d358 = true := checkDesubTree_branchS_of rfl d358_l0_ok
private theorem st_2153_ok : ∃ st mv, certSigmaS1Tbl.get 2153 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2153) (mv := MD d358) rfl (checkSigmaMove_desub_of rfl d358_ok)

private def st_2154 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d404_tl : List DesubTree := []
private theorem d404_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 11 d404_tl = true := rfl
private def d405_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d405_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 10) 1 F 2 d405_tl = true := rfl
private def d406_tl : List DesubTree := []
private theorem d406_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 11 d406_tl = true := rfl
private def d407_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d407_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d407_tl = true := rfl
private def d408 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d408 = true := rfl
private def d407_l1 : List DesubTree := d408 :: d407_tl
private theorem d407_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d407_l1 = true := checkDesubChildren_cons_of d408_ok d407_tl_ok
private def d409 : DesubTree := (DG 0 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d409 = true := rfl
private def d407_l0 : List DesubTree := d409 :: d407_l1
private theorem d407_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d407_l0 = true := checkDesubChildren_cons_of d409_ok d407_l1_ok
private def d407 : DesubTree := BP 0 d407_l0
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 10) d407 = true := checkDesubTree_branchP_of rfl d407_l0_ok
private def d406_l10 : List DesubTree := d407 :: d406_tl
private theorem d406_l10_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 10 d406_l10 = true := checkDesubChildren_cons_of d407_ok d406_tl_ok
private def d410 : DesubTree := (DG 5 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 9) d410 = true := rfl
private def d406_l9 : List DesubTree := d410 :: d406_l10
private theorem d406_l9_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 9 d406_l9 = true := checkDesubChildren_cons_of d410_ok d406_l10_ok
private def d411_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d411_tl = true := rfl
private def d412 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d412 = true := rfl
private def d411_l1 : List DesubTree := d412 :: d411_tl
private theorem d411_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d411_l1 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d413 : DesubTree := (DG 0 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d413 = true := rfl
private def d411_l0 : List DesubTree := d413 :: d411_l1
private theorem d411_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d411_l0 = true := checkDesubChildren_cons_of d413_ok d411_l1_ok
private def d411 : DesubTree := BP 0 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 8) d411 = true := checkDesubTree_branchP_of rfl d411_l0_ok
private def d406_l8 : List DesubTree := d411 :: d406_l9
private theorem d406_l8_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 8 d406_l8 = true := checkDesubChildren_cons_of d411_ok d406_l9_ok
private def d414 : DesubTree := (DG 5 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 7) d414 = true := rfl
private def d406_l7 : List DesubTree := d414 :: d406_l8
private theorem d406_l7_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 7 d406_l7 = true := checkDesubChildren_cons_of d414_ok d406_l8_ok
private def d415 : DesubTree := (DG 5 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 6) d415 = true := rfl
private def d406_l6 : List DesubTree := d415 :: d406_l7
private theorem d406_l6_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 6 d406_l6 = true := checkDesubChildren_cons_of d415_ok d406_l7_ok
private def d416 : DesubTree := (DG 5 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 5) d416 = true := rfl
private def d406_l5 : List DesubTree := d416 :: d406_l6
private theorem d406_l5_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 5 d406_l5 = true := checkDesubChildren_cons_of d416_ok d406_l6_ok
private def d417 : DesubTree := (DG 5 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 4) d417 = true := rfl
private def d406_l4 : List DesubTree := d417 :: d406_l5
private theorem d406_l4_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 4 d406_l4 = true := checkDesubChildren_cons_of d417_ok d406_l5_ok
private def d418 : DesubTree := (DG 5 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 3) d418 = true := rfl
private def d406_l3 : List DesubTree := d418 :: d406_l4
private theorem d406_l3_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 3 d406_l3 = true := checkDesubChildren_cons_of d418_ok d406_l4_ok
private def d419 : DesubTree := (DG 5 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 2) d419 = true := rfl
private def d406_l2 : List DesubTree := d419 :: d406_l3
private theorem d406_l2_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 2 d406_l2 = true := checkDesubChildren_cons_of d419_ok d406_l3_ok
private def d420 : DesubTree := (DG 5 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 1) d420 = true := rfl
private def d406_l1 : List DesubTree := d420 :: d406_l2
private theorem d406_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 1 d406_l1 = true := checkDesubChildren_cons_of d420_ok d406_l2_ok
private def d421 : DesubTree := (DG 5 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 10).setP 1 1).setS 2 0) d421 = true := rfl
private def d406_l0 : List DesubTree := d421 :: d406_l1
private theorem d406_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) 2 T 0 d406_l0 = true := checkDesubChildren_cons_of d421_ok d406_l1_ok
private def d406 : DesubTree := BS 2 d406_l0
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 1) d406 = true := checkDesubTree_branchS_of rfl d406_l0_ok
private def d405_l1 : List DesubTree := d406 :: d405_tl
private theorem d405_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 10) 1 F 1 d405_l1 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d422 : DesubTree := (DG 1 1)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2154 ((A0.setS 0 10).setP 1 0) d422 = true := rfl
private def d405_l0 : List DesubTree := d422 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 10) 1 F 0 d405_l0 = true := checkDesubChildren_cons_of d422_ok d405_l1_ok
private def d405 : DesubTree := BP 1 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 10) d405 = true := checkDesubTree_branchP_of rfl d405_l0_ok
private def d404_l10 : List DesubTree := d405 :: d404_tl
private theorem d404_l10_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 10 d404_l10 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d423 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 9) d423 = true := rfl
private def d404_l9 : List DesubTree := d423 :: d404_l10
private theorem d404_l9_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 9 d404_l9 = true := checkDesubChildren_cons_of d423_ok d404_l10_ok
private def d424_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d424_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 8) 1 F 2 d424_tl = true := rfl
private def d425_tl : List DesubTree := []
private theorem d425_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 11 d425_tl = true := rfl
private def d426_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d426_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d426_tl = true := rfl
private def d427 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d427 = true := rfl
private def d426_l1 : List DesubTree := d427 :: d426_tl
private theorem d426_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d426_l1 = true := checkDesubChildren_cons_of d427_ok d426_tl_ok
private def d428 : DesubTree := (DG 0 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d428 = true := rfl
private def d426_l0 : List DesubTree := d428 :: d426_l1
private theorem d426_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d426_l0 = true := checkDesubChildren_cons_of d428_ok d426_l1_ok
private def d426 : DesubTree := BP 0 d426_l0
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 10) d426 = true := checkDesubTree_branchP_of rfl d426_l0_ok
private def d425_l10 : List DesubTree := d426 :: d425_tl
private theorem d425_l10_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 10 d425_l10 = true := checkDesubChildren_cons_of d426_ok d425_tl_ok
private def d429 : DesubTree := (DG 5 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 9) d429 = true := rfl
private def d425_l9 : List DesubTree := d429 :: d425_l10
private theorem d425_l9_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 9 d425_l9 = true := checkDesubChildren_cons_of d429_ok d425_l10_ok
private def d430_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d430_tl = true := rfl
private def d431 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d431 = true := rfl
private def d430_l1 : List DesubTree := d431 :: d430_tl
private theorem d430_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d430_l1 = true := checkDesubChildren_cons_of d431_ok d430_tl_ok
private def d432 : DesubTree := (DG 0 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2154 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d432 = true := rfl
private def d430_l0 : List DesubTree := d432 :: d430_l1
private theorem d430_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d430_l0 = true := checkDesubChildren_cons_of d432_ok d430_l1_ok
private def d430 : DesubTree := BP 0 d430_l0
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 8) d430 = true := checkDesubTree_branchP_of rfl d430_l0_ok
private def d425_l8 : List DesubTree := d430 :: d425_l9
private theorem d425_l8_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 8 d425_l8 = true := checkDesubChildren_cons_of d430_ok d425_l9_ok
private def d433 : DesubTree := (DG 5 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 7) d433 = true := rfl
private def d425_l7 : List DesubTree := d433 :: d425_l8
private theorem d425_l7_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 7 d425_l7 = true := checkDesubChildren_cons_of d433_ok d425_l8_ok
private def d434 : DesubTree := (DG 5 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 6) d434 = true := rfl
private def d425_l6 : List DesubTree := d434 :: d425_l7
private theorem d425_l6_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 6 d425_l6 = true := checkDesubChildren_cons_of d434_ok d425_l7_ok
private def d435 : DesubTree := (DG 5 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 5) d435 = true := rfl
private def d425_l5 : List DesubTree := d435 :: d425_l6
private theorem d425_l5_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 5 d425_l5 = true := checkDesubChildren_cons_of d435_ok d425_l6_ok
private def d436 : DesubTree := (DG 5 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 4) d436 = true := rfl
private def d425_l4 : List DesubTree := d436 :: d425_l5
private theorem d425_l4_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 4 d425_l4 = true := checkDesubChildren_cons_of d436_ok d425_l5_ok
private def d437 : DesubTree := (DG 5 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 3) d437 = true := rfl
private def d425_l3 : List DesubTree := d437 :: d425_l4
private theorem d425_l3_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 3 d425_l3 = true := checkDesubChildren_cons_of d437_ok d425_l4_ok
private def d438 : DesubTree := (DG 5 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 2) d438 = true := rfl
private def d425_l2 : List DesubTree := d438 :: d425_l3
private theorem d425_l2_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 2 d425_l2 = true := checkDesubChildren_cons_of d438_ok d425_l3_ok
private def d439 : DesubTree := (DG 5 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 1) d439 = true := rfl
private def d425_l1 : List DesubTree := d439 :: d425_l2
private theorem d425_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 1 d425_l1 = true := checkDesubChildren_cons_of d439_ok d425_l2_ok
private def d440 : DesubTree := (DG 5 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2154 (((A0.setS 0 8).setP 1 1).setS 2 0) d440 = true := rfl
private def d425_l0 : List DesubTree := d440 :: d425_l1
private theorem d425_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) 2 T 0 d425_l0 = true := checkDesubChildren_cons_of d440_ok d425_l1_ok
private def d425 : DesubTree := BS 2 d425_l0
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 1) d425 = true := checkDesubTree_branchS_of rfl d425_l0_ok
private def d424_l1 : List DesubTree := d425 :: d424_tl
private theorem d424_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 8) 1 F 1 d424_l1 = true := checkDesubChildren_cons_of d425_ok d424_tl_ok
private def d441 : DesubTree := (DG 1 1)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2154 ((A0.setS 0 8).setP 1 0) d441 = true := rfl
private def d424_l0 : List DesubTree := d441 :: d424_l1
private theorem d424_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 (A0.setS 0 8) 1 F 0 d424_l0 = true := checkDesubChildren_cons_of d441_ok d424_l1_ok
private def d424 : DesubTree := BP 1 d424_l0
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 8) d424 = true := checkDesubTree_branchP_of rfl d424_l0_ok
private def d404_l8 : List DesubTree := d424 :: d404_l9
private theorem d404_l8_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 8 d404_l8 = true := checkDesubChildren_cons_of d424_ok d404_l9_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 7) d442 = true := rfl
private def d404_l7 : List DesubTree := d442 :: d404_l8
private theorem d404_l7_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 7 d404_l7 = true := checkDesubChildren_cons_of d442_ok d404_l8_ok
private def d443 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 6) d443 = true := rfl
private def d404_l6 : List DesubTree := d443 :: d404_l7
private theorem d404_l6_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 6 d404_l6 = true := checkDesubChildren_cons_of d443_ok d404_l7_ok
private def d444 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 5) d444 = true := rfl
private def d404_l5 : List DesubTree := d444 :: d404_l6
private theorem d404_l5_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 5 d404_l5 = true := checkDesubChildren_cons_of d444_ok d404_l6_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 4) d445 = true := rfl
private def d404_l4 : List DesubTree := d445 :: d404_l5
private theorem d404_l4_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 4 d404_l4 = true := checkDesubChildren_cons_of d445_ok d404_l5_ok
private def d446 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 3) d446 = true := rfl
private def d404_l3 : List DesubTree := d446 :: d404_l4
private theorem d404_l3_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 3 d404_l3 = true := checkDesubChildren_cons_of d446_ok d404_l4_ok
private def d447 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 2) d447 = true := rfl
private def d404_l2 : List DesubTree := d447 :: d404_l3
private theorem d404_l2_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 2 d404_l2 = true := checkDesubChildren_cons_of d447_ok d404_l3_ok
private def d448 : DesubTree := (DL 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 1) d448 = true := rfl
private def d404_l1 : List DesubTree := d448 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 1 d404_l1 = true := checkDesubChildren_cons_of d448_ok d404_l2_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2154 (A0.setS 0 0) d449 = true := rfl
private def d404_l0 : List DesubTree := d449 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS1Tbl st_2154 A0 0 T 0 d404_l0 = true := checkDesubChildren_cons_of d449_ok d404_l1_ok
private def d404 : DesubTree := BS 0 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2154 A0 d404 = true := checkDesubTree_branchS_of rfl d404_l0_ok
private theorem st_2154_ok : ∃ st mv, certSigmaS1Tbl.get 2154 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2154) (mv := MD d404) rfl (checkSigmaMove_desub_of rfl d404_ok)

private def st_2155 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d450_tl : List DesubTree := []
private theorem d450_tl_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 11 d450_tl = true := rfl
private def d451_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d451_tl_ok : checkDesubChildren certSigmaS1Tbl st_2155 (A0.setS 0 10) 1 F 2 d451_tl = true := rfl
private def d452_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(BP 2 [(DG 2 1),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d452_tl_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 9 d452_tl = true := rfl
private def d453 : DesubTree := (BP 0 [(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 8 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 8) d453 = true := rfl
private def d452_l8 : List DesubTree := d453 :: d452_tl
private theorem d452_l8_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 8 d452_l8 = true := checkDesubChildren_cons_of d453_ok d452_tl_ok
private def d454 : DesubTree := (DG 5 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 7) d454 = true := rfl
private def d452_l7 : List DesubTree := d454 :: d452_l8
private theorem d452_l7_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 7 d452_l7 = true := checkDesubChildren_cons_of d454_ok d452_l8_ok
private def d455 : DesubTree := (DG 5 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 6) d455 = true := rfl
private def d452_l6 : List DesubTree := d455 :: d452_l7
private theorem d452_l6_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 6 d452_l6 = true := checkDesubChildren_cons_of d455_ok d452_l7_ok
private def d456 : DesubTree := (DG 5 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 5) d456 = true := rfl
private def d452_l5 : List DesubTree := d456 :: d452_l6
private theorem d452_l5_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 5 d452_l5 = true := checkDesubChildren_cons_of d456_ok d452_l6_ok
private def d457 : DesubTree := (DG 5 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 4) d457 = true := rfl
private def d452_l4 : List DesubTree := d457 :: d452_l5
private theorem d452_l4_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 4 d452_l4 = true := checkDesubChildren_cons_of d457_ok d452_l5_ok
private def d458 : DesubTree := (DG 5 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 3) d458 = true := rfl
private def d452_l3 : List DesubTree := d458 :: d452_l4
private theorem d452_l3_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 3 d452_l3 = true := checkDesubChildren_cons_of d458_ok d452_l4_ok
private def d459 : DesubTree := (DG 5 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 2) d459 = true := rfl
private def d452_l2 : List DesubTree := d459 :: d452_l3
private theorem d452_l2_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 2 d452_l2 = true := checkDesubChildren_cons_of d459_ok d452_l3_ok
private def d460 : DesubTree := (DG 5 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 1) d460 = true := rfl
private def d452_l1 : List DesubTree := d460 :: d452_l2
private theorem d452_l1_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 1 d452_l1 = true := checkDesubChildren_cons_of d460_ok d452_l2_ok
private def d461 : DesubTree := (DG 5 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2155 (((A0.setS 0 10).setP 1 1).setS 2 0) d461 = true := rfl
private def d452_l0 : List DesubTree := d461 :: d452_l1
private theorem d452_l0_ok : checkDesubChildren certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) 2 T 0 d452_l0 = true := checkDesubChildren_cons_of d461_ok d452_l1_ok
private def d452 : DesubTree := BS 2 d452_l0
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 1) d452 = true := checkDesubTree_branchS_of rfl d452_l0_ok
private def d451_l1 : List DesubTree := d452 :: d451_tl
private theorem d451_l1_ok : checkDesubChildren certSigmaS1Tbl st_2155 (A0.setS 0 10) 1 F 1 d451_l1 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d462 : DesubTree := (DG 1 1)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2155 ((A0.setS 0 10).setP 1 0) d462 = true := rfl
private def d451_l0 : List DesubTree := d462 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS1Tbl st_2155 (A0.setS 0 10) 1 F 0 d451_l0 = true := checkDesubChildren_cons_of d462_ok d451_l1_ok
private def d451 : DesubTree := BP 1 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 10) d451 = true := checkDesubTree_branchP_of rfl d451_l0_ok
private def d450_l10 : List DesubTree := d451 :: d450_tl
private theorem d450_l10_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 10 d450_l10 = true := checkDesubChildren_cons_of d451_ok d450_tl_ok
private def d463 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 9) d463 = true := rfl
private def d450_l9 : List DesubTree := d463 :: d450_l10
private theorem d450_l9_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 9 d450_l9 = true := checkDesubChildren_cons_of d463_ok d450_l10_ok
private def d464 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 8) d464 = true := rfl
private def d450_l8 : List DesubTree := d464 :: d450_l9
private theorem d450_l8_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 8 d450_l8 = true := checkDesubChildren_cons_of d464_ok d450_l9_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 7) d465 = true := rfl
private def d450_l7 : List DesubTree := d465 :: d450_l8
private theorem d450_l7_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 7 d450_l7 = true := checkDesubChildren_cons_of d465_ok d450_l8_ok
private def d466 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 6) d466 = true := rfl
private def d450_l6 : List DesubTree := d466 :: d450_l7
private theorem d450_l6_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 6 d450_l6 = true := checkDesubChildren_cons_of d466_ok d450_l7_ok
private def d467 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 5) d467 = true := rfl
private def d450_l5 : List DesubTree := d467 :: d450_l6
private theorem d450_l5_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 5 d450_l5 = true := checkDesubChildren_cons_of d467_ok d450_l6_ok
private def d468 : DesubTree := (DL 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 4) d468 = true := rfl
private def d450_l4 : List DesubTree := d468 :: d450_l5
private theorem d450_l4_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 4 d450_l4 = true := checkDesubChildren_cons_of d468_ok d450_l5_ok
private def d469 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 3) d469 = true := rfl
private def d450_l3 : List DesubTree := d469 :: d450_l4
private theorem d450_l3_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 3 d450_l3 = true := checkDesubChildren_cons_of d469_ok d450_l4_ok
private def d470 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 2) d470 = true := rfl
private def d450_l2 : List DesubTree := d470 :: d450_l3
private theorem d450_l2_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 2 d450_l2 = true := checkDesubChildren_cons_of d470_ok d450_l3_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 1) d471 = true := rfl
private def d450_l1 : List DesubTree := d471 :: d450_l2
private theorem d450_l1_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 1 d450_l1 = true := checkDesubChildren_cons_of d471_ok d450_l2_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2155 (A0.setS 0 0) d472 = true := rfl
private def d450_l0 : List DesubTree := d472 :: d450_l1
private theorem d450_l0_ok : checkDesubChildren certSigmaS1Tbl st_2155 A0 0 T 0 d450_l0 = true := checkDesubChildren_cons_of d472_ok d450_l1_ok
private def d450 : DesubTree := BS 0 d450_l0
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2155 A0 d450 = true := checkDesubTree_branchS_of rfl d450_l0_ok
private theorem st_2155_ok : ∃ st mv, certSigmaS1Tbl.get 2155 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2155) (mv := MD d450) rfl (checkSigmaMove_desub_of rfl d450_ok)

private def st_2156 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d473_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d473_tl_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 10 d473_tl = true := rfl
private def d474_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS1Tbl st_2156 (A0.setS 0 9) 1 F 4 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS1Tbl st_2156 ((A0.setS 0 9).setP 1 3) 2 T 0 d475_tl = true := rfl
private def d475 : DesubTree := BS 2 d475_tl
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2156 ((A0.setS 0 9).setP 1 3) d475 = true := checkDesubTree_branchS_of rfl d475_tl_ok
private def d474_l3 : List DesubTree := d475 :: d474_tl
private theorem d474_l3_ok : checkDesubChildren certSigmaS1Tbl st_2156 (A0.setS 0 9) 1 F 3 d474_l3 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (DG 1 1)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2156 ((A0.setS 0 9).setP 1 2) d476 = true := rfl
private def d474_l2 : List DesubTree := d476 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS1Tbl st_2156 (A0.setS 0 9) 1 F 2 d474_l2 = true := checkDesubChildren_cons_of d476_ok d474_l3_ok
private def d477 : DesubTree := (DG 1 1)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2156 ((A0.setS 0 9).setP 1 1) d477 = true := rfl
private def d474_l1 : List DesubTree := d477 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS1Tbl st_2156 (A0.setS 0 9) 1 F 1 d474_l1 = true := checkDesubChildren_cons_of d477_ok d474_l2_ok
private def d478 : DesubTree := (DG 1 1)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2156 ((A0.setS 0 9).setP 1 0) d478 = true := rfl
private def d474_l0 : List DesubTree := d478 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS1Tbl st_2156 (A0.setS 0 9) 1 F 0 d474_l0 = true := checkDesubChildren_cons_of d478_ok d474_l1_ok
private def d474 : DesubTree := BP 1 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 9) d474 = true := checkDesubTree_branchP_of rfl d474_l0_ok
private def d473_l9 : List DesubTree := d474 :: d473_tl
private theorem d473_l9_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 9 d473_l9 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d479 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 8) d479 = true := rfl
private def d473_l8 : List DesubTree := d479 :: d473_l9
private theorem d473_l8_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 8 d473_l8 = true := checkDesubChildren_cons_of d479_ok d473_l9_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 7) d480 = true := rfl
private def d473_l7 : List DesubTree := d480 :: d473_l8
private theorem d473_l7_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 7 d473_l7 = true := checkDesubChildren_cons_of d480_ok d473_l8_ok
private def d481 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 6) d481 = true := rfl
private def d473_l6 : List DesubTree := d481 :: d473_l7
private theorem d473_l6_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 6 d473_l6 = true := checkDesubChildren_cons_of d481_ok d473_l7_ok
private def d482 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 5) d482 = true := rfl
private def d473_l5 : List DesubTree := d482 :: d473_l6
private theorem d473_l5_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 5 d473_l5 = true := checkDesubChildren_cons_of d482_ok d473_l6_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 4) d483 = true := rfl
private def d473_l4 : List DesubTree := d483 :: d473_l5
private theorem d473_l4_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 4 d473_l4 = true := checkDesubChildren_cons_of d483_ok d473_l5_ok
private def d484 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 3) d484 = true := rfl
private def d473_l3 : List DesubTree := d484 :: d473_l4
private theorem d473_l3_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 3 d473_l3 = true := checkDesubChildren_cons_of d484_ok d473_l4_ok
private def d485 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 2) d485 = true := rfl
private def d473_l2 : List DesubTree := d485 :: d473_l3
private theorem d473_l2_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 2 d473_l2 = true := checkDesubChildren_cons_of d485_ok d473_l3_ok
private def d486 : DesubTree := (DL 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 1) d486 = true := rfl
private def d473_l1 : List DesubTree := d486 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 1 d473_l1 = true := checkDesubChildren_cons_of d486_ok d473_l2_ok
private def d487 : DesubTree := (DL 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2156 (A0.setS 0 0) d487 = true := rfl
private def d473_l0 : List DesubTree := d487 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS1Tbl st_2156 A0 0 T 0 d473_l0 = true := checkDesubChildren_cons_of d487_ok d473_l1_ok
private def d473 : DesubTree := BS 0 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2156 A0 d473 = true := checkDesubTree_branchS_of rfl d473_l0_ok
private theorem st_2156_ok : ∃ st mv, certSigmaS1Tbl.get 2156 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2156) (mv := MD d473) rfl (checkSigmaMove_desub_of rfl d473_ok)

private def st_2157 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 7)
private def d488_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 10 d488_tl = true := rfl
private def d489_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d489_tl_ok : checkDesubChildren certSigmaS1Tbl st_2157 (A0.setS 0 9) 1 F 4 d489_tl = true := rfl
private def d490_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]
private theorem d490_tl_ok : checkDesubChildren certSigmaS1Tbl st_2157 ((A0.setS 0 9).setP 1 3) 2 T 0 d490_tl = true := rfl
private def d490 : DesubTree := BS 2 d490_tl
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2157 ((A0.setS 0 9).setP 1 3) d490 = true := checkDesubTree_branchS_of rfl d490_tl_ok
private def d489_l3 : List DesubTree := d490 :: d489_tl
private theorem d489_l3_ok : checkDesubChildren certSigmaS1Tbl st_2157 (A0.setS 0 9) 1 F 3 d489_l3 = true := checkDesubChildren_cons_of d490_ok d489_tl_ok
private def d491 : DesubTree := (DG 1 1)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2157 ((A0.setS 0 9).setP 1 2) d491 = true := rfl
private def d489_l2 : List DesubTree := d491 :: d489_l3
private theorem d489_l2_ok : checkDesubChildren certSigmaS1Tbl st_2157 (A0.setS 0 9) 1 F 2 d489_l2 = true := checkDesubChildren_cons_of d491_ok d489_l3_ok
private def d492 : DesubTree := (DG 1 1)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2157 ((A0.setS 0 9).setP 1 1) d492 = true := rfl
private def d489_l1 : List DesubTree := d492 :: d489_l2
private theorem d489_l1_ok : checkDesubChildren certSigmaS1Tbl st_2157 (A0.setS 0 9) 1 F 1 d489_l1 = true := checkDesubChildren_cons_of d492_ok d489_l2_ok
private def d493 : DesubTree := (DG 1 1)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2157 ((A0.setS 0 9).setP 1 0) d493 = true := rfl
private def d489_l0 : List DesubTree := d493 :: d489_l1
private theorem d489_l0_ok : checkDesubChildren certSigmaS1Tbl st_2157 (A0.setS 0 9) 1 F 0 d489_l0 = true := checkDesubChildren_cons_of d493_ok d489_l1_ok
private def d489 : DesubTree := BP 1 d489_l0
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 9) d489 = true := checkDesubTree_branchP_of rfl d489_l0_ok
private def d488_l9 : List DesubTree := d489 :: d488_tl
private theorem d488_l9_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 9 d488_l9 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d494 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 8) d494 = true := rfl
private def d488_l8 : List DesubTree := d494 :: d488_l9
private theorem d488_l8_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 8 d488_l8 = true := checkDesubChildren_cons_of d494_ok d488_l9_ok
private def d495 : DesubTree := (DL 0)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 7) d495 = true := rfl
private def d488_l7 : List DesubTree := d495 :: d488_l8
private theorem d488_l7_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 7 d488_l7 = true := checkDesubChildren_cons_of d495_ok d488_l8_ok
private def d496 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 6) d496 = true := rfl
private def d488_l6 : List DesubTree := d496 :: d488_l7
private theorem d488_l6_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 6 d488_l6 = true := checkDesubChildren_cons_of d496_ok d488_l7_ok
private def d497 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 5) d497 = true := rfl
private def d488_l5 : List DesubTree := d497 :: d488_l6
private theorem d488_l5_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 5 d488_l5 = true := checkDesubChildren_cons_of d497_ok d488_l6_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 4) d498 = true := rfl
private def d488_l4 : List DesubTree := d498 :: d488_l5
private theorem d488_l4_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 4 d488_l4 = true := checkDesubChildren_cons_of d498_ok d488_l5_ok
private def d499 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 3) d499 = true := rfl
private def d488_l3 : List DesubTree := d499 :: d488_l4
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 3 d488_l3 = true := checkDesubChildren_cons_of d499_ok d488_l4_ok
private def d500 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 2) d500 = true := rfl
private def d488_l2 : List DesubTree := d500 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 2 d488_l2 = true := checkDesubChildren_cons_of d500_ok d488_l3_ok
private def d501 : DesubTree := (DL 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 1) d501 = true := rfl
private def d488_l1 : List DesubTree := d501 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 1 d488_l1 = true := checkDesubChildren_cons_of d501_ok d488_l2_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2157 (A0.setS 0 0) d502 = true := rfl
private def d488_l0 : List DesubTree := d502 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl st_2157 A0 0 T 0 d488_l0 = true := checkDesubChildren_cons_of d502_ok d488_l1_ok
private def d488 : DesubTree := BS 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2157 A0 d488 = true := checkDesubTree_branchS_of rfl d488_l0_ok
private theorem st_2157_ok : ∃ st mv, certSigmaS1Tbl.get 2157 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2157) (mv := MD d488) rfl (checkSigmaMove_desub_of rfl d488_ok)

private def st_2158 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d503_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d503_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 10 d503_tl = true := rfl
private def d504 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 9) d504 = true := rfl
private def d503_l9 : List DesubTree := d504 :: d503_tl
private theorem d503_l9_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 9 d503_l9 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 8) d505 = true := rfl
private def d503_l8 : List DesubTree := d505 :: d503_l9
private theorem d503_l8_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 8 d503_l8 = true := checkDesubChildren_cons_of d505_ok d503_l9_ok
private def d506 : DesubTree := (DL 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 7) d506 = true := rfl
private def d503_l7 : List DesubTree := d506 :: d503_l8
private theorem d503_l7_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 7 d503_l7 = true := checkDesubChildren_cons_of d506_ok d503_l8_ok
private def d507 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 6) d507 = true := rfl
private def d503_l6 : List DesubTree := d507 :: d503_l7
private theorem d503_l6_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 6 d503_l6 = true := checkDesubChildren_cons_of d507_ok d503_l7_ok
private def d508_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (A0.setS 0 5) 1 F 1 d508_tl = true := rfl
private def d509_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d509_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 6 d509_tl = true := rfl
private def d510_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d510_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d510_tl = true := rfl
private def d511 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2158 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d511 = true := rfl
private def d510_l0 : List DesubTree := d511 :: d510_tl
private theorem d510_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d510_l0 = true := checkDesubChildren_cons_of d511_ok d510_tl_ok
private def d510 : DesubTree := BP 0 d510_l0
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 5) d510 = true := checkDesubTree_branchP_of rfl d510_l0_ok
private def d509_l5 : List DesubTree := d510 :: d509_tl
private theorem d509_l5_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 5 d509_l5 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d512 : DesubTree := (DG 5 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 4) d512 = true := rfl
private def d509_l4 : List DesubTree := d512 :: d509_l5
private theorem d509_l4_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 4 d509_l4 = true := checkDesubChildren_cons_of d512_ok d509_l5_ok
private def d513_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d513_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d513_tl = true := rfl
private def d514 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2158 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d514 = true := rfl
private def d513_l0 : List DesubTree := d514 :: d513_tl
private theorem d513_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d513_l0 = true := checkDesubChildren_cons_of d514_ok d513_tl_ok
private def d513 : DesubTree := BP 0 d513_l0
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 3) d513 = true := checkDesubTree_branchP_of rfl d513_l0_ok
private def d509_l3 : List DesubTree := d513 :: d509_l4
private theorem d509_l3_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 3 d509_l3 = true := checkDesubChildren_cons_of d513_ok d509_l4_ok
private def d515 : DesubTree := (DG 5 0)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 2) d515 = true := rfl
private def d509_l2 : List DesubTree := d515 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 2 d509_l2 = true := checkDesubChildren_cons_of d515_ok d509_l3_ok
private def d516 : DesubTree := (DG 5 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 1) d516 = true := rfl
private def d509_l1 : List DesubTree := d516 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 1 d509_l1 = true := checkDesubChildren_cons_of d516_ok d509_l2_ok
private def d517 : DesubTree := (DG 5 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 5).setP 1 0).setS 2 0) d517 = true := rfl
private def d509_l0 : List DesubTree := d517 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) 2 T 0 d509_l0 = true := checkDesubChildren_cons_of d517_ok d509_l1_ok
private def d509 : DesubTree := BS 2 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2158 ((A0.setS 0 5).setP 1 0) d509 = true := checkDesubTree_branchS_of rfl d509_l0_ok
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (A0.setS 0 5) 1 F 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BP 1 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 5) d508 = true := checkDesubTree_branchP_of rfl d508_l0_ok
private def d503_l5 : List DesubTree := d508 :: d503_l6
private theorem d503_l5_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 5 d503_l5 = true := checkDesubChildren_cons_of d508_ok d503_l6_ok
private def d518 : DesubTree := (DL 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 4) d518 = true := rfl
private def d503_l4 : List DesubTree := d518 :: d503_l5
private theorem d503_l4_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 4 d503_l4 = true := checkDesubChildren_cons_of d518_ok d503_l5_ok
private def d519_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d519_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (A0.setS 0 3) 1 F 1 d519_tl = true := rfl
private def d520_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 6 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d521_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d521_tl = true := rfl
private def d522 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2158 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d522 = true := rfl
private def d521_l0 : List DesubTree := d522 :: d521_tl
private theorem d521_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d521_l0 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d521 : DesubTree := BP 0 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 5) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l5 : List DesubTree := d521 :: d520_tl
private theorem d520_l5_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 5 d520_l5 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d523 : DesubTree := (DG 5 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 4) d523 = true := rfl
private def d520_l4 : List DesubTree := d523 :: d520_l5
private theorem d520_l4_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 4 d520_l4 = true := checkDesubChildren_cons_of d523_ok d520_l5_ok
private def d524_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d524_tl_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d524_tl = true := rfl
private def d525 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2158 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d525 = true := rfl
private def d524_l0 : List DesubTree := d525 :: d524_tl
private theorem d524_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d524_l0 = true := checkDesubChildren_cons_of d525_ok d524_tl_ok
private def d524 : DesubTree := BP 0 d524_l0
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 3) d524 = true := checkDesubTree_branchP_of rfl d524_l0_ok
private def d520_l3 : List DesubTree := d524 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 3 d520_l3 = true := checkDesubChildren_cons_of d524_ok d520_l4_ok
private def d526 : DesubTree := (DG 5 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 2) d526 = true := rfl
private def d520_l2 : List DesubTree := d526 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 2 d520_l2 = true := checkDesubChildren_cons_of d526_ok d520_l3_ok
private def d527 : DesubTree := (DG 5 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 1) d527 = true := rfl
private def d520_l1 : List DesubTree := d527 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 1 d520_l1 = true := checkDesubChildren_cons_of d527_ok d520_l2_ok
private def d528 : DesubTree := (DG 5 0)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2158 (((A0.setS 0 3).setP 1 0).setS 2 0) d528 = true := rfl
private def d520_l0 : List DesubTree := d528 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) 2 T 0 d520_l0 = true := checkDesubChildren_cons_of d528_ok d520_l1_ok
private def d520 : DesubTree := BS 2 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2158 ((A0.setS 0 3).setP 1 0) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d519_l0 : List DesubTree := d520 :: d519_tl
private theorem d519_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 (A0.setS 0 3) 1 F 0 d519_l0 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d519 : DesubTree := BP 1 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 3) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d503_l3 : List DesubTree := d519 :: d503_l4
private theorem d503_l3_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 3 d503_l3 = true := checkDesubChildren_cons_of d519_ok d503_l4_ok
private def d529 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 2) d529 = true := rfl
private def d503_l2 : List DesubTree := d529 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 2 d503_l2 = true := checkDesubChildren_cons_of d529_ok d503_l3_ok
private def d530 : DesubTree := (DL 0)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 1) d530 = true := rfl
private def d503_l1 : List DesubTree := d530 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 1 d503_l1 = true := checkDesubChildren_cons_of d530_ok d503_l2_ok
private def d531 : DesubTree := (DL 0)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2158 (A0.setS 0 0) d531 = true := rfl
private def d503_l0 : List DesubTree := d531 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS1Tbl st_2158 A0 0 T 0 d503_l0 = true := checkDesubChildren_cons_of d531_ok d503_l1_ok
private def d503 : DesubTree := BS 0 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2158 A0 d503 = true := checkDesubTree_branchS_of rfl d503_l0_ok
private theorem st_2158_ok : ∃ st mv, certSigmaS1Tbl.get 2158 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2158) (mv := MD d503) rfl (checkSigmaMove_desub_of rfl d503_ok)

private def st_2159 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d532_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d532_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 10 d532_tl = true := rfl
private def d533 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 9) d533 = true := rfl
private def d532_l9 : List DesubTree := d533 :: d532_tl
private theorem d532_l9_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 9 d532_l9 = true := checkDesubChildren_cons_of d533_ok d532_tl_ok
private def d534 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 8) d534 = true := rfl
private def d532_l8 : List DesubTree := d534 :: d532_l9
private theorem d532_l8_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 8 d532_l8 = true := checkDesubChildren_cons_of d534_ok d532_l9_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 7) d535 = true := rfl
private def d532_l7 : List DesubTree := d535 :: d532_l8
private theorem d532_l7_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 7 d532_l7 = true := checkDesubChildren_cons_of d535_ok d532_l8_ok
private def d536 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 6) d536 = true := rfl
private def d532_l6 : List DesubTree := d536 :: d532_l7
private theorem d532_l6_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 6 d532_l6 = true := checkDesubChildren_cons_of d536_ok d532_l7_ok
private def d537_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d537_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (A0.setS 0 5) 1 F 1 d537_tl = true := rfl
private def d538_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d538_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 6 d538_tl = true := rfl
private def d539_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d539_tl = true := rfl
private def d540 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2159 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d540 = true := rfl
private def d539_l0 : List DesubTree := d540 :: d539_tl
private theorem d539_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d539_l0 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d539 : DesubTree := BP 0 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 5) d539 = true := checkDesubTree_branchP_of rfl d539_l0_ok
private def d538_l5 : List DesubTree := d539 :: d538_tl
private theorem d538_l5_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 5 d538_l5 = true := checkDesubChildren_cons_of d539_ok d538_tl_ok
private def d541 : DesubTree := (DG 5 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 4) d541 = true := rfl
private def d538_l4 : List DesubTree := d541 :: d538_l5
private theorem d538_l4_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 4 d538_l4 = true := checkDesubChildren_cons_of d541_ok d538_l5_ok
private def d542_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d542_tl = true := rfl
private def d543 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2159 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d543 = true := rfl
private def d542_l0 : List DesubTree := d543 :: d542_tl
private theorem d542_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d542_l0 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d542 : DesubTree := BP 0 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 3) d542 = true := checkDesubTree_branchP_of rfl d542_l0_ok
private def d538_l3 : List DesubTree := d542 :: d538_l4
private theorem d538_l3_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 3 d538_l3 = true := checkDesubChildren_cons_of d542_ok d538_l4_ok
private def d544 : DesubTree := (DG 5 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 2) d544 = true := rfl
private def d538_l2 : List DesubTree := d544 :: d538_l3
private theorem d538_l2_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 2 d538_l2 = true := checkDesubChildren_cons_of d544_ok d538_l3_ok
private def d545 : DesubTree := (DG 5 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 1) d545 = true := rfl
private def d538_l1 : List DesubTree := d545 :: d538_l2
private theorem d538_l1_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 1 d538_l1 = true := checkDesubChildren_cons_of d545_ok d538_l2_ok
private def d546 : DesubTree := (DG 5 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 5).setP 1 0).setS 2 0) d546 = true := rfl
private def d538_l0 : List DesubTree := d546 :: d538_l1
private theorem d538_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) 2 T 0 d538_l0 = true := checkDesubChildren_cons_of d546_ok d538_l1_ok
private def d538 : DesubTree := BS 2 d538_l0
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2159 ((A0.setS 0 5).setP 1 0) d538 = true := checkDesubTree_branchS_of rfl d538_l0_ok
private def d537_l0 : List DesubTree := d538 :: d537_tl
private theorem d537_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (A0.setS 0 5) 1 F 0 d537_l0 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d537 : DesubTree := BP 1 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 5) d537 = true := checkDesubTree_branchP_of rfl d537_l0_ok
private def d532_l5 : List DesubTree := d537 :: d532_l6
private theorem d532_l5_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 5 d532_l5 = true := checkDesubChildren_cons_of d537_ok d532_l6_ok
private def d547 : DesubTree := (DL 0)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 4) d547 = true := rfl
private def d532_l4 : List DesubTree := d547 :: d532_l5
private theorem d532_l4_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 4 d532_l4 = true := checkDesubChildren_cons_of d547_ok d532_l5_ok
private def d548_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (A0.setS 0 3) 1 F 1 d548_tl = true := rfl
private def d549_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d549_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 6 d549_tl = true := rfl
private def d550_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d550_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d550_tl = true := rfl
private def d551 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2159 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d551 = true := rfl
private def d550_l0 : List DesubTree := d551 :: d550_tl
private theorem d550_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d550_l0 = true := checkDesubChildren_cons_of d551_ok d550_tl_ok
private def d550 : DesubTree := BP 0 d550_l0
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 5) d550 = true := checkDesubTree_branchP_of rfl d550_l0_ok
private def d549_l5 : List DesubTree := d550 :: d549_tl
private theorem d549_l5_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 5 d549_l5 = true := checkDesubChildren_cons_of d550_ok d549_tl_ok
private def d552 : DesubTree := (DG 5 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 4) d552 = true := rfl
private def d549_l4 : List DesubTree := d552 :: d549_l5
private theorem d549_l4_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 4 d549_l4 = true := checkDesubChildren_cons_of d552_ok d549_l5_ok
private def d553_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d553_tl_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d553_tl = true := rfl
private def d554 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2159 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d554 = true := rfl
private def d553_l0 : List DesubTree := d554 :: d553_tl
private theorem d553_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d553_l0 = true := checkDesubChildren_cons_of d554_ok d553_tl_ok
private def d553 : DesubTree := BP 0 d553_l0
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 3) d553 = true := checkDesubTree_branchP_of rfl d553_l0_ok
private def d549_l3 : List DesubTree := d553 :: d549_l4
private theorem d549_l3_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 3 d549_l3 = true := checkDesubChildren_cons_of d553_ok d549_l4_ok
private def d555 : DesubTree := (DG 5 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 2) d555 = true := rfl
private def d549_l2 : List DesubTree := d555 :: d549_l3
private theorem d549_l2_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 2 d549_l2 = true := checkDesubChildren_cons_of d555_ok d549_l3_ok
private def d556 : DesubTree := (DG 5 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 1) d556 = true := rfl
private def d549_l1 : List DesubTree := d556 :: d549_l2
private theorem d549_l1_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 1 d549_l1 = true := checkDesubChildren_cons_of d556_ok d549_l2_ok
private def d557 : DesubTree := (DG 5 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2159 (((A0.setS 0 3).setP 1 0).setS 2 0) d557 = true := rfl
private def d549_l0 : List DesubTree := d557 :: d549_l1
private theorem d549_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) 2 T 0 d549_l0 = true := checkDesubChildren_cons_of d557_ok d549_l1_ok
private def d549 : DesubTree := BS 2 d549_l0
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2159 ((A0.setS 0 3).setP 1 0) d549 = true := checkDesubTree_branchS_of rfl d549_l0_ok
private def d548_l0 : List DesubTree := d549 :: d548_tl
private theorem d548_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 (A0.setS 0 3) 1 F 0 d548_l0 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d548 : DesubTree := BP 1 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 3) d548 = true := checkDesubTree_branchP_of rfl d548_l0_ok
private def d532_l3 : List DesubTree := d548 :: d532_l4
private theorem d532_l3_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 3 d532_l3 = true := checkDesubChildren_cons_of d548_ok d532_l4_ok
private def d558 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 2) d558 = true := rfl
private def d532_l2 : List DesubTree := d558 :: d532_l3
private theorem d532_l2_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 2 d532_l2 = true := checkDesubChildren_cons_of d558_ok d532_l3_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 1) d559 = true := rfl
private def d532_l1 : List DesubTree := d559 :: d532_l2
private theorem d532_l1_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 1 d532_l1 = true := checkDesubChildren_cons_of d559_ok d532_l2_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2159 (A0.setS 0 0) d560 = true := rfl
private def d532_l0 : List DesubTree := d560 :: d532_l1
private theorem d532_l0_ok : checkDesubChildren certSigmaS1Tbl st_2159 A0 0 T 0 d532_l0 = true := checkDesubChildren_cons_of d560_ok d532_l1_ok
private def d532 : DesubTree := BS 0 d532_l0
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2159 A0 d532 = true := checkDesubTree_branchS_of rfl d532_l0_ok
private theorem st_2159_ok : ∃ st mv, certSigmaS1Tbl.get 2159 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2159) (mv := MD d532) rfl (checkSigmaMove_desub_of rfl d532_ok)

private def st_2160 : SState := (SS [(SF [0,0] [[F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d561_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d561_tl_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 10 d561_tl = true := rfl
private def d562 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 9) d562 = true := rfl
private def d561_l9 : List DesubTree := d562 :: d561_tl
private theorem d561_l9_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 9 d561_l9 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 8) d563 = true := rfl
private def d561_l8 : List DesubTree := d563 :: d561_l9
private theorem d561_l8_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 8 d561_l8 = true := checkDesubChildren_cons_of d563_ok d561_l9_ok
private def d564 : DesubTree := (DL 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 7) d564 = true := rfl
private def d561_l7 : List DesubTree := d564 :: d561_l8
private theorem d561_l7_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 7 d561_l7 = true := checkDesubChildren_cons_of d564_ok d561_l8_ok
private def d565 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 6) d565 = true := rfl
private def d561_l6 : List DesubTree := d565 :: d561_l7
private theorem d561_l6_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 6 d561_l6 = true := checkDesubChildren_cons_of d565_ok d561_l7_ok
private def d566 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 5) d566 = true := rfl
private def d561_l5 : List DesubTree := d566 :: d561_l6
private theorem d561_l5_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 5 d561_l5 = true := checkDesubChildren_cons_of d566_ok d561_l6_ok
private def d567 : DesubTree := (DL 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 4) d567 = true := rfl
private def d561_l4 : List DesubTree := d567 :: d561_l5
private theorem d561_l4_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 4 d561_l4 = true := checkDesubChildren_cons_of d567_ok d561_l5_ok
private def d568 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 3) d568 = true := rfl
private def d561_l3 : List DesubTree := d568 :: d561_l4
private theorem d561_l3_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 3 d561_l3 = true := checkDesubChildren_cons_of d568_ok d561_l4_ok
private def d569_tl : List DesubTree := [(DG 1 1),(DG 1 1)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 7 d569_tl = true := rfl
private def d570_tl : List DesubTree := [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d570_tl_ok : checkDesubChildren certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 6) 2 T 0 d570_tl = true := rfl
private def d570 : DesubTree := BS 2 d570_tl
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 6) d570 = true := checkDesubTree_branchS_of rfl d570_tl_ok
private def d569_l6 : List DesubTree := d570 :: d569_tl
private theorem d569_l6_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 6 d569_l6 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DG 1 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 5) d571 = true := rfl
private def d569_l5 : List DesubTree := d571 :: d569_l6
private theorem d569_l5_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 5 d569_l5 = true := checkDesubChildren_cons_of d571_ok d569_l6_ok
private def d572 : DesubTree := (DG 1 1)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 4) d572 = true := rfl
private def d569_l4 : List DesubTree := d572 :: d569_l5
private theorem d569_l4_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 4 d569_l4 = true := checkDesubChildren_cons_of d572_ok d569_l5_ok
private def d573 : DesubTree := (DG 1 1)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 3) d573 = true := rfl
private def d569_l3 : List DesubTree := d573 :: d569_l4
private theorem d569_l3_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 3 d569_l3 = true := checkDesubChildren_cons_of d573_ok d569_l4_ok
private def d574 : DesubTree := (DG 1 1)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 2) d574 = true := rfl
private def d569_l2 : List DesubTree := d574 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 2 d569_l2 = true := checkDesubChildren_cons_of d574_ok d569_l3_ok
private def d575 : DesubTree := (DG 1 1)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 1) d575 = true := rfl
private def d569_l1 : List DesubTree := d575 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 1 d569_l1 = true := checkDesubChildren_cons_of d575_ok d569_l2_ok
private def d576 : DesubTree := (DG 1 1)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2160 ((A0.setS 0 2).setP 1 0) d576 = true := rfl
private def d569_l0 : List DesubTree := d576 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS1Tbl st_2160 (A0.setS 0 2) 1 F 0 d569_l0 = true := checkDesubChildren_cons_of d576_ok d569_l1_ok
private def d569 : DesubTree := BP 1 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 2) d569 = true := checkDesubTree_branchP_of rfl d569_l0_ok
private def d561_l2 : List DesubTree := d569 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 2 d561_l2 = true := checkDesubChildren_cons_of d569_ok d561_l3_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 1) d577 = true := rfl
private def d561_l1 : List DesubTree := d577 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 1 d561_l1 = true := checkDesubChildren_cons_of d577_ok d561_l2_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2160 (A0.setS 0 0) d578 = true := rfl
private def d561_l0 : List DesubTree := d578 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS1Tbl st_2160 A0 0 T 0 d561_l0 = true := checkDesubChildren_cons_of d578_ok d561_l1_ok
private def d561 : DesubTree := BS 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2160 A0 d561 = true := checkDesubTree_branchS_of rfl d561_l0_ok
private theorem st_2160_ok : ∃ st mv, certSigmaS1Tbl.get 2160 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2160) (mv := MD d561) rfl (checkSigmaMove_desub_of rfl d561_ok)

private def st_2161 : SState := (SS [(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d579_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d579_tl_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 10 d579_tl = true := rfl
private def d580 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 9) d580 = true := rfl
private def d579_l9 : List DesubTree := d580 :: d579_tl
private theorem d579_l9_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 9 d579_l9 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d581 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 8) d581 = true := rfl
private def d579_l8 : List DesubTree := d581 :: d579_l9
private theorem d579_l8_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 8 d579_l8 = true := checkDesubChildren_cons_of d581_ok d579_l9_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 7) d582 = true := rfl
private def d579_l7 : List DesubTree := d582 :: d579_l8
private theorem d579_l7_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 7 d579_l7 = true := checkDesubChildren_cons_of d582_ok d579_l8_ok
private def d583 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 6) d583 = true := rfl
private def d579_l6 : List DesubTree := d583 :: d579_l7
private theorem d579_l6_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 6 d579_l6 = true := checkDesubChildren_cons_of d583_ok d579_l7_ok
private def d584 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 5) d584 = true := rfl
private def d579_l5 : List DesubTree := d584 :: d579_l6
private theorem d579_l5_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 5 d579_l5 = true := checkDesubChildren_cons_of d584_ok d579_l6_ok
private def d585 : DesubTree := (DL 0)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 4) d585 = true := rfl
private def d579_l4 : List DesubTree := d585 :: d579_l5
private theorem d579_l4_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 4 d579_l4 = true := checkDesubChildren_cons_of d585_ok d579_l5_ok
private def d586 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 3) d586 = true := rfl
private def d579_l3 : List DesubTree := d586 :: d579_l4
private theorem d579_l3_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 3 d579_l3 = true := checkDesubChildren_cons_of d586_ok d579_l4_ok
private def d587_tl : List DesubTree := [(DG 1 1),(DG 1 1)]
private theorem d587_tl_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 7 d587_tl = true := rfl
private def d588_tl : List DesubTree := [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2668 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 6) 2 T 0 d588_tl = true := rfl
private def d588 : DesubTree := BS 2 d588_tl
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 6) d588 = true := checkDesubTree_branchS_of rfl d588_tl_ok
private def d587_l6 : List DesubTree := d588 :: d587_tl
private theorem d587_l6_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 6 d587_l6 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d589 : DesubTree := (DG 1 1)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 5) d589 = true := rfl
private def d587_l5 : List DesubTree := d589 :: d587_l6
private theorem d587_l5_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 5 d587_l5 = true := checkDesubChildren_cons_of d589_ok d587_l6_ok
private def d590 : DesubTree := (DG 1 1)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 4) d590 = true := rfl
private def d587_l4 : List DesubTree := d590 :: d587_l5
private theorem d587_l4_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 4 d587_l4 = true := checkDesubChildren_cons_of d590_ok d587_l5_ok
private def d591 : DesubTree := (DG 1 1)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 3) d591 = true := rfl
private def d587_l3 : List DesubTree := d591 :: d587_l4
private theorem d587_l3_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 3 d587_l3 = true := checkDesubChildren_cons_of d591_ok d587_l4_ok
private def d592 : DesubTree := (DG 1 1)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 2) d592 = true := rfl
private def d587_l2 : List DesubTree := d592 :: d587_l3
private theorem d587_l2_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 2 d587_l2 = true := checkDesubChildren_cons_of d592_ok d587_l3_ok
private def d593 : DesubTree := (DG 1 1)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 1) d593 = true := rfl
private def d587_l1 : List DesubTree := d593 :: d587_l2
private theorem d587_l1_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 1 d587_l1 = true := checkDesubChildren_cons_of d593_ok d587_l2_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2161 ((A0.setS 0 2).setP 1 0) d594 = true := rfl
private def d587_l0 : List DesubTree := d594 :: d587_l1
private theorem d587_l0_ok : checkDesubChildren certSigmaS1Tbl st_2161 (A0.setS 0 2) 1 F 0 d587_l0 = true := checkDesubChildren_cons_of d594_ok d587_l1_ok
private def d587 : DesubTree := BP 1 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 2) d587 = true := checkDesubTree_branchP_of rfl d587_l0_ok
private def d579_l2 : List DesubTree := d587 :: d579_l3
private theorem d579_l2_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 2 d579_l2 = true := checkDesubChildren_cons_of d587_ok d579_l3_ok
private def d595 : DesubTree := (DL 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 1) d595 = true := rfl
private def d579_l1 : List DesubTree := d595 :: d579_l2
private theorem d579_l1_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 1 d579_l1 = true := checkDesubChildren_cons_of d595_ok d579_l2_ok
private def d596 : DesubTree := (DL 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2161 (A0.setS 0 0) d596 = true := rfl
private def d579_l0 : List DesubTree := d596 :: d579_l1
private theorem d579_l0_ok : checkDesubChildren certSigmaS1Tbl st_2161 A0 0 T 0 d579_l0 = true := checkDesubChildren_cons_of d596_ok d579_l1_ok
private def d579 : DesubTree := BS 0 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2161 A0 d579 = true := checkDesubTree_branchS_of rfl d579_l0_ok
private theorem st_2161_ok : ∃ st mv, certSigmaS1Tbl.get 2161 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2161) (mv := MD d579) rfl (checkSigmaMove_desub_of rfl d579_ok)

private def st_2162 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 7)
private def d597_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d597_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 10 d597_tl = true := rfl
private def d598 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 9) d598 = true := rfl
private def d597_l9 : List DesubTree := d598 :: d597_tl
private theorem d597_l9_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 9 d597_l9 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d599 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 8) d599 = true := rfl
private def d597_l8 : List DesubTree := d599 :: d597_l9
private theorem d597_l8_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 8 d597_l8 = true := checkDesubChildren_cons_of d599_ok d597_l9_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 7) d600 = true := rfl
private def d597_l7 : List DesubTree := d600 :: d597_l8
private theorem d597_l7_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 7 d597_l7 = true := checkDesubChildren_cons_of d600_ok d597_l8_ok
private def d601 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 6) d601 = true := rfl
private def d597_l6 : List DesubTree := d601 :: d597_l7
private theorem d597_l6_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 6 d597_l6 = true := checkDesubChildren_cons_of d601_ok d597_l7_ok
private def d602_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d602_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (A0.setS 0 5) 1 F 1 d602_tl = true := rfl
private def d603_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 6 d603_tl = true := rfl
private def d604_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d604_tl = true := rfl
private def d605 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2162 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d605 = true := rfl
private def d604_l0 : List DesubTree := d605 :: d604_tl
private theorem d604_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d604_l0 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d604 : DesubTree := BP 0 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 5) d604 = true := checkDesubTree_branchP_of rfl d604_l0_ok
private def d603_l5 : List DesubTree := d604 :: d603_tl
private theorem d603_l5_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 5 d603_l5 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d606 : DesubTree := (DG 5 0)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 4) d606 = true := rfl
private def d603_l4 : List DesubTree := d606 :: d603_l5
private theorem d603_l4_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 4 d603_l4 = true := checkDesubChildren_cons_of d606_ok d603_l5_ok
private def d607_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d607_tl = true := rfl
private def d608 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2162 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d608 = true := rfl
private def d607_l0 : List DesubTree := d608 :: d607_tl
private theorem d607_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d607_l0 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d607 : DesubTree := BP 0 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 3) d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private def d603_l3 : List DesubTree := d607 :: d603_l4
private theorem d603_l3_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 3 d603_l3 = true := checkDesubChildren_cons_of d607_ok d603_l4_ok
private def d609 : DesubTree := (DG 5 0)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 2) d609 = true := rfl
private def d603_l2 : List DesubTree := d609 :: d603_l3
private theorem d603_l2_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 2 d603_l2 = true := checkDesubChildren_cons_of d609_ok d603_l3_ok
private def d610 : DesubTree := (DG 5 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 1) d610 = true := rfl
private def d603_l1 : List DesubTree := d610 :: d603_l2
private theorem d603_l1_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 1 d603_l1 = true := checkDesubChildren_cons_of d610_ok d603_l2_ok
private def d611 : DesubTree := (DG 5 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 5).setP 1 0).setS 2 0) d611 = true := rfl
private def d603_l0 : List DesubTree := d611 :: d603_l1
private theorem d603_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) 2 T 0 d603_l0 = true := checkDesubChildren_cons_of d611_ok d603_l1_ok
private def d603 : DesubTree := BS 2 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2162 ((A0.setS 0 5).setP 1 0) d603 = true := checkDesubTree_branchS_of rfl d603_l0_ok
private def d602_l0 : List DesubTree := d603 :: d602_tl
private theorem d602_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (A0.setS 0 5) 1 F 0 d602_l0 = true := checkDesubChildren_cons_of d603_ok d602_tl_ok
private def d602 : DesubTree := BP 1 d602_l0
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 5) d602 = true := checkDesubTree_branchP_of rfl d602_l0_ok
private def d597_l5 : List DesubTree := d602 :: d597_l6
private theorem d597_l5_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 5 d597_l5 = true := checkDesubChildren_cons_of d602_ok d597_l6_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 4) d612 = true := rfl
private def d597_l4 : List DesubTree := d612 :: d597_l5
private theorem d597_l4_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 4 d597_l4 = true := checkDesubChildren_cons_of d612_ok d597_l5_ok
private def d613_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d613_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (A0.setS 0 3) 1 F 1 d613_tl = true := rfl
private def d614_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 6 d614_tl = true := rfl
private def d615_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d615_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d615_tl = true := rfl
private def d616 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2162 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d616 = true := rfl
private def d615_l0 : List DesubTree := d616 :: d615_tl
private theorem d615_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d615_l0 = true := checkDesubChildren_cons_of d616_ok d615_tl_ok
private def d615 : DesubTree := BP 0 d615_l0
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 5) d615 = true := checkDesubTree_branchP_of rfl d615_l0_ok
private def d614_l5 : List DesubTree := d615 :: d614_tl
private theorem d614_l5_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 5 d614_l5 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d617 : DesubTree := (DG 5 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 4) d617 = true := rfl
private def d614_l4 : List DesubTree := d617 :: d614_l5
private theorem d614_l4_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 4 d614_l4 = true := checkDesubChildren_cons_of d617_ok d614_l5_ok
private def d618_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d618_tl = true := rfl
private def d619 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2162 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d619 = true := rfl
private def d618_l0 : List DesubTree := d619 :: d618_tl
private theorem d618_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d618_l0 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d618 : DesubTree := BP 0 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 3) d618 = true := checkDesubTree_branchP_of rfl d618_l0_ok
private def d614_l3 : List DesubTree := d618 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 3 d614_l3 = true := checkDesubChildren_cons_of d618_ok d614_l4_ok
private def d620 : DesubTree := (DG 5 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 2) d620 = true := rfl
private def d614_l2 : List DesubTree := d620 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 2 d614_l2 = true := checkDesubChildren_cons_of d620_ok d614_l3_ok
private def d621 : DesubTree := (DG 5 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 1) d621 = true := rfl
private def d614_l1 : List DesubTree := d621 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 1 d614_l1 = true := checkDesubChildren_cons_of d621_ok d614_l2_ok
private def d622 : DesubTree := (DG 5 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2162 (((A0.setS 0 3).setP 1 0).setS 2 0) d622 = true := rfl
private def d614_l0 : List DesubTree := d622 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) 2 T 0 d614_l0 = true := checkDesubChildren_cons_of d622_ok d614_l1_ok
private def d614 : DesubTree := BS 2 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2162 ((A0.setS 0 3).setP 1 0) d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def d613_l0 : List DesubTree := d614 :: d613_tl
private theorem d613_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 (A0.setS 0 3) 1 F 0 d613_l0 = true := checkDesubChildren_cons_of d614_ok d613_tl_ok
private def d613 : DesubTree := BP 1 d613_l0
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 3) d613 = true := checkDesubTree_branchP_of rfl d613_l0_ok
private def d597_l3 : List DesubTree := d613 :: d597_l4
private theorem d597_l3_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 3 d597_l3 = true := checkDesubChildren_cons_of d613_ok d597_l4_ok
private def d623 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 2) d623 = true := rfl
private def d597_l2 : List DesubTree := d623 :: d597_l3
private theorem d597_l2_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 2 d597_l2 = true := checkDesubChildren_cons_of d623_ok d597_l3_ok
private def d624 : DesubTree := (DL 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 1) d624 = true := rfl
private def d597_l1 : List DesubTree := d624 :: d597_l2
private theorem d597_l1_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 1 d597_l1 = true := checkDesubChildren_cons_of d624_ok d597_l2_ok
private def d625 : DesubTree := (DL 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2162 (A0.setS 0 0) d625 = true := rfl
private def d597_l0 : List DesubTree := d625 :: d597_l1
private theorem d597_l0_ok : checkDesubChildren certSigmaS1Tbl st_2162 A0 0 T 0 d597_l0 = true := checkDesubChildren_cons_of d625_ok d597_l1_ok
private def d597 : DesubTree := BS 0 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2162 A0 d597 = true := checkDesubTree_branchS_of rfl d597_l0_ok
private theorem st_2162_ok : ∃ st mv, certSigmaS1Tbl.get 2162 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2162) (mv := MD d597) rfl (checkSigmaMove_desub_of rfl d597_ok)

private def st_2163 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d626_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d626_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 10 d626_tl = true := rfl
private def d627 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 9) d627 = true := rfl
private def d626_l9 : List DesubTree := d627 :: d626_tl
private theorem d626_l9_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 9 d626_l9 = true := checkDesubChildren_cons_of d627_ok d626_tl_ok
private def d628 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 8) d628 = true := rfl
private def d626_l8 : List DesubTree := d628 :: d626_l9
private theorem d626_l8_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 8 d626_l8 = true := checkDesubChildren_cons_of d628_ok d626_l9_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 7) d629 = true := rfl
private def d626_l7 : List DesubTree := d629 :: d626_l8
private theorem d626_l7_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 7 d626_l7 = true := checkDesubChildren_cons_of d629_ok d626_l8_ok
private def d630 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 6) d630 = true := rfl
private def d626_l6 : List DesubTree := d630 :: d626_l7
private theorem d626_l6_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 6 d626_l6 = true := checkDesubChildren_cons_of d630_ok d626_l7_ok
private def d631_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (A0.setS 0 5) 1 F 1 d631_tl = true := rfl
private def d632_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 6 d632_tl = true := rfl
private def d633_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d633_tl = true := rfl
private def d634 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2163 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d634 = true := rfl
private def d633_l0 : List DesubTree := d634 :: d633_tl
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d633_l0 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d633 : DesubTree := BP 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 5) d633 = true := checkDesubTree_branchP_of rfl d633_l0_ok
private def d632_l5 : List DesubTree := d633 :: d632_tl
private theorem d632_l5_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 5 d632_l5 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d635 : DesubTree := (DG 5 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 4) d635 = true := rfl
private def d632_l4 : List DesubTree := d635 :: d632_l5
private theorem d632_l4_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 4 d632_l4 = true := checkDesubChildren_cons_of d635_ok d632_l5_ok
private def d636_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d636_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d636_tl = true := rfl
private def d637 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2163 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d637 = true := rfl
private def d636_l0 : List DesubTree := d637 :: d636_tl
private theorem d636_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d636_l0 = true := checkDesubChildren_cons_of d637_ok d636_tl_ok
private def d636 : DesubTree := BP 0 d636_l0
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 3) d636 = true := checkDesubTree_branchP_of rfl d636_l0_ok
private def d632_l3 : List DesubTree := d636 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 3 d632_l3 = true := checkDesubChildren_cons_of d636_ok d632_l4_ok
private def d638 : DesubTree := (DG 5 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 2) d638 = true := rfl
private def d632_l2 : List DesubTree := d638 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 2 d632_l2 = true := checkDesubChildren_cons_of d638_ok d632_l3_ok
private def d639 : DesubTree := (DG 5 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 1) d639 = true := rfl
private def d632_l1 : List DesubTree := d639 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 1 d632_l1 = true := checkDesubChildren_cons_of d639_ok d632_l2_ok
private def d640 : DesubTree := (DG 5 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 5).setP 1 0).setS 2 0) d640 = true := rfl
private def d632_l0 : List DesubTree := d640 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) 2 T 0 d632_l0 = true := checkDesubChildren_cons_of d640_ok d632_l1_ok
private def d632 : DesubTree := BS 2 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2163 ((A0.setS 0 5).setP 1 0) d632 = true := checkDesubTree_branchS_of rfl d632_l0_ok
private def d631_l0 : List DesubTree := d632 :: d631_tl
private theorem d631_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (A0.setS 0 5) 1 F 0 d631_l0 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d631 : DesubTree := BP 1 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 5) d631 = true := checkDesubTree_branchP_of rfl d631_l0_ok
private def d626_l5 : List DesubTree := d631 :: d626_l6
private theorem d626_l5_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 5 d626_l5 = true := checkDesubChildren_cons_of d631_ok d626_l6_ok
private def d641 : DesubTree := (DL 0)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 4) d641 = true := rfl
private def d626_l4 : List DesubTree := d641 :: d626_l5
private theorem d626_l4_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 4 d626_l4 = true := checkDesubChildren_cons_of d641_ok d626_l5_ok
private def d642_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d642_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (A0.setS 0 3) 1 F 1 d642_tl = true := rfl
private def d643_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 6 d643_tl = true := rfl
private def d644_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d644_tl = true := rfl
private def d645 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2163 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d645 = true := rfl
private def d644_l0 : List DesubTree := d645 :: d644_tl
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d644_l0 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d644 : DesubTree := BP 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 5) d644 = true := checkDesubTree_branchP_of rfl d644_l0_ok
private def d643_l5 : List DesubTree := d644 :: d643_tl
private theorem d643_l5_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 5 d643_l5 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d646 : DesubTree := (DG 5 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 4) d646 = true := rfl
private def d643_l4 : List DesubTree := d646 :: d643_l5
private theorem d643_l4_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 4 d643_l4 = true := checkDesubChildren_cons_of d646_ok d643_l5_ok
private def d647_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d647_tl = true := rfl
private def d648 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 2 [(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2163 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d648 = true := rfl
private def d647_l0 : List DesubTree := d648 :: d647_tl
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d647_l0 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d647 : DesubTree := BP 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 3) d647 = true := checkDesubTree_branchP_of rfl d647_l0_ok
private def d643_l3 : List DesubTree := d647 :: d643_l4
private theorem d643_l3_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 3 d643_l3 = true := checkDesubChildren_cons_of d647_ok d643_l4_ok
private def d649 : DesubTree := (DG 5 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 2) d649 = true := rfl
private def d643_l2 : List DesubTree := d649 :: d643_l3
private theorem d643_l2_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 2 d643_l2 = true := checkDesubChildren_cons_of d649_ok d643_l3_ok
private def d650 : DesubTree := (DG 5 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 1) d650 = true := rfl
private def d643_l1 : List DesubTree := d650 :: d643_l2
private theorem d643_l1_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 1 d643_l1 = true := checkDesubChildren_cons_of d650_ok d643_l2_ok
private def d651 : DesubTree := (DG 5 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2163 (((A0.setS 0 3).setP 1 0).setS 2 0) d651 = true := rfl
private def d643_l0 : List DesubTree := d651 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) 2 T 0 d643_l0 = true := checkDesubChildren_cons_of d651_ok d643_l1_ok
private def d643 : DesubTree := BS 2 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2163 ((A0.setS 0 3).setP 1 0) d643 = true := checkDesubTree_branchS_of rfl d643_l0_ok
private def d642_l0 : List DesubTree := d643 :: d642_tl
private theorem d642_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 (A0.setS 0 3) 1 F 0 d642_l0 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d642 : DesubTree := BP 1 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 3) d642 = true := checkDesubTree_branchP_of rfl d642_l0_ok
private def d626_l3 : List DesubTree := d642 :: d626_l4
private theorem d626_l3_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 3 d626_l3 = true := checkDesubChildren_cons_of d642_ok d626_l4_ok
private def d652 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 2) d652 = true := rfl
private def d626_l2 : List DesubTree := d652 :: d626_l3
private theorem d626_l2_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 2 d626_l2 = true := checkDesubChildren_cons_of d652_ok d626_l3_ok
private def d653 : DesubTree := (DL 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 1) d653 = true := rfl
private def d626_l1 : List DesubTree := d653 :: d626_l2
private theorem d626_l1_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 1 d626_l1 = true := checkDesubChildren_cons_of d653_ok d626_l2_ok
private def d654 : DesubTree := (DL 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2163 (A0.setS 0 0) d654 = true := rfl
private def d626_l0 : List DesubTree := d654 :: d626_l1
private theorem d626_l0_ok : checkDesubChildren certSigmaS1Tbl st_2163 A0 0 T 0 d626_l0 = true := checkDesubChildren_cons_of d654_ok d626_l1_ok
private def d626 : DesubTree := BS 0 d626_l0
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2163 A0 d626 = true := checkDesubTree_branchS_of rfl d626_l0_ok
private theorem st_2163_ok : ∃ st mv, certSigmaS1Tbl.get 2163 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2163) (mv := MD d626) rfl (checkSigmaMove_desub_of rfl d626_ok)

private def st_2164 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d655_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d655_tl_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 10 d655_tl = true := rfl
private def d656 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 9) d656 = true := rfl
private def d655_l9 : List DesubTree := d656 :: d655_tl
private theorem d655_l9_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 9 d655_l9 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d657 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 8) d657 = true := rfl
private def d655_l8 : List DesubTree := d657 :: d655_l9
private theorem d655_l8_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 8 d655_l8 = true := checkDesubChildren_cons_of d657_ok d655_l9_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 7) d658 = true := rfl
private def d655_l7 : List DesubTree := d658 :: d655_l8
private theorem d655_l7_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 7 d655_l7 = true := checkDesubChildren_cons_of d658_ok d655_l8_ok
private def d659 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 6) d659 = true := rfl
private def d655_l6 : List DesubTree := d659 :: d655_l7
private theorem d655_l6_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 6 d655_l6 = true := checkDesubChildren_cons_of d659_ok d655_l7_ok
private def d660_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d660_tl_ok : checkDesubChildren certSigmaS1Tbl st_2164 (A0.setS 0 5) 1 F 1 d660_tl = true := rfl
private def d661_tl : List DesubTree := [(DG 5 0),(BP 0 [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(BP 2 [(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) 2 T 4 d661_tl = true := rfl
private def d662 : DesubTree := (BP 0 [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(BP 2 [(DG 8 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2164 (((A0.setS 0 5).setP 1 0).setS 2 3) d662 = true := rfl
private def d661_l3 : List DesubTree := d662 :: d661_tl
private theorem d661_l3_ok : checkDesubChildren certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) 2 T 3 d661_l3 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d663 : DesubTree := (DG 5 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2164 (((A0.setS 0 5).setP 1 0).setS 2 2) d663 = true := rfl
private def d661_l2 : List DesubTree := d663 :: d661_l3
private theorem d661_l2_ok : checkDesubChildren certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) 2 T 2 d661_l2 = true := checkDesubChildren_cons_of d663_ok d661_l3_ok
private def d664 : DesubTree := (DG 5 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2164 (((A0.setS 0 5).setP 1 0).setS 2 1) d664 = true := rfl
private def d661_l1 : List DesubTree := d664 :: d661_l2
private theorem d661_l1_ok : checkDesubChildren certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) 2 T 1 d661_l1 = true := checkDesubChildren_cons_of d664_ok d661_l2_ok
private def d665 : DesubTree := (DG 5 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2164 (((A0.setS 0 5).setP 1 0).setS 2 0) d665 = true := rfl
private def d661_l0 : List DesubTree := d665 :: d661_l1
private theorem d661_l0_ok : checkDesubChildren certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) 2 T 0 d661_l0 = true := checkDesubChildren_cons_of d665_ok d661_l1_ok
private def d661 : DesubTree := BS 2 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2164 ((A0.setS 0 5).setP 1 0) d661 = true := checkDesubTree_branchS_of rfl d661_l0_ok
private def d660_l0 : List DesubTree := d661 :: d660_tl
private theorem d660_l0_ok : checkDesubChildren certSigmaS1Tbl st_2164 (A0.setS 0 5) 1 F 0 d660_l0 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d660 : DesubTree := BP 1 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 5) d660 = true := checkDesubTree_branchP_of rfl d660_l0_ok
private def d655_l5 : List DesubTree := d660 :: d655_l6
private theorem d655_l5_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 5 d655_l5 = true := checkDesubChildren_cons_of d660_ok d655_l6_ok
private def d666 : DesubTree := (DL 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 4) d666 = true := rfl
private def d655_l4 : List DesubTree := d666 :: d655_l5
private theorem d655_l4_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 4 d655_l4 = true := checkDesubChildren_cons_of d666_ok d655_l5_ok
private def d667 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 3) d667 = true := rfl
private def d655_l3 : List DesubTree := d667 :: d655_l4
private theorem d655_l3_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 3 d655_l3 = true := checkDesubChildren_cons_of d667_ok d655_l4_ok
private def d668 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 2) d668 = true := rfl
private def d655_l2 : List DesubTree := d668 :: d655_l3
private theorem d655_l2_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 2 d655_l2 = true := checkDesubChildren_cons_of d668_ok d655_l3_ok
private def d669 : DesubTree := (DL 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 1) d669 = true := rfl
private def d655_l1 : List DesubTree := d669 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 1 d655_l1 = true := checkDesubChildren_cons_of d669_ok d655_l2_ok
private def d670 : DesubTree := (DL 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2164 (A0.setS 0 0) d670 = true := rfl
private def d655_l0 : List DesubTree := d670 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS1Tbl st_2164 A0 0 T 0 d655_l0 = true := checkDesubChildren_cons_of d670_ok d655_l1_ok
private def d655 : DesubTree := BS 0 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2164 A0 d655 = true := checkDesubTree_branchS_of rfl d655_l0_ok
private theorem st_2164_ok : ∃ st mv, certSigmaS1Tbl.get 2164 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2164) (mv := MD d655) rfl (checkSigmaMove_desub_of rfl d655_ok)

private def st_2165 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 7)
private def d671_tl : List DesubTree := []
private theorem d671_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 11 d671_tl = true := rfl
private def d672_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d672_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 10) 1 F 2 d672_tl = true := rfl
private def d673_tl : List DesubTree := []
private theorem d673_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 11 d673_tl = true := rfl
private def d674_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d674_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 10) 0 F 2 d674_tl = true := rfl
private def d675 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 10).setP 1 1).setS 1 10).setP 0 1) d675 = true := rfl
private def d674_l1 : List DesubTree := d675 :: d674_tl
private theorem d674_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 10) 0 F 1 d674_l1 = true := checkDesubChildren_cons_of d675_ok d674_tl_ok
private def d676 : DesubTree := (DR 0)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 10).setP 1 1).setS 1 10).setP 0 0) d676 = true := rfl
private def d674_l0 : List DesubTree := d676 :: d674_l1
private theorem d674_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 10) 0 F 0 d674_l0 = true := checkDesubChildren_cons_of d676_ok d674_l1_ok
private def d674 : DesubTree := BP 0 d674_l0
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 10) d674 = true := checkDesubTree_branchP_of rfl d674_l0_ok
private def d673_l10 : List DesubTree := d674 :: d673_tl
private theorem d673_l10_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 10 d673_l10 = true := checkDesubChildren_cons_of d674_ok d673_tl_ok
private def d677 : DesubTree := (DL 4)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 9) d677 = true := rfl
private def d673_l9 : List DesubTree := d677 :: d673_l10
private theorem d673_l9_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 9 d673_l9 = true := checkDesubChildren_cons_of d677_ok d673_l10_ok
private def d678_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d678_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 8) 0 F 2 d678_tl = true := rfl
private def d679 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 10).setP 1 1).setS 1 8).setP 0 1) d679 = true := rfl
private def d678_l1 : List DesubTree := d679 :: d678_tl
private theorem d678_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 8) 0 F 1 d678_l1 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d680 : DesubTree := (DR 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 10).setP 1 1).setS 1 8).setP 0 0) d680 = true := rfl
private def d678_l0 : List DesubTree := d680 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 8) 0 F 0 d678_l0 = true := checkDesubChildren_cons_of d680_ok d678_l1_ok
private def d678 : DesubTree := BP 0 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 8) d678 = true := checkDesubTree_branchP_of rfl d678_l0_ok
private def d673_l8 : List DesubTree := d678 :: d673_l9
private theorem d673_l8_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 8 d673_l8 = true := checkDesubChildren_cons_of d678_ok d673_l9_ok
private def d681 : DesubTree := (DL 4)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 7) d681 = true := rfl
private def d673_l7 : List DesubTree := d681 :: d673_l8
private theorem d673_l7_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 7 d673_l7 = true := checkDesubChildren_cons_of d681_ok d673_l8_ok
private def d682 : DesubTree := (DL 4)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 6) d682 = true := rfl
private def d673_l6 : List DesubTree := d682 :: d673_l7
private theorem d673_l6_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 6 d673_l6 = true := checkDesubChildren_cons_of d682_ok d673_l7_ok
private def d683 : DesubTree := (DL 4)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 5) d683 = true := rfl
private def d673_l5 : List DesubTree := d683 :: d673_l6
private theorem d673_l5_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 5 d673_l5 = true := checkDesubChildren_cons_of d683_ok d673_l6_ok
private def d684 : DesubTree := (DL 4)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 4) d684 = true := rfl
private def d673_l4 : List DesubTree := d684 :: d673_l5
private theorem d673_l4_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 4 d673_l4 = true := checkDesubChildren_cons_of d684_ok d673_l5_ok
private def d685 : DesubTree := (DL 4)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 3) d685 = true := rfl
private def d673_l3 : List DesubTree := d685 :: d673_l4
private theorem d673_l3_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 3 d673_l3 = true := checkDesubChildren_cons_of d685_ok d673_l4_ok
private def d686 : DesubTree := (DL 4)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 2) d686 = true := rfl
private def d673_l2 : List DesubTree := d686 :: d673_l3
private theorem d673_l2_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 2 d673_l2 = true := checkDesubChildren_cons_of d686_ok d673_l3_ok
private def d687 : DesubTree := (DL 4)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 1) d687 = true := rfl
private def d673_l1 : List DesubTree := d687 :: d673_l2
private theorem d673_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 1 d673_l1 = true := checkDesubChildren_cons_of d687_ok d673_l2_ok
private def d688 : DesubTree := (DL 4)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 10).setP 1 1).setS 1 0) d688 = true := rfl
private def d673_l0 : List DesubTree := d688 :: d673_l1
private theorem d673_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) 1 T 0 d673_l0 = true := checkDesubChildren_cons_of d688_ok d673_l1_ok
private def d673 : DesubTree := BS 1 d673_l0
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 1) d673 = true := checkDesubTree_branchS_of rfl d673_l0_ok
private def d672_l1 : List DesubTree := d673 :: d672_tl
private theorem d672_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 10) 1 F 1 d672_l1 = true := checkDesubChildren_cons_of d673_ok d672_tl_ok
private def d689 : DesubTree := (DG 2 1)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2165 ((A0.setS 0 10).setP 1 0) d689 = true := rfl
private def d672_l0 : List DesubTree := d689 :: d672_l1
private theorem d672_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 10) 1 F 0 d672_l0 = true := checkDesubChildren_cons_of d689_ok d672_l1_ok
private def d672 : DesubTree := BP 1 d672_l0
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 10) d672 = true := checkDesubTree_branchP_of rfl d672_l0_ok
private def d671_l10 : List DesubTree := d672 :: d671_tl
private theorem d671_l10_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 10 d671_l10 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d690 : DesubTree := (DL 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 9) d690 = true := rfl
private def d671_l9 : List DesubTree := d690 :: d671_l10
private theorem d671_l9_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 9 d671_l9 = true := checkDesubChildren_cons_of d690_ok d671_l10_ok
private def d691_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 8) 1 F 2 d691_tl = true := rfl
private def d692_tl : List DesubTree := []
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 11 d692_tl = true := rfl
private def d693_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d693_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 10) 0 F 2 d693_tl = true := rfl
private def d694 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 8).setP 1 1).setS 1 10).setP 0 1) d694 = true := rfl
private def d693_l1 : List DesubTree := d694 :: d693_tl
private theorem d693_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 10) 0 F 1 d693_l1 = true := checkDesubChildren_cons_of d694_ok d693_tl_ok
private def d695 : DesubTree := (DR 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 8).setP 1 1).setS 1 10).setP 0 0) d695 = true := rfl
private def d693_l0 : List DesubTree := d695 :: d693_l1
private theorem d693_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 10) 0 F 0 d693_l0 = true := checkDesubChildren_cons_of d695_ok d693_l1_ok
private def d693 : DesubTree := BP 0 d693_l0
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 10) d693 = true := checkDesubTree_branchP_of rfl d693_l0_ok
private def d692_l10 : List DesubTree := d693 :: d692_tl
private theorem d692_l10_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 10 d692_l10 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d696 : DesubTree := (DL 4)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 9) d696 = true := rfl
private def d692_l9 : List DesubTree := d696 :: d692_l10
private theorem d692_l9_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 9 d692_l9 = true := checkDesubChildren_cons_of d696_ok d692_l10_ok
private def d697_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d697_tl_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 8) 0 F 2 d697_tl = true := rfl
private def d698 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 8).setP 1 1).setS 1 8).setP 0 1) d698 = true := rfl
private def d697_l1 : List DesubTree := d698 :: d697_tl
private theorem d697_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 8) 0 F 1 d697_l1 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d699 : DesubTree := (DR 0)
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2165 ((((A0.setS 0 8).setP 1 1).setS 1 8).setP 0 0) d699 = true := rfl
private def d697_l0 : List DesubTree := d699 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 8) 0 F 0 d697_l0 = true := checkDesubChildren_cons_of d699_ok d697_l1_ok
private def d697 : DesubTree := BP 0 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 8) d697 = true := checkDesubTree_branchP_of rfl d697_l0_ok
private def d692_l8 : List DesubTree := d697 :: d692_l9
private theorem d692_l8_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 8 d692_l8 = true := checkDesubChildren_cons_of d697_ok d692_l9_ok
private def d700 : DesubTree := (DL 4)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 7) d700 = true := rfl
private def d692_l7 : List DesubTree := d700 :: d692_l8
private theorem d692_l7_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 7 d692_l7 = true := checkDesubChildren_cons_of d700_ok d692_l8_ok
private def d701 : DesubTree := (DL 4)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 6) d701 = true := rfl
private def d692_l6 : List DesubTree := d701 :: d692_l7
private theorem d692_l6_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 6 d692_l6 = true := checkDesubChildren_cons_of d701_ok d692_l7_ok
private def d702 : DesubTree := (DL 4)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 5) d702 = true := rfl
private def d692_l5 : List DesubTree := d702 :: d692_l6
private theorem d692_l5_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 5 d692_l5 = true := checkDesubChildren_cons_of d702_ok d692_l6_ok
private def d703 : DesubTree := (DL 4)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 4) d703 = true := rfl
private def d692_l4 : List DesubTree := d703 :: d692_l5
private theorem d692_l4_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 4 d692_l4 = true := checkDesubChildren_cons_of d703_ok d692_l5_ok
private def d704 : DesubTree := (DL 4)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 3) d704 = true := rfl
private def d692_l3 : List DesubTree := d704 :: d692_l4
private theorem d692_l3_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 3 d692_l3 = true := checkDesubChildren_cons_of d704_ok d692_l4_ok
private def d705 : DesubTree := (DL 4)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 2) d705 = true := rfl
private def d692_l2 : List DesubTree := d705 :: d692_l3
private theorem d692_l2_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 2 d692_l2 = true := checkDesubChildren_cons_of d705_ok d692_l3_ok
private def d706 : DesubTree := (DL 4)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 1) d706 = true := rfl
private def d692_l1 : List DesubTree := d706 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 1 d692_l1 = true := checkDesubChildren_cons_of d706_ok d692_l2_ok
private def d707 : DesubTree := (DL 4)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2165 (((A0.setS 0 8).setP 1 1).setS 1 0) d707 = true := rfl
private def d692_l0 : List DesubTree := d707 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) 1 T 0 d692_l0 = true := checkDesubChildren_cons_of d707_ok d692_l1_ok
private def d692 : DesubTree := BS 1 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 1) d692 = true := checkDesubTree_branchS_of rfl d692_l0_ok
private def d691_l1 : List DesubTree := d692 :: d691_tl
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 8) 1 F 1 d691_l1 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d708 : DesubTree := (DG 2 1)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2165 ((A0.setS 0 8).setP 1 0) d708 = true := rfl
private def d691_l0 : List DesubTree := d708 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 (A0.setS 0 8) 1 F 0 d691_l0 = true := checkDesubChildren_cons_of d708_ok d691_l1_ok
private def d691 : DesubTree := BP 1 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 8) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d671_l8 : List DesubTree := d691 :: d671_l9
private theorem d671_l8_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 8 d671_l8 = true := checkDesubChildren_cons_of d691_ok d671_l9_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 7) d709 = true := rfl
private def d671_l7 : List DesubTree := d709 :: d671_l8
private theorem d671_l7_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 7 d671_l7 = true := checkDesubChildren_cons_of d709_ok d671_l8_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 6) d710 = true := rfl
private def d671_l6 : List DesubTree := d710 :: d671_l7
private theorem d671_l6_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 6 d671_l6 = true := checkDesubChildren_cons_of d710_ok d671_l7_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 5) d711 = true := rfl
private def d671_l5 : List DesubTree := d711 :: d671_l6
private theorem d671_l5_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 5 d671_l5 = true := checkDesubChildren_cons_of d711_ok d671_l6_ok
private def d712 : DesubTree := (DL 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 4) d712 = true := rfl
private def d671_l4 : List DesubTree := d712 :: d671_l5
private theorem d671_l4_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 4 d671_l4 = true := checkDesubChildren_cons_of d712_ok d671_l5_ok
private def d713 : DesubTree := (DL 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 3) d713 = true := rfl
private def d671_l3 : List DesubTree := d713 :: d671_l4
private theorem d671_l3_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 3 d671_l3 = true := checkDesubChildren_cons_of d713_ok d671_l4_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 2) d714 = true := rfl
private def d671_l2 : List DesubTree := d714 :: d671_l3
private theorem d671_l2_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 2 d671_l2 = true := checkDesubChildren_cons_of d714_ok d671_l3_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 1) d715 = true := rfl
private def d671_l1 : List DesubTree := d715 :: d671_l2
private theorem d671_l1_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 1 d671_l1 = true := checkDesubChildren_cons_of d715_ok d671_l2_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2165 (A0.setS 0 0) d716 = true := rfl
private def d671_l0 : List DesubTree := d716 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS1Tbl st_2165 A0 0 T 0 d671_l0 = true := checkDesubChildren_cons_of d716_ok d671_l1_ok
private def d671 : DesubTree := BS 0 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2165 A0 d671 = true := checkDesubTree_branchS_of rfl d671_l0_ok
private theorem st_2165_ok : ∃ st mv, certSigmaS1Tbl.get 2165 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2165) (mv := MD d671) rfl (checkSigmaMove_desub_of rfl d671_ok)

private def st_2166 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d717_tl : List DesubTree := []
private theorem d717_tl_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 11 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 10) 0 F 2 d718_tl = true := rfl
private def d719 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2166 ((A0.setS 0 10).setP 0 1) d719 = true := rfl
private def d718_l1 : List DesubTree := d719 :: d718_tl
private theorem d718_l1_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 10) 0 F 1 d718_l1 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DR 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2166 ((A0.setS 0 10).setP 0 0) d720 = true := rfl
private def d718_l0 : List DesubTree := d720 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 10) 0 F 0 d718_l0 = true := checkDesubChildren_cons_of d720_ok d718_l1_ok
private def d718 : DesubTree := BP 0 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 10) d718 = true := checkDesubTree_branchP_of rfl d718_l0_ok
private def d717_l10 : List DesubTree := d718 :: d717_tl
private theorem d717_l10_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 10 d717_l10 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 9) d721 = true := rfl
private def d717_l9 : List DesubTree := d721 :: d717_l10
private theorem d717_l9_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 9 d717_l9 = true := checkDesubChildren_cons_of d721_ok d717_l10_ok
private def d722_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d722_tl_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 8) 0 F 2 d722_tl = true := rfl
private def d723 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2166 ((A0.setS 0 8).setP 0 1) d723 = true := rfl
private def d722_l1 : List DesubTree := d723 :: d722_tl
private theorem d722_l1_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 8) 0 F 1 d722_l1 = true := checkDesubChildren_cons_of d723_ok d722_tl_ok
private def d724 : DesubTree := (DR 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2166 ((A0.setS 0 8).setP 0 0) d724 = true := rfl
private def d722_l0 : List DesubTree := d724 :: d722_l1
private theorem d722_l0_ok : checkDesubChildren certSigmaS1Tbl st_2166 (A0.setS 0 8) 0 F 0 d722_l0 = true := checkDesubChildren_cons_of d724_ok d722_l1_ok
private def d722 : DesubTree := BP 0 d722_l0
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 8) d722 = true := checkDesubTree_branchP_of rfl d722_l0_ok
private def d717_l8 : List DesubTree := d722 :: d717_l9
private theorem d717_l8_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 8 d717_l8 = true := checkDesubChildren_cons_of d722_ok d717_l9_ok
private def d725 : DesubTree := (DL 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 7) d725 = true := rfl
private def d717_l7 : List DesubTree := d725 :: d717_l8
private theorem d717_l7_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 7 d717_l7 = true := checkDesubChildren_cons_of d725_ok d717_l8_ok
private def d726 : DesubTree := (DL 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 6) d726 = true := rfl
private def d717_l6 : List DesubTree := d726 :: d717_l7
private theorem d717_l6_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 6 d717_l6 = true := checkDesubChildren_cons_of d726_ok d717_l7_ok
private def d727 : DesubTree := (DL 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 5) d727 = true := rfl
private def d717_l5 : List DesubTree := d727 :: d717_l6
private theorem d717_l5_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 5 d717_l5 = true := checkDesubChildren_cons_of d727_ok d717_l6_ok
private def d728 : DesubTree := (DL 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 4) d728 = true := rfl
private def d717_l4 : List DesubTree := d728 :: d717_l5
private theorem d717_l4_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 4 d717_l4 = true := checkDesubChildren_cons_of d728_ok d717_l5_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 3) d729 = true := rfl
private def d717_l3 : List DesubTree := d729 :: d717_l4
private theorem d717_l3_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 3 d717_l3 = true := checkDesubChildren_cons_of d729_ok d717_l4_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 2) d730 = true := rfl
private def d717_l2 : List DesubTree := d730 :: d717_l3
private theorem d717_l2_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 2 d717_l2 = true := checkDesubChildren_cons_of d730_ok d717_l3_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 1) d731 = true := rfl
private def d717_l1 : List DesubTree := d731 :: d717_l2
private theorem d717_l1_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 1 d717_l1 = true := checkDesubChildren_cons_of d731_ok d717_l2_ok
private def d732 : DesubTree := (DL 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2166 (A0.setS 0 0) d732 = true := rfl
private def d717_l0 : List DesubTree := d732 :: d717_l1
private theorem d717_l0_ok : checkDesubChildren certSigmaS1Tbl st_2166 A0 0 T 0 d717_l0 = true := checkDesubChildren_cons_of d732_ok d717_l1_ok
private def d717 : DesubTree := BS 0 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2166 A0 d717 = true := checkDesubTree_branchS_of rfl d717_l0_ok
private theorem st_2166_ok : ∃ st mv, certSigmaS1Tbl.get 2166 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2166) (mv := MD d717) rfl (checkSigmaMove_desub_of rfl d717_ok)

private def st_2167 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d733_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d733_tl_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 9 d733_tl = true := rfl
private def d734 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 8) d734 = true := rfl
private def d733_l8 : List DesubTree := d734 :: d733_tl
private theorem d733_l8_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 8 d733_l8 = true := checkDesubChildren_cons_of d734_ok d733_tl_ok
private def d735 : DesubTree := (DL 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 7) d735 = true := rfl
private def d733_l7 : List DesubTree := d735 :: d733_l8
private theorem d733_l7_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 7 d733_l7 = true := checkDesubChildren_cons_of d735_ok d733_l8_ok
private def d736 : DesubTree := (DL 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 6) d736 = true := rfl
private def d733_l6 : List DesubTree := d736 :: d733_l7
private theorem d733_l6_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 6 d733_l6 = true := checkDesubChildren_cons_of d736_ok d733_l7_ok
private def d737 : DesubTree := (DL 0)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 5) d737 = true := rfl
private def d733_l5 : List DesubTree := d737 :: d733_l6
private theorem d733_l5_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 5 d733_l5 = true := checkDesubChildren_cons_of d737_ok d733_l6_ok
private def d738 : DesubTree := (DL 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 4) d738 = true := rfl
private def d733_l4 : List DesubTree := d738 :: d733_l5
private theorem d733_l4_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 4 d733_l4 = true := checkDesubChildren_cons_of d738_ok d733_l5_ok
private def d739 : DesubTree := (DL 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 3) d739 = true := rfl
private def d733_l3 : List DesubTree := d739 :: d733_l4
private theorem d733_l3_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 3 d733_l3 = true := checkDesubChildren_cons_of d739_ok d733_l4_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 2) d740 = true := rfl
private def d733_l2 : List DesubTree := d740 :: d733_l3
private theorem d733_l2_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 2 d733_l2 = true := checkDesubChildren_cons_of d740_ok d733_l3_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 1) d741 = true := rfl
private def d733_l1 : List DesubTree := d741 :: d733_l2
private theorem d733_l1_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 1 d733_l1 = true := checkDesubChildren_cons_of d741_ok d733_l2_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2167 (A0.setS 0 0) d742 = true := rfl
private def d733_l0 : List DesubTree := d742 :: d733_l1
private theorem d733_l0_ok : checkDesubChildren certSigmaS1Tbl st_2167 A0 0 T 0 d733_l0 = true := checkDesubChildren_cons_of d742_ok d733_l1_ok
private def d733 : DesubTree := BS 0 d733_l0
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2167 A0 d733 = true := checkDesubTree_branchS_of rfl d733_l0_ok
private theorem st_2167_ok : ∃ st mv, certSigmaS1Tbl.get 2167 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2167) (mv := MD d733) rfl (checkSigmaMove_desub_of rfl d733_ok)

private def st_2168 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d743_tl : List DesubTree := []
private theorem d743_tl_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 11 d743_tl = true := rfl
private def d744_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d744_tl_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 10) 0 F 2 d744_tl = true := rfl
private def d745 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2168 ((A0.setS 0 10).setP 0 1) d745 = true := rfl
private def d744_l1 : List DesubTree := d745 :: d744_tl
private theorem d744_l1_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 10) 0 F 1 d744_l1 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d746 : DesubTree := (DR 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2168 ((A0.setS 0 10).setP 0 0) d746 = true := rfl
private def d744_l0 : List DesubTree := d746 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 10) 0 F 0 d744_l0 = true := checkDesubChildren_cons_of d746_ok d744_l1_ok
private def d744 : DesubTree := BP 0 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 10) d744 = true := checkDesubTree_branchP_of rfl d744_l0_ok
private def d743_l10 : List DesubTree := d744 :: d743_tl
private theorem d743_l10_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 10 d743_l10 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 9) d747 = true := rfl
private def d743_l9 : List DesubTree := d747 :: d743_l10
private theorem d743_l9_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 9 d743_l9 = true := checkDesubChildren_cons_of d747_ok d743_l10_ok
private def d748_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 8) 0 F 2 d748_tl = true := rfl
private def d749 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2168 ((A0.setS 0 8).setP 0 1) d749 = true := rfl
private def d748_l1 : List DesubTree := d749 :: d748_tl
private theorem d748_l1_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 8) 0 F 1 d748_l1 = true := checkDesubChildren_cons_of d749_ok d748_tl_ok
private def d750 : DesubTree := (DR 0)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2168 ((A0.setS 0 8).setP 0 0) d750 = true := rfl
private def d748_l0 : List DesubTree := d750 :: d748_l1
private theorem d748_l0_ok : checkDesubChildren certSigmaS1Tbl st_2168 (A0.setS 0 8) 0 F 0 d748_l0 = true := checkDesubChildren_cons_of d750_ok d748_l1_ok
private def d748 : DesubTree := BP 0 d748_l0
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 8) d748 = true := checkDesubTree_branchP_of rfl d748_l0_ok
private def d743_l8 : List DesubTree := d748 :: d743_l9
private theorem d743_l8_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 8 d743_l8 = true := checkDesubChildren_cons_of d748_ok d743_l9_ok
private def d751 : DesubTree := (DL 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 7) d751 = true := rfl
private def d743_l7 : List DesubTree := d751 :: d743_l8
private theorem d743_l7_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 7 d743_l7 = true := checkDesubChildren_cons_of d751_ok d743_l8_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 6) d752 = true := rfl
private def d743_l6 : List DesubTree := d752 :: d743_l7
private theorem d743_l6_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 6 d743_l6 = true := checkDesubChildren_cons_of d752_ok d743_l7_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 5) d753 = true := rfl
private def d743_l5 : List DesubTree := d753 :: d743_l6
private theorem d743_l5_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 5 d743_l5 = true := checkDesubChildren_cons_of d753_ok d743_l6_ok
private def d754 : DesubTree := (DL 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 4) d754 = true := rfl
private def d743_l4 : List DesubTree := d754 :: d743_l5
private theorem d743_l4_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 4 d743_l4 = true := checkDesubChildren_cons_of d754_ok d743_l5_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 3) d755 = true := rfl
private def d743_l3 : List DesubTree := d755 :: d743_l4
private theorem d743_l3_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 3 d743_l3 = true := checkDesubChildren_cons_of d755_ok d743_l4_ok
private def d756 : DesubTree := (DL 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 2) d756 = true := rfl
private def d743_l2 : List DesubTree := d756 :: d743_l3
private theorem d743_l2_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 2 d743_l2 = true := checkDesubChildren_cons_of d756_ok d743_l3_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 1) d757 = true := rfl
private def d743_l1 : List DesubTree := d757 :: d743_l2
private theorem d743_l1_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 1 d743_l1 = true := checkDesubChildren_cons_of d757_ok d743_l2_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2168 (A0.setS 0 0) d758 = true := rfl
private def d743_l0 : List DesubTree := d758 :: d743_l1
private theorem d743_l0_ok : checkDesubChildren certSigmaS1Tbl st_2168 A0 0 T 0 d743_l0 = true := checkDesubChildren_cons_of d758_ok d743_l1_ok
private def d743 : DesubTree := BS 0 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2168 A0 d743 = true := checkDesubTree_branchS_of rfl d743_l0_ok
private theorem st_2168_ok : ∃ st mv, certSigmaS1Tbl.get 2168 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2168) (mv := MD d743) rfl (checkSigmaMove_desub_of rfl d743_ok)

private def st_2169 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 3)
private def d759_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS1Tbl st_2169 A0 0 F 2 d759_tl = true := rfl
private def d760_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d760_tl_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 9 d760_tl = true := rfl
private def d761 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 8) d761 = true := rfl
private def d760_l8 : List DesubTree := d761 :: d760_tl
private theorem d760_l8_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 8 d760_l8 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 7) d762 = true := rfl
private def d760_l7 : List DesubTree := d762 :: d760_l8
private theorem d760_l7_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 7 d760_l7 = true := checkDesubChildren_cons_of d762_ok d760_l8_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 6) d763 = true := rfl
private def d760_l6 : List DesubTree := d763 :: d760_l7
private theorem d760_l6_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 6 d760_l6 = true := checkDesubChildren_cons_of d763_ok d760_l7_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 5) d764 = true := rfl
private def d760_l5 : List DesubTree := d764 :: d760_l6
private theorem d760_l5_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 5 d760_l5 = true := checkDesubChildren_cons_of d764_ok d760_l6_ok
private def d765 : DesubTree := (DL 0)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 4) d765 = true := rfl
private def d760_l4 : List DesubTree := d765 :: d760_l5
private theorem d760_l4_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 4 d760_l4 = true := checkDesubChildren_cons_of d765_ok d760_l5_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 3) d766 = true := rfl
private def d760_l3 : List DesubTree := d766 :: d760_l4
private theorem d760_l3_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 3 d760_l3 = true := checkDesubChildren_cons_of d766_ok d760_l4_ok
private def d767 : DesubTree := (DL 0)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 2) d767 = true := rfl
private def d760_l2 : List DesubTree := d767 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 2 d760_l2 = true := checkDesubChildren_cons_of d767_ok d760_l3_ok
private def d768 : DesubTree := (DL 0)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 1) d768 = true := rfl
private def d760_l1 : List DesubTree := d768 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 1 d760_l1 = true := checkDesubChildren_cons_of d768_ok d760_l2_ok
private def d769 : DesubTree := (DL 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2169 ((A0.setP 0 1).setS 0 0) d769 = true := rfl
private def d760_l0 : List DesubTree := d769 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS1Tbl st_2169 (A0.setP 0 1) 0 T 0 d760_l0 = true := checkDesubChildren_cons_of d769_ok d760_l1_ok
private def d760 : DesubTree := BS 0 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2169 (A0.setP 0 1) d760 = true := checkDesubTree_branchS_of rfl d760_l0_ok
private def d759_l1 : List DesubTree := d760 :: d759_tl
private theorem d759_l1_ok : checkDesubChildren certSigmaS1Tbl st_2169 A0 0 F 1 d759_l1 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d770 : DesubTree := (DR 0)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2169 (A0.setP 0 0) d770 = true := rfl
private def d759_l0 : List DesubTree := d770 :: d759_l1
private theorem d759_l0_ok : checkDesubChildren certSigmaS1Tbl st_2169 A0 0 F 0 d759_l0 = true := checkDesubChildren_cons_of d770_ok d759_l1_ok
private def d759 : DesubTree := BP 0 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2169 A0 d759 = true := checkDesubTree_branchP_of rfl d759_l0_ok
private theorem st_2169_ok : ∃ st mv, certSigmaS1Tbl.get 2169 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2169) (mv := MD d759) rfl (checkSigmaMove_desub_of rfl d759_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2170 sl2 = true := rfl

private def st_2171 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 3)
private def d771_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d771_tl_ok : checkDesubChildren certSigmaS1Tbl st_2171 A0 0 T 0 d771_tl = true := rfl
private def d771 : DesubTree := BS 0 d771_tl
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2171 A0 d771 = true := checkDesubTree_branchS_of rfl d771_tl_ok
private theorem st_2171_ok : ∃ st mv, certSigmaS1Tbl.get 2171 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2171) (mv := MD d771) rfl (checkSigmaMove_desub_of rfl d771_ok)

private def st_2172 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d772_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d772_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 A0 0 F 2 d772_tl = true := rfl
private def d773_tl : List DesubTree := []
private theorem d773_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 11 d773_tl = true := rfl
private def d774_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d774_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 10) 1 F 2 d774_tl = true := rfl
private def d775_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d775_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d775_tl = true := rfl
private def d776 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d776 = true := rfl
private def d775_l8 : List DesubTree := d776 :: d775_tl
private theorem d775_l8_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d775_l8 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d777 = true := rfl
private def d775_l7 : List DesubTree := d777 :: d775_l8
private theorem d775_l7_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d775_l7 = true := checkDesubChildren_cons_of d777_ok d775_l8_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d778 = true := rfl
private def d775_l6 : List DesubTree := d778 :: d775_l7
private theorem d775_l6_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d775_l6 = true := checkDesubChildren_cons_of d778_ok d775_l7_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d779 = true := rfl
private def d775_l5 : List DesubTree := d779 :: d775_l6
private theorem d775_l5_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d775_l5 = true := checkDesubChildren_cons_of d779_ok d775_l6_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d780 = true := rfl
private def d775_l4 : List DesubTree := d780 :: d775_l5
private theorem d775_l4_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d775_l4 = true := checkDesubChildren_cons_of d780_ok d775_l5_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d781 = true := rfl
private def d775_l3 : List DesubTree := d781 :: d775_l4
private theorem d775_l3_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d775_l3 = true := checkDesubChildren_cons_of d781_ok d775_l4_ok
private def d782 : DesubTree := (DL 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d782 = true := rfl
private def d775_l2 : List DesubTree := d782 :: d775_l3
private theorem d775_l2_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d775_l2 = true := checkDesubChildren_cons_of d782_ok d775_l3_ok
private def d783 : DesubTree := (DL 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d783 = true := rfl
private def d775_l1 : List DesubTree := d783 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d775_l1 = true := checkDesubChildren_cons_of d783_ok d775_l2_ok
private def d784 : DesubTree := (DL 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d784 = true := rfl
private def d775_l0 : List DesubTree := d784 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d775_l0 = true := checkDesubChildren_cons_of d784_ok d775_l1_ok
private def d775 : DesubTree := BS 0 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 1) d775 = true := checkDesubTree_branchS_of rfl d775_l0_ok
private def d774_l1 : List DesubTree := d775 :: d774_tl
private theorem d774_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 10) 1 F 1 d774_l1 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d785 : DesubTree := (DR 4)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 10).setP 1 0) d785 = true := rfl
private def d774_l0 : List DesubTree := d785 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 10) 1 F 0 d774_l0 = true := checkDesubChildren_cons_of d785_ok d774_l1_ok
private def d774 : DesubTree := BP 1 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 10) d774 = true := checkDesubTree_branchP_of rfl d774_l0_ok
private def d773_l10 : List DesubTree := d774 :: d773_tl
private theorem d773_l10_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 10 d773_l10 = true := checkDesubChildren_cons_of d774_ok d773_tl_ok
private def d786 : DesubTree := (DG 2 0)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 9) d786 = true := rfl
private def d773_l9 : List DesubTree := d786 :: d773_l10
private theorem d773_l9_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 9 d773_l9 = true := checkDesubChildren_cons_of d786_ok d773_l10_ok
private def d787_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 8) 1 F 2 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d788_tl_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d788_tl = true := rfl
private def d789 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d789 = true := rfl
private def d788_l8 : List DesubTree := d789 :: d788_tl
private theorem d788_l8_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d788_l8 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d790 = true := rfl
private def d788_l7 : List DesubTree := d790 :: d788_l8
private theorem d788_l7_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d788_l7 = true := checkDesubChildren_cons_of d790_ok d788_l8_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d791 = true := rfl
private def d788_l6 : List DesubTree := d791 :: d788_l7
private theorem d788_l6_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d788_l6 = true := checkDesubChildren_cons_of d791_ok d788_l7_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d792 = true := rfl
private def d788_l5 : List DesubTree := d792 :: d788_l6
private theorem d788_l5_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d788_l5 = true := checkDesubChildren_cons_of d792_ok d788_l6_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d793 = true := rfl
private def d788_l4 : List DesubTree := d793 :: d788_l5
private theorem d788_l4_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d788_l4 = true := checkDesubChildren_cons_of d793_ok d788_l5_ok
private def d794 : DesubTree := (DL 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d794 = true := rfl
private def d788_l3 : List DesubTree := d794 :: d788_l4
private theorem d788_l3_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d788_l3 = true := checkDesubChildren_cons_of d794_ok d788_l4_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d795 = true := rfl
private def d788_l2 : List DesubTree := d795 :: d788_l3
private theorem d788_l2_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d788_l2 = true := checkDesubChildren_cons_of d795_ok d788_l3_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d796 = true := rfl
private def d788_l1 : List DesubTree := d796 :: d788_l2
private theorem d788_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d788_l1 = true := checkDesubChildren_cons_of d796_ok d788_l2_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2172 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d797 = true := rfl
private def d788_l0 : List DesubTree := d797 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d788_l0 = true := checkDesubChildren_cons_of d797_ok d788_l1_ok
private def d788 : DesubTree := BS 0 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 1) d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def d787_l1 : List DesubTree := d788 :: d787_tl
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 8) 1 F 1 d787_l1 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d798 : DesubTree := (DR 4)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2172 (((A0.setP 0 1).setS 1 8).setP 1 0) d798 = true := rfl
private def d787_l0 : List DesubTree := d798 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 8) 1 F 0 d787_l0 = true := checkDesubChildren_cons_of d798_ok d787_l1_ok
private def d787 : DesubTree := BP 1 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 8) d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def d773_l8 : List DesubTree := d787 :: d773_l9
private theorem d773_l8_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 8 d773_l8 = true := checkDesubChildren_cons_of d787_ok d773_l9_ok
private def d799 : DesubTree := (DG 2 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 7) d799 = true := rfl
private def d773_l7 : List DesubTree := d799 :: d773_l8
private theorem d773_l7_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 7 d773_l7 = true := checkDesubChildren_cons_of d799_ok d773_l8_ok
private def d800 : DesubTree := (DG 2 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 6) d800 = true := rfl
private def d773_l6 : List DesubTree := d800 :: d773_l7
private theorem d773_l6_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 6 d773_l6 = true := checkDesubChildren_cons_of d800_ok d773_l7_ok
private def d801 : DesubTree := (DG 2 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 5) d801 = true := rfl
private def d773_l5 : List DesubTree := d801 :: d773_l6
private theorem d773_l5_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 5 d773_l5 = true := checkDesubChildren_cons_of d801_ok d773_l6_ok
private def d802 : DesubTree := (DG 2 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 4) d802 = true := rfl
private def d773_l4 : List DesubTree := d802 :: d773_l5
private theorem d773_l4_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 4 d773_l4 = true := checkDesubChildren_cons_of d802_ok d773_l5_ok
private def d803 : DesubTree := (DG 2 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 3) d803 = true := rfl
private def d773_l3 : List DesubTree := d803 :: d773_l4
private theorem d773_l3_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 3 d773_l3 = true := checkDesubChildren_cons_of d803_ok d773_l4_ok
private def d804 : DesubTree := (DG 2 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 2) d804 = true := rfl
private def d773_l2 : List DesubTree := d804 :: d773_l3
private theorem d773_l2_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 2 d773_l2 = true := checkDesubChildren_cons_of d804_ok d773_l3_ok
private def d805 : DesubTree := (DG 2 0)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 1) d805 = true := rfl
private def d773_l1 : List DesubTree := d805 :: d773_l2
private theorem d773_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 1 d773_l1 = true := checkDesubChildren_cons_of d805_ok d773_l2_ok
private def d806 : DesubTree := (DG 2 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2172 ((A0.setP 0 1).setS 1 0) d806 = true := rfl
private def d773_l0 : List DesubTree := d806 :: d773_l1
private theorem d773_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 (A0.setP 0 1) 1 T 0 d773_l0 = true := checkDesubChildren_cons_of d806_ok d773_l1_ok
private def d773 : DesubTree := BS 1 d773_l0
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2172 (A0.setP 0 1) d773 = true := checkDesubTree_branchS_of rfl d773_l0_ok
private def d772_l1 : List DesubTree := d773 :: d772_tl
private theorem d772_l1_ok : checkDesubChildren certSigmaS1Tbl st_2172 A0 0 F 1 d772_l1 = true := checkDesubChildren_cons_of d773_ok d772_tl_ok
private def d807 : DesubTree := (DR 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2172 (A0.setP 0 0) d807 = true := rfl
private def d772_l0 : List DesubTree := d807 :: d772_l1
private theorem d772_l0_ok : checkDesubChildren certSigmaS1Tbl st_2172 A0 0 F 0 d772_l0 = true := checkDesubChildren_cons_of d807_ok d772_l1_ok
private def d772 : DesubTree := BP 0 d772_l0
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2172 A0 d772 = true := checkDesubTree_branchP_of rfl d772_l0_ok
private theorem st_2172_ok : ∃ st mv, certSigmaS1Tbl.get 2172 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2172) (mv := MD d772) rfl (checkSigmaMove_desub_of rfl d772_ok)

private def st_2173 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d808_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d808_tl_ok : checkDesubChildren certSigmaS1Tbl st_2173 A0 0 F 2 d808_tl = true := rfl
private def d809_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d809_tl_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 9 d809_tl = true := rfl
private def d810 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 8) d810 = true := rfl
private def d809_l8 : List DesubTree := d810 :: d809_tl
private theorem d809_l8_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 8 d809_l8 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 7) d811 = true := rfl
private def d809_l7 : List DesubTree := d811 :: d809_l8
private theorem d809_l7_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 7 d809_l7 = true := checkDesubChildren_cons_of d811_ok d809_l8_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 6) d812 = true := rfl
private def d809_l6 : List DesubTree := d812 :: d809_l7
private theorem d809_l6_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 6 d809_l6 = true := checkDesubChildren_cons_of d812_ok d809_l7_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 5) d813 = true := rfl
private def d809_l5 : List DesubTree := d813 :: d809_l6
private theorem d809_l5_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 5 d809_l5 = true := checkDesubChildren_cons_of d813_ok d809_l6_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 4) d814 = true := rfl
private def d809_l4 : List DesubTree := d814 :: d809_l5
private theorem d809_l4_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 4 d809_l4 = true := checkDesubChildren_cons_of d814_ok d809_l5_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 3) d815 = true := rfl
private def d809_l3 : List DesubTree := d815 :: d809_l4
private theorem d809_l3_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 3 d809_l3 = true := checkDesubChildren_cons_of d815_ok d809_l4_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 2) d816 = true := rfl
private def d809_l2 : List DesubTree := d816 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 2 d809_l2 = true := checkDesubChildren_cons_of d816_ok d809_l3_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 1) d817 = true := rfl
private def d809_l1 : List DesubTree := d817 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 1 d809_l1 = true := checkDesubChildren_cons_of d817_ok d809_l2_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2173 ((A0.setP 0 1).setS 0 0) d818 = true := rfl
private def d809_l0 : List DesubTree := d818 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS1Tbl st_2173 (A0.setP 0 1) 0 T 0 d809_l0 = true := checkDesubChildren_cons_of d818_ok d809_l1_ok
private def d809 : DesubTree := BS 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2173 (A0.setP 0 1) d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def d808_l1 : List DesubTree := d809 :: d808_tl
private theorem d808_l1_ok : checkDesubChildren certSigmaS1Tbl st_2173 A0 0 F 1 d808_l1 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d819 : DesubTree := (DR 0)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2173 (A0.setP 0 0) d819 = true := rfl
private def d808_l0 : List DesubTree := d819 :: d808_l1
private theorem d808_l0_ok : checkDesubChildren certSigmaS1Tbl st_2173 A0 0 F 0 d808_l0 = true := checkDesubChildren_cons_of d819_ok d808_l1_ok
private def d808 : DesubTree := BP 0 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2173 A0 d808 = true := checkDesubTree_branchP_of rfl d808_l0_ok
private theorem st_2173_ok : ∃ st mv, certSigmaS1Tbl.get 2173 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2173) (mv := MD d808) rfl (checkSigmaMove_desub_of rfl d808_ok)

private def st_2174 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d820_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS1Tbl st_2174 A0 0 F 2 d820_tl = true := rfl
private def d821_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d821_tl_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 9 d821_tl = true := rfl
private def d822 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 8) d822 = true := rfl
private def d821_l8 : List DesubTree := d822 :: d821_tl
private theorem d821_l8_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 8 d821_l8 = true := checkDesubChildren_cons_of d822_ok d821_tl_ok
private def d823 : DesubTree := (DL 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 7) d823 = true := rfl
private def d821_l7 : List DesubTree := d823 :: d821_l8
private theorem d821_l7_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 7 d821_l7 = true := checkDesubChildren_cons_of d823_ok d821_l8_ok
private def d824 : DesubTree := (DL 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 6) d824 = true := rfl
private def d821_l6 : List DesubTree := d824 :: d821_l7
private theorem d821_l6_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 6 d821_l6 = true := checkDesubChildren_cons_of d824_ok d821_l7_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 5) d825 = true := rfl
private def d821_l5 : List DesubTree := d825 :: d821_l6
private theorem d821_l5_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 5 d821_l5 = true := checkDesubChildren_cons_of d825_ok d821_l6_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 4) d826 = true := rfl
private def d821_l4 : List DesubTree := d826 :: d821_l5
private theorem d821_l4_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 4 d821_l4 = true := checkDesubChildren_cons_of d826_ok d821_l5_ok
private def d827 : DesubTree := (DL 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 3) d827 = true := rfl
private def d821_l3 : List DesubTree := d827 :: d821_l4
private theorem d821_l3_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 3 d821_l3 = true := checkDesubChildren_cons_of d827_ok d821_l4_ok
private def d828 : DesubTree := (DL 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 2) d828 = true := rfl
private def d821_l2 : List DesubTree := d828 :: d821_l3
private theorem d821_l2_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 2 d821_l2 = true := checkDesubChildren_cons_of d828_ok d821_l3_ok
private def d829 : DesubTree := (DL 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 1) d829 = true := rfl
private def d821_l1 : List DesubTree := d829 :: d821_l2
private theorem d821_l1_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 1 d821_l1 = true := checkDesubChildren_cons_of d829_ok d821_l2_ok
private def d830 : DesubTree := (DL 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2174 ((A0.setP 0 1).setS 0 0) d830 = true := rfl
private def d821_l0 : List DesubTree := d830 :: d821_l1
private theorem d821_l0_ok : checkDesubChildren certSigmaS1Tbl st_2174 (A0.setP 0 1) 0 T 0 d821_l0 = true := checkDesubChildren_cons_of d830_ok d821_l1_ok
private def d821 : DesubTree := BS 0 d821_l0
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2174 (A0.setP 0 1) d821 = true := checkDesubTree_branchS_of rfl d821_l0_ok
private def d820_l1 : List DesubTree := d821 :: d820_tl
private theorem d820_l1_ok : checkDesubChildren certSigmaS1Tbl st_2174 A0 0 F 1 d820_l1 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d831 : DesubTree := (DR 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2174 (A0.setP 0 0) d831 = true := rfl
private def d820_l0 : List DesubTree := d831 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS1Tbl st_2174 A0 0 F 0 d820_l0 = true := checkDesubChildren_cons_of d831_ok d820_l1_ok
private def d820 : DesubTree := BP 0 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2174 A0 d820 = true := checkDesubTree_branchP_of rfl d820_l0_ok
private theorem st_2174_ok : ∃ st mv, certSigmaS1Tbl.get 2174 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2174) (mv := MD d820) rfl (checkSigmaMove_desub_of rfl d820_ok)

private def st_2175 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 3)
private def d832_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d832_tl_ok : checkDesubChildren certSigmaS1Tbl st_2175 A0 0 F 2 d832_tl = true := rfl
private def d833_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 9 d833_tl = true := rfl
private def d834 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 8) d834 = true := rfl
private def d833_l8 : List DesubTree := d834 :: d833_tl
private theorem d833_l8_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 8 d833_l8 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DL 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 7) d835 = true := rfl
private def d833_l7 : List DesubTree := d835 :: d833_l8
private theorem d833_l7_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 7 d833_l7 = true := checkDesubChildren_cons_of d835_ok d833_l8_ok
private def d836 : DesubTree := (DL 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 6) d836 = true := rfl
private def d833_l6 : List DesubTree := d836 :: d833_l7
private theorem d833_l6_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 6 d833_l6 = true := checkDesubChildren_cons_of d836_ok d833_l7_ok
private def d837 : DesubTree := (DL 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 5) d837 = true := rfl
private def d833_l5 : List DesubTree := d837 :: d833_l6
private theorem d833_l5_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 5 d833_l5 = true := checkDesubChildren_cons_of d837_ok d833_l6_ok
private def d838 : DesubTree := (DL 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 4) d838 = true := rfl
private def d833_l4 : List DesubTree := d838 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 4 d833_l4 = true := checkDesubChildren_cons_of d838_ok d833_l5_ok
private def d839 : DesubTree := (DL 0)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 3) d839 = true := rfl
private def d833_l3 : List DesubTree := d839 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 3 d833_l3 = true := checkDesubChildren_cons_of d839_ok d833_l4_ok
private def d840 : DesubTree := (DL 0)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 2) d840 = true := rfl
private def d833_l2 : List DesubTree := d840 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 2 d833_l2 = true := checkDesubChildren_cons_of d840_ok d833_l3_ok
private def d841 : DesubTree := (DL 0)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 1) d841 = true := rfl
private def d833_l1 : List DesubTree := d841 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 1 d833_l1 = true := checkDesubChildren_cons_of d841_ok d833_l2_ok
private def d842 : DesubTree := (DL 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2175 ((A0.setP 0 1).setS 0 0) d842 = true := rfl
private def d833_l0 : List DesubTree := d842 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_2175 (A0.setP 0 1) 0 T 0 d833_l0 = true := checkDesubChildren_cons_of d842_ok d833_l1_ok
private def d833 : DesubTree := BS 0 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2175 (A0.setP 0 1) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d832_l1 : List DesubTree := d833 :: d832_tl
private theorem d832_l1_ok : checkDesubChildren certSigmaS1Tbl st_2175 A0 0 F 1 d832_l1 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d843 : DesubTree := (DR 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2175 (A0.setP 0 0) d843 = true := rfl
private def d832_l0 : List DesubTree := d843 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS1Tbl st_2175 A0 0 F 0 d832_l0 = true := checkDesubChildren_cons_of d843_ok d832_l1_ok
private def d832 : DesubTree := BP 0 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2175 A0 d832 = true := checkDesubTree_branchP_of rfl d832_l0_ok
private theorem st_2175_ok : ∃ st mv, certSigmaS1Tbl.get 2175 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2175) (mv := MD d832) rfl (checkSigmaMove_desub_of rfl d832_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2176 sl3 = true := rfl

private def st_2178 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def d844_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS1Tbl st_2178 A0 0 F 2 d844_tl = true := rfl
private def d845_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d845_tl_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 9 d845_tl = true := rfl
private def d846 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 8) d846 = true := rfl
private def d845_l8 : List DesubTree := d846 :: d845_tl
private theorem d845_l8_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 8 d845_l8 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d847 : DesubTree := (DL 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 7) d847 = true := rfl
private def d845_l7 : List DesubTree := d847 :: d845_l8
private theorem d845_l7_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 7 d845_l7 = true := checkDesubChildren_cons_of d847_ok d845_l8_ok
private def d848 : DesubTree := (DL 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 6) d848 = true := rfl
private def d845_l6 : List DesubTree := d848 :: d845_l7
private theorem d845_l6_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 6 d845_l6 = true := checkDesubChildren_cons_of d848_ok d845_l7_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 5) d849 = true := rfl
private def d845_l5 : List DesubTree := d849 :: d845_l6
private theorem d845_l5_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 5 d845_l5 = true := checkDesubChildren_cons_of d849_ok d845_l6_ok
private def d850 : DesubTree := (DL 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 4) d850 = true := rfl
private def d845_l4 : List DesubTree := d850 :: d845_l5
private theorem d845_l4_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 4 d845_l4 = true := checkDesubChildren_cons_of d850_ok d845_l5_ok
private def d851 : DesubTree := (DL 0)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 3) d851 = true := rfl
private def d845_l3 : List DesubTree := d851 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 3 d845_l3 = true := checkDesubChildren_cons_of d851_ok d845_l4_ok
private def d852 : DesubTree := (DL 0)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 2) d852 = true := rfl
private def d845_l2 : List DesubTree := d852 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 2 d845_l2 = true := checkDesubChildren_cons_of d852_ok d845_l3_ok
private def d853 : DesubTree := (DL 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 1) d853 = true := rfl
private def d845_l1 : List DesubTree := d853 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 1 d845_l1 = true := checkDesubChildren_cons_of d853_ok d845_l2_ok
private def d854 : DesubTree := (DL 0)
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2178 ((A0.setP 0 1).setS 0 0) d854 = true := rfl
private def d845_l0 : List DesubTree := d854 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS1Tbl st_2178 (A0.setP 0 1) 0 T 0 d845_l0 = true := checkDesubChildren_cons_of d854_ok d845_l1_ok
private def d845 : DesubTree := BS 0 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2178 (A0.setP 0 1) d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private def d844_l1 : List DesubTree := d845 :: d844_tl
private theorem d844_l1_ok : checkDesubChildren certSigmaS1Tbl st_2178 A0 0 F 1 d844_l1 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d855 : DesubTree := (DR 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2178 (A0.setP 0 0) d855 = true := rfl
private def d844_l0 : List DesubTree := d855 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS1Tbl st_2178 A0 0 F 0 d844_l0 = true := checkDesubChildren_cons_of d855_ok d844_l1_ok
private def d844 : DesubTree := BP 0 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2178 A0 d844 = true := checkDesubTree_branchP_of rfl d844_l0_ok
private theorem st_2178_ok : ∃ st mv, certSigmaS1Tbl.get 2178 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2178) (mv := MD d844) rfl (checkSigmaMove_desub_of rfl d844_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2179 sl4 = true := rfl

private def st_2180 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F])] 7)
private def d856_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d856_tl_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 7 d856_tl = true := rfl
private def d857_tl : List DesubTree := [(DG 2 1)]
private theorem d857_tl_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 8 d857_tl = true := rfl
private def d858_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d858_tl_ok : checkDesubChildren certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 7) 1 T 0 d858_tl = true := rfl
private def d858 : DesubTree := BS 1 d858_tl
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 7) d858 = true := checkDesubTree_branchS_of rfl d858_tl_ok
private def d857_l7 : List DesubTree := d858 :: d857_tl
private theorem d857_l7_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 7 d857_l7 = true := checkDesubChildren_cons_of d858_ok d857_tl_ok
private def d859 : DesubTree := (DG 2 1)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 6) d859 = true := rfl
private def d857_l6 : List DesubTree := d859 :: d857_l7
private theorem d857_l6_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 6 d857_l6 = true := checkDesubChildren_cons_of d859_ok d857_l7_ok
private def d860 : DesubTree := (DG 2 1)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 5) d860 = true := rfl
private def d857_l5 : List DesubTree := d860 :: d857_l6
private theorem d857_l5_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 5 d857_l5 = true := checkDesubChildren_cons_of d860_ok d857_l6_ok
private def d861 : DesubTree := (DG 2 1)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 4) d861 = true := rfl
private def d857_l4 : List DesubTree := d861 :: d857_l5
private theorem d857_l4_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 4 d857_l4 = true := checkDesubChildren_cons_of d861_ok d857_l5_ok
private def d862 : DesubTree := (DG 2 1)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 3) d862 = true := rfl
private def d857_l3 : List DesubTree := d862 :: d857_l4
private theorem d857_l3_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 3 d857_l3 = true := checkDesubChildren_cons_of d862_ok d857_l4_ok
private def d863 : DesubTree := (DG 2 1)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 2) d863 = true := rfl
private def d857_l2 : List DesubTree := d863 :: d857_l3
private theorem d857_l2_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 2 d857_l2 = true := checkDesubChildren_cons_of d863_ok d857_l3_ok
private def d864 : DesubTree := (DG 2 1)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 1) d864 = true := rfl
private def d857_l1 : List DesubTree := d864 :: d857_l2
private theorem d857_l1_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 1 d857_l1 = true := checkDesubChildren_cons_of d864_ok d857_l2_ok
private def d865 : DesubTree := (DG 2 1)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2180 ((A0.setS 0 6).setP 1 0) d865 = true := rfl
private def d857_l0 : List DesubTree := d865 :: d857_l1
private theorem d857_l0_ok : checkDesubChildren certSigmaS1Tbl st_2180 (A0.setS 0 6) 1 F 0 d857_l0 = true := checkDesubChildren_cons_of d865_ok d857_l1_ok
private def d857 : DesubTree := BP 1 d857_l0
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 6) d857 = true := checkDesubTree_branchP_of rfl d857_l0_ok
private def d856_l6 : List DesubTree := d857 :: d856_tl
private theorem d856_l6_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 6 d856_l6 = true := checkDesubChildren_cons_of d857_ok d856_tl_ok
private def d866 : DesubTree := (DL 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 5) d866 = true := rfl
private def d856_l5 : List DesubTree := d866 :: d856_l6
private theorem d856_l5_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 5 d856_l5 = true := checkDesubChildren_cons_of d866_ok d856_l6_ok
private def d867 : DesubTree := (DL 0)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 4) d867 = true := rfl
private def d856_l4 : List DesubTree := d867 :: d856_l5
private theorem d856_l4_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 4 d856_l4 = true := checkDesubChildren_cons_of d867_ok d856_l5_ok
private def d868 : DesubTree := (DL 0)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 3) d868 = true := rfl
private def d856_l3 : List DesubTree := d868 :: d856_l4
private theorem d856_l3_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 3 d856_l3 = true := checkDesubChildren_cons_of d868_ok d856_l4_ok
private def d869 : DesubTree := (DL 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 2) d869 = true := rfl
private def d856_l2 : List DesubTree := d869 :: d856_l3
private theorem d856_l2_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 2 d856_l2 = true := checkDesubChildren_cons_of d869_ok d856_l3_ok
private def d870 : DesubTree := (DL 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 1) d870 = true := rfl
private def d856_l1 : List DesubTree := d870 :: d856_l2
private theorem d856_l1_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 1 d856_l1 = true := checkDesubChildren_cons_of d870_ok d856_l2_ok
private def d871 : DesubTree := (DL 0)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2180 (A0.setS 0 0) d871 = true := rfl
private def d856_l0 : List DesubTree := d871 :: d856_l1
private theorem d856_l0_ok : checkDesubChildren certSigmaS1Tbl st_2180 A0 0 T 0 d856_l0 = true := checkDesubChildren_cons_of d871_ok d856_l1_ok
private def d856 : DesubTree := BS 0 d856_l0
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2180 A0 d856 = true := checkDesubTree_branchS_of rfl d856_l0_ok
private theorem st_2180_ok : ∃ st mv, certSigmaS1Tbl.get 2180 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2180) (mv := MD d856) rfl (checkSigmaMove_desub_of rfl d856_ok)

private def st_2181 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F])] 7)
private def d872_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d872_tl_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 7 d872_tl = true := rfl
private def d873_tl : List DesubTree := [(DG 2 1)]
private theorem d873_tl_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 8 d873_tl = true := rfl
private def d874_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d874_tl_ok : checkDesubChildren certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 7) 1 T 0 d874_tl = true := rfl
private def d874 : DesubTree := BS 1 d874_tl
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 7) d874 = true := checkDesubTree_branchS_of rfl d874_tl_ok
private def d873_l7 : List DesubTree := d874 :: d873_tl
private theorem d873_l7_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 7 d873_l7 = true := checkDesubChildren_cons_of d874_ok d873_tl_ok
private def d875 : DesubTree := (DG 2 1)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 6) d875 = true := rfl
private def d873_l6 : List DesubTree := d875 :: d873_l7
private theorem d873_l6_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 6 d873_l6 = true := checkDesubChildren_cons_of d875_ok d873_l7_ok
private def d876 : DesubTree := (DG 2 1)
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 5) d876 = true := rfl
private def d873_l5 : List DesubTree := d876 :: d873_l6
private theorem d873_l5_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 5 d873_l5 = true := checkDesubChildren_cons_of d876_ok d873_l6_ok
private def d877 : DesubTree := (DG 2 1)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 4) d877 = true := rfl
private def d873_l4 : List DesubTree := d877 :: d873_l5
private theorem d873_l4_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 4 d873_l4 = true := checkDesubChildren_cons_of d877_ok d873_l5_ok
private def d878 : DesubTree := (DG 2 1)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 3) d878 = true := rfl
private def d873_l3 : List DesubTree := d878 :: d873_l4
private theorem d873_l3_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 3 d873_l3 = true := checkDesubChildren_cons_of d878_ok d873_l4_ok
private def d879 : DesubTree := (DG 2 1)
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 2) d879 = true := rfl
private def d873_l2 : List DesubTree := d879 :: d873_l3
private theorem d873_l2_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 2 d873_l2 = true := checkDesubChildren_cons_of d879_ok d873_l3_ok
private def d880 : DesubTree := (DG 2 1)
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 1) d880 = true := rfl
private def d873_l1 : List DesubTree := d880 :: d873_l2
private theorem d873_l1_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 1 d873_l1 = true := checkDesubChildren_cons_of d880_ok d873_l2_ok
private def d881 : DesubTree := (DG 2 1)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2181 ((A0.setS 0 6).setP 1 0) d881 = true := rfl
private def d873_l0 : List DesubTree := d881 :: d873_l1
private theorem d873_l0_ok : checkDesubChildren certSigmaS1Tbl st_2181 (A0.setS 0 6) 1 F 0 d873_l0 = true := checkDesubChildren_cons_of d881_ok d873_l1_ok
private def d873 : DesubTree := BP 1 d873_l0
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 6) d873 = true := checkDesubTree_branchP_of rfl d873_l0_ok
private def d872_l6 : List DesubTree := d873 :: d872_tl
private theorem d872_l6_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 6 d872_l6 = true := checkDesubChildren_cons_of d873_ok d872_tl_ok
private def d882 : DesubTree := (DL 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 5) d882 = true := rfl
private def d872_l5 : List DesubTree := d882 :: d872_l6
private theorem d872_l5_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 5 d872_l5 = true := checkDesubChildren_cons_of d882_ok d872_l6_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 4) d883 = true := rfl
private def d872_l4 : List DesubTree := d883 :: d872_l5
private theorem d872_l4_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 4 d872_l4 = true := checkDesubChildren_cons_of d883_ok d872_l5_ok
private def d884 : DesubTree := (DL 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 3) d884 = true := rfl
private def d872_l3 : List DesubTree := d884 :: d872_l4
private theorem d872_l3_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 3 d872_l3 = true := checkDesubChildren_cons_of d884_ok d872_l4_ok
private def d885 : DesubTree := (DL 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 2) d885 = true := rfl
private def d872_l2 : List DesubTree := d885 :: d872_l3
private theorem d872_l2_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 2 d872_l2 = true := checkDesubChildren_cons_of d885_ok d872_l3_ok
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 1) d886 = true := rfl
private def d872_l1 : List DesubTree := d886 :: d872_l2
private theorem d872_l1_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 1 d872_l1 = true := checkDesubChildren_cons_of d886_ok d872_l2_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_2181 (A0.setS 0 0) d887 = true := rfl
private def d872_l0 : List DesubTree := d887 :: d872_l1
private theorem d872_l0_ok : checkDesubChildren certSigmaS1Tbl st_2181 A0 0 T 0 d872_l0 = true := checkDesubChildren_cons_of d887_ok d872_l1_ok
private def d872 : DesubTree := BS 0 d872_l0
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2181 A0 d872 = true := checkDesubTree_branchS_of rfl d872_l0_ok
private theorem st_2181_ok : ∃ st mv, certSigmaS1Tbl.get 2181 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2181) (mv := MD d872) rfl (checkSigmaMove_desub_of rfl d872_ok)

private def st_2182 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F])] 7)
private def d888_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d888_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 A0 0 F 2 d888_tl = true := rfl
private def d889_tl : List DesubTree := []
private theorem d889_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 11 d889_tl = true := rfl
private def d890_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d890_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 10) 1 F 2 d890_tl = true := rfl
private def d891_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d891_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d891_tl = true := rfl
private def d892 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d892 = true := rfl
private def d891_l8 : List DesubTree := d892 :: d891_tl
private theorem d891_l8_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d891_l8 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d893 : DesubTree := (DL 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d893 = true := rfl
private def d891_l7 : List DesubTree := d893 :: d891_l8
private theorem d891_l7_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d891_l7 = true := checkDesubChildren_cons_of d893_ok d891_l8_ok
private def d894 : DesubTree := (DL 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d894 = true := rfl
private def d891_l6 : List DesubTree := d894 :: d891_l7
private theorem d891_l6_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d891_l6 = true := checkDesubChildren_cons_of d894_ok d891_l7_ok
private def d895 : DesubTree := (DL 0)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d895 = true := rfl
private def d891_l5 : List DesubTree := d895 :: d891_l6
private theorem d891_l5_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d891_l5 = true := checkDesubChildren_cons_of d895_ok d891_l6_ok
private def d896 : DesubTree := (DL 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d896 = true := rfl
private def d891_l4 : List DesubTree := d896 :: d891_l5
private theorem d891_l4_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d891_l4 = true := checkDesubChildren_cons_of d896_ok d891_l5_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d897 = true := rfl
private def d891_l3 : List DesubTree := d897 :: d891_l4
private theorem d891_l3_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d891_l3 = true := checkDesubChildren_cons_of d897_ok d891_l4_ok
private def d898 : DesubTree := (DL 0)
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d898 = true := rfl
private def d891_l2 : List DesubTree := d898 :: d891_l3
private theorem d891_l2_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d891_l2 = true := checkDesubChildren_cons_of d898_ok d891_l3_ok
private def d899 : DesubTree := (DL 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d899 = true := rfl
private def d891_l1 : List DesubTree := d899 :: d891_l2
private theorem d891_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d891_l1 = true := checkDesubChildren_cons_of d899_ok d891_l2_ok
private def d900 : DesubTree := (DL 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d900 = true := rfl
private def d891_l0 : List DesubTree := d900 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d891_l0 = true := checkDesubChildren_cons_of d900_ok d891_l1_ok
private def d891 : DesubTree := BS 0 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 1) d891 = true := checkDesubTree_branchS_of rfl d891_l0_ok
private def d890_l1 : List DesubTree := d891 :: d890_tl
private theorem d890_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 10) 1 F 1 d890_l1 = true := checkDesubChildren_cons_of d891_ok d890_tl_ok
private def d901 : DesubTree := (DR 4)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 10).setP 1 0) d901 = true := rfl
private def d890_l0 : List DesubTree := d901 :: d890_l1
private theorem d890_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 10) 1 F 0 d890_l0 = true := checkDesubChildren_cons_of d901_ok d890_l1_ok
private def d890 : DesubTree := BP 1 d890_l0
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 10) d890 = true := checkDesubTree_branchP_of rfl d890_l0_ok
private def d889_l10 : List DesubTree := d890 :: d889_tl
private theorem d889_l10_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 10 d889_l10 = true := checkDesubChildren_cons_of d890_ok d889_tl_ok
private def d902 : DesubTree := (DG 2 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 9) d902 = true := rfl
private def d889_l9 : List DesubTree := d902 :: d889_l10
private theorem d889_l9_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 9 d889_l9 = true := checkDesubChildren_cons_of d902_ok d889_l10_ok
private def d903_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d903_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 8) 1 F 2 d903_tl = true := rfl
private def d904_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d904_tl_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d904_tl = true := rfl
private def d905 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d905 = true := rfl
private def d904_l8 : List DesubTree := d905 :: d904_tl
private theorem d904_l8_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d904_l8 = true := checkDesubChildren_cons_of d905_ok d904_tl_ok
private def d906 : DesubTree := (DL 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d906 = true := rfl
private def d904_l7 : List DesubTree := d906 :: d904_l8
private theorem d904_l7_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d904_l7 = true := checkDesubChildren_cons_of d906_ok d904_l8_ok
private def d907 : DesubTree := (DL 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d907 = true := rfl
private def d904_l6 : List DesubTree := d907 :: d904_l7
private theorem d904_l6_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d904_l6 = true := checkDesubChildren_cons_of d907_ok d904_l7_ok
private def d908 : DesubTree := (DL 0)
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d908 = true := rfl
private def d904_l5 : List DesubTree := d908 :: d904_l6
private theorem d904_l5_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d904_l5 = true := checkDesubChildren_cons_of d908_ok d904_l6_ok
private def d909 : DesubTree := (DL 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d909 = true := rfl
private def d904_l4 : List DesubTree := d909 :: d904_l5
private theorem d904_l4_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d904_l4 = true := checkDesubChildren_cons_of d909_ok d904_l5_ok
private def d910 : DesubTree := (DL 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d910 = true := rfl
private def d904_l3 : List DesubTree := d910 :: d904_l4
private theorem d904_l3_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d904_l3 = true := checkDesubChildren_cons_of d910_ok d904_l4_ok
private def d911 : DesubTree := (DL 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d911 = true := rfl
private def d904_l2 : List DesubTree := d911 :: d904_l3
private theorem d904_l2_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d904_l2 = true := checkDesubChildren_cons_of d911_ok d904_l3_ok
private def d912 : DesubTree := (DL 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d912 = true := rfl
private def d904_l1 : List DesubTree := d912 :: d904_l2
private theorem d904_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d904_l1 = true := checkDesubChildren_cons_of d912_ok d904_l2_ok
private def d913 : DesubTree := (DL 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_2182 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d913 = true := rfl
private def d904_l0 : List DesubTree := d913 :: d904_l1
private theorem d904_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d904_l0 = true := checkDesubChildren_cons_of d913_ok d904_l1_ok
private def d904 : DesubTree := BS 0 d904_l0
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 1) d904 = true := checkDesubTree_branchS_of rfl d904_l0_ok
private def d903_l1 : List DesubTree := d904 :: d903_tl
private theorem d903_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 8) 1 F 1 d903_l1 = true := checkDesubChildren_cons_of d904_ok d903_tl_ok
private def d914 : DesubTree := (DR 4)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_2182 (((A0.setP 0 1).setS 1 8).setP 1 0) d914 = true := rfl
private def d903_l0 : List DesubTree := d914 :: d903_l1
private theorem d903_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 8) 1 F 0 d903_l0 = true := checkDesubChildren_cons_of d914_ok d903_l1_ok
private def d903 : DesubTree := BP 1 d903_l0
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 8) d903 = true := checkDesubTree_branchP_of rfl d903_l0_ok
private def d889_l8 : List DesubTree := d903 :: d889_l9
private theorem d889_l8_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 8 d889_l8 = true := checkDesubChildren_cons_of d903_ok d889_l9_ok
private def d915 : DesubTree := (DG 2 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 7) d915 = true := rfl
private def d889_l7 : List DesubTree := d915 :: d889_l8
private theorem d889_l7_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 7 d889_l7 = true := checkDesubChildren_cons_of d915_ok d889_l8_ok
private def d916 : DesubTree := (DG 2 0)
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 6) d916 = true := rfl
private def d889_l6 : List DesubTree := d916 :: d889_l7
private theorem d889_l6_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 6 d889_l6 = true := checkDesubChildren_cons_of d916_ok d889_l7_ok
private def d917 : DesubTree := (DG 2 0)
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 5) d917 = true := rfl
private def d889_l5 : List DesubTree := d917 :: d889_l6
private theorem d889_l5_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 5 d889_l5 = true := checkDesubChildren_cons_of d917_ok d889_l6_ok
private def d918 : DesubTree := (DG 2 0)
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 4) d918 = true := rfl
private def d889_l4 : List DesubTree := d918 :: d889_l5
private theorem d889_l4_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 4 d889_l4 = true := checkDesubChildren_cons_of d918_ok d889_l5_ok
private def d919 : DesubTree := (DG 2 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 3) d919 = true := rfl
private def d889_l3 : List DesubTree := d919 :: d889_l4
private theorem d889_l3_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 3 d889_l3 = true := checkDesubChildren_cons_of d919_ok d889_l4_ok
private def d920 : DesubTree := (DG 2 0)
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 2) d920 = true := rfl
private def d889_l2 : List DesubTree := d920 :: d889_l3
private theorem d889_l2_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 2 d889_l2 = true := checkDesubChildren_cons_of d920_ok d889_l3_ok
private def d921 : DesubTree := (DG 2 0)
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 1) d921 = true := rfl
private def d889_l1 : List DesubTree := d921 :: d889_l2
private theorem d889_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 1 d889_l1 = true := checkDesubChildren_cons_of d921_ok d889_l2_ok
private def d922 : DesubTree := (DG 2 0)
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_2182 ((A0.setP 0 1).setS 1 0) d922 = true := rfl
private def d889_l0 : List DesubTree := d922 :: d889_l1
private theorem d889_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 (A0.setP 0 1) 1 T 0 d889_l0 = true := checkDesubChildren_cons_of d922_ok d889_l1_ok
private def d889 : DesubTree := BS 1 d889_l0
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_2182 (A0.setP 0 1) d889 = true := checkDesubTree_branchS_of rfl d889_l0_ok
private def d888_l1 : List DesubTree := d889 :: d888_tl
private theorem d888_l1_ok : checkDesubChildren certSigmaS1Tbl st_2182 A0 0 F 1 d888_l1 = true := checkDesubChildren_cons_of d889_ok d888_tl_ok
private def d923 : DesubTree := (DR 0)
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_2182 (A0.setP 0 0) d923 = true := rfl
private def d888_l0 : List DesubTree := d923 :: d888_l1
private theorem d888_l0_ok : checkDesubChildren certSigmaS1Tbl st_2182 A0 0 F 0 d888_l0 = true := checkDesubChildren_cons_of d923_ok d888_l1_ok
private def d888 : DesubTree := BP 0 d888_l0
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_2182 A0 d888 = true := checkDesubTree_branchP_of rfl d888_l0_ok
private theorem st_2182_ok : ∃ st mv, certSigmaS1Tbl.get 2182 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2182) (mv := MD d888) rfl (checkSigmaMove_desub_of rfl d888_ok)

private def st_2183 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d924_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d924_tl_ok : checkDesubChildren certSigmaS1Tbl st_2183 A0 0 F 2 d924_tl = true := rfl
private def d925_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d925_tl_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 9 d925_tl = true := rfl
private def d926 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 8) d926 = true := rfl
private def d925_l8 : List DesubTree := d926 :: d925_tl
private theorem d925_l8_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 8 d925_l8 = true := checkDesubChildren_cons_of d926_ok d925_tl_ok
private def d927 : DesubTree := (DL 0)
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 7) d927 = true := rfl
private def d925_l7 : List DesubTree := d927 :: d925_l8
private theorem d925_l7_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 7 d925_l7 = true := checkDesubChildren_cons_of d927_ok d925_l8_ok
private def d928 : DesubTree := (DL 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 6) d928 = true := rfl
private def d925_l6 : List DesubTree := d928 :: d925_l7
private theorem d925_l6_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 6 d925_l6 = true := checkDesubChildren_cons_of d928_ok d925_l7_ok
private def d929 : DesubTree := (DL 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 5) d929 = true := rfl
private def d925_l5 : List DesubTree := d929 :: d925_l6
private theorem d925_l5_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 5 d925_l5 = true := checkDesubChildren_cons_of d929_ok d925_l6_ok
private def d930 : DesubTree := (DL 0)
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 4) d930 = true := rfl
private def d925_l4 : List DesubTree := d930 :: d925_l5
private theorem d925_l4_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 4 d925_l4 = true := checkDesubChildren_cons_of d930_ok d925_l5_ok
private def d931 : DesubTree := (DL 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 3) d931 = true := rfl
private def d925_l3 : List DesubTree := d931 :: d925_l4
private theorem d925_l3_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 3 d925_l3 = true := checkDesubChildren_cons_of d931_ok d925_l4_ok
private def d932 : DesubTree := (DL 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 2) d932 = true := rfl
private def d925_l2 : List DesubTree := d932 :: d925_l3
private theorem d925_l2_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 2 d925_l2 = true := checkDesubChildren_cons_of d932_ok d925_l3_ok
private def d933 : DesubTree := (DL 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 1) d933 = true := rfl
private def d925_l1 : List DesubTree := d933 :: d925_l2
private theorem d925_l1_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 1 d925_l1 = true := checkDesubChildren_cons_of d933_ok d925_l2_ok
private def d934 : DesubTree := (DL 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_2183 ((A0.setP 0 1).setS 0 0) d934 = true := rfl
private def d925_l0 : List DesubTree := d934 :: d925_l1
private theorem d925_l0_ok : checkDesubChildren certSigmaS1Tbl st_2183 (A0.setP 0 1) 0 T 0 d925_l0 = true := checkDesubChildren_cons_of d934_ok d925_l1_ok
private def d925 : DesubTree := BS 0 d925_l0
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_2183 (A0.setP 0 1) d925 = true := checkDesubTree_branchS_of rfl d925_l0_ok
private def d924_l1 : List DesubTree := d925 :: d924_tl
private theorem d924_l1_ok : checkDesubChildren certSigmaS1Tbl st_2183 A0 0 F 1 d924_l1 = true := checkDesubChildren_cons_of d925_ok d924_tl_ok
private def d935 : DesubTree := (DR 0)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_2183 (A0.setP 0 0) d935 = true := rfl
private def d924_l0 : List DesubTree := d935 :: d924_l1
private theorem d924_l0_ok : checkDesubChildren certSigmaS1Tbl st_2183 A0 0 F 0 d924_l0 = true := checkDesubChildren_cons_of d935_ok d924_l1_ok
private def d924 : DesubTree := BP 0 d924_l0
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_2183 A0 d924 = true := checkDesubTree_branchP_of rfl d924_l0_ok
private theorem st_2183_ok : ∃ st mv, certSigmaS1Tbl.get 2183 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2183) (mv := MD d924) rfl (checkSigmaMove_desub_of rfl d924_ok)

private def st_2184 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d936_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d936_tl_ok : checkDesubChildren certSigmaS1Tbl st_2184 A0 0 F 2 d936_tl = true := rfl
private def d937_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d937_tl_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 9 d937_tl = true := rfl
private def d938 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 8) d938 = true := rfl
private def d937_l8 : List DesubTree := d938 :: d937_tl
private theorem d937_l8_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 8 d937_l8 = true := checkDesubChildren_cons_of d938_ok d937_tl_ok
private def d939 : DesubTree := (DL 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 7) d939 = true := rfl
private def d937_l7 : List DesubTree := d939 :: d937_l8
private theorem d937_l7_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 7 d937_l7 = true := checkDesubChildren_cons_of d939_ok d937_l8_ok
private def d940 : DesubTree := (DL 0)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 6) d940 = true := rfl
private def d937_l6 : List DesubTree := d940 :: d937_l7
private theorem d937_l6_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 6 d937_l6 = true := checkDesubChildren_cons_of d940_ok d937_l7_ok
private def d941 : DesubTree := (DL 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 5) d941 = true := rfl
private def d937_l5 : List DesubTree := d941 :: d937_l6
private theorem d937_l5_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 5 d937_l5 = true := checkDesubChildren_cons_of d941_ok d937_l6_ok
private def d942 : DesubTree := (DL 0)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 4) d942 = true := rfl
private def d937_l4 : List DesubTree := d942 :: d937_l5
private theorem d937_l4_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 4 d937_l4 = true := checkDesubChildren_cons_of d942_ok d937_l5_ok
private def d943 : DesubTree := (DL 0)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 3) d943 = true := rfl
private def d937_l3 : List DesubTree := d943 :: d937_l4
private theorem d937_l3_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 3 d937_l3 = true := checkDesubChildren_cons_of d943_ok d937_l4_ok
private def d944 : DesubTree := (DL 0)
private theorem d944_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 2) d944 = true := rfl
private def d937_l2 : List DesubTree := d944 :: d937_l3
private theorem d937_l2_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 2 d937_l2 = true := checkDesubChildren_cons_of d944_ok d937_l3_ok
private def d945 : DesubTree := (DL 0)
private theorem d945_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 1) d945 = true := rfl
private def d937_l1 : List DesubTree := d945 :: d937_l2
private theorem d937_l1_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 1 d937_l1 = true := checkDesubChildren_cons_of d945_ok d937_l2_ok
private def d946 : DesubTree := (DL 0)
private theorem d946_ok : checkDesubTree certSigmaS1Tbl st_2184 ((A0.setP 0 1).setS 0 0) d946 = true := rfl
private def d937_l0 : List DesubTree := d946 :: d937_l1
private theorem d937_l0_ok : checkDesubChildren certSigmaS1Tbl st_2184 (A0.setP 0 1) 0 T 0 d937_l0 = true := checkDesubChildren_cons_of d946_ok d937_l1_ok
private def d937 : DesubTree := BS 0 d937_l0
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_2184 (A0.setP 0 1) d937 = true := checkDesubTree_branchS_of rfl d937_l0_ok
private def d936_l1 : List DesubTree := d937 :: d936_tl
private theorem d936_l1_ok : checkDesubChildren certSigmaS1Tbl st_2184 A0 0 F 1 d936_l1 = true := checkDesubChildren_cons_of d937_ok d936_tl_ok
private def d947 : DesubTree := (DR 0)
private theorem d947_ok : checkDesubTree certSigmaS1Tbl st_2184 (A0.setP 0 0) d947 = true := rfl
private def d936_l0 : List DesubTree := d947 :: d936_l1
private theorem d936_l0_ok : checkDesubChildren certSigmaS1Tbl st_2184 A0 0 F 0 d936_l0 = true := checkDesubChildren_cons_of d947_ok d936_l1_ok
private def d936 : DesubTree := BP 0 d936_l0
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_2184 A0 d936 = true := checkDesubTree_branchP_of rfl d936_l0_ok
private theorem st_2184_ok : ∃ st mv, certSigmaS1Tbl.get 2184 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2184) (mv := MD d936) rfl (checkSigmaMove_desub_of rfl d936_ok)

private def st_2185 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d948_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d948_tl_ok : checkDesubChildren certSigmaS1Tbl st_2185 A0 0 F 2 d948_tl = true := rfl
private def d949_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d949_tl_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 9 d949_tl = true := rfl
private def d950 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d950_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 8) d950 = true := rfl
private def d949_l8 : List DesubTree := d950 :: d949_tl
private theorem d949_l8_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 8 d949_l8 = true := checkDesubChildren_cons_of d950_ok d949_tl_ok
private def d951 : DesubTree := (DL 0)
private theorem d951_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 7) d951 = true := rfl
private def d949_l7 : List DesubTree := d951 :: d949_l8
private theorem d949_l7_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 7 d949_l7 = true := checkDesubChildren_cons_of d951_ok d949_l8_ok
private def d952 : DesubTree := (DL 0)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 6) d952 = true := rfl
private def d949_l6 : List DesubTree := d952 :: d949_l7
private theorem d949_l6_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 6 d949_l6 = true := checkDesubChildren_cons_of d952_ok d949_l7_ok
private def d953 : DesubTree := (DL 0)
private theorem d953_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 5) d953 = true := rfl
private def d949_l5 : List DesubTree := d953 :: d949_l6
private theorem d949_l5_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 5 d949_l5 = true := checkDesubChildren_cons_of d953_ok d949_l6_ok
private def d954 : DesubTree := (DL 0)
private theorem d954_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 4) d954 = true := rfl
private def d949_l4 : List DesubTree := d954 :: d949_l5
private theorem d949_l4_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 4 d949_l4 = true := checkDesubChildren_cons_of d954_ok d949_l5_ok
private def d955 : DesubTree := (DL 0)
private theorem d955_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 3) d955 = true := rfl
private def d949_l3 : List DesubTree := d955 :: d949_l4
private theorem d949_l3_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 3 d949_l3 = true := checkDesubChildren_cons_of d955_ok d949_l4_ok
private def d956 : DesubTree := (DL 0)
private theorem d956_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 2) d956 = true := rfl
private def d949_l2 : List DesubTree := d956 :: d949_l3
private theorem d949_l2_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 2 d949_l2 = true := checkDesubChildren_cons_of d956_ok d949_l3_ok
private def d957 : DesubTree := (DL 0)
private theorem d957_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 1) d957 = true := rfl
private def d949_l1 : List DesubTree := d957 :: d949_l2
private theorem d949_l1_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 1 d949_l1 = true := checkDesubChildren_cons_of d957_ok d949_l2_ok
private def d958 : DesubTree := (DL 0)
private theorem d958_ok : checkDesubTree certSigmaS1Tbl st_2185 ((A0.setP 0 1).setS 0 0) d958 = true := rfl
private def d949_l0 : List DesubTree := d958 :: d949_l1
private theorem d949_l0_ok : checkDesubChildren certSigmaS1Tbl st_2185 (A0.setP 0 1) 0 T 0 d949_l0 = true := checkDesubChildren_cons_of d958_ok d949_l1_ok
private def d949 : DesubTree := BS 0 d949_l0
private theorem d949_ok : checkDesubTree certSigmaS1Tbl st_2185 (A0.setP 0 1) d949 = true := checkDesubTree_branchS_of rfl d949_l0_ok
private def d948_l1 : List DesubTree := d949 :: d948_tl
private theorem d948_l1_ok : checkDesubChildren certSigmaS1Tbl st_2185 A0 0 F 1 d948_l1 = true := checkDesubChildren_cons_of d949_ok d948_tl_ok
private def d959 : DesubTree := (DR 0)
private theorem d959_ok : checkDesubTree certSigmaS1Tbl st_2185 (A0.setP 0 0) d959 = true := rfl
private def d948_l0 : List DesubTree := d959 :: d948_l1
private theorem d948_l0_ok : checkDesubChildren certSigmaS1Tbl st_2185 A0 0 F 0 d948_l0 = true := checkDesubChildren_cons_of d959_ok d948_l1_ok
private def d948 : DesubTree := BP 0 d948_l0
private theorem d948_ok : checkDesubTree certSigmaS1Tbl st_2185 A0 d948 = true := checkDesubTree_branchP_of rfl d948_l0_ok
private theorem st_2185_ok : ∃ st mv, certSigmaS1Tbl.get 2185 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2185) (mv := MD d948) rfl (checkSigmaMove_desub_of rfl d948_ok)

theorem sigmaS1P31_ok :
    ∀ i, 2140 ≤ i → i < 2186 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2162
  · 
    by_cases h1 : i < 2151
    · 
      by_cases h2 : i < 2145
      · 
        by_cases h3 : i < 2142
        · 
          by_cases h4 : i < 2141
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2141; omega)
          · exact (by omega : 2141 = i) ▸ st_2141_ok
        · 
          by_cases h5 : i < 2143
          · exact (by omega : 2142 = i) ▸ st_2142_ok
          · 
            by_cases h6 : i < 2144
            · exact (by omega : 2143 = i) ▸ st_2143_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2145; omega)
      · 
        by_cases h7 : i < 2148
        · 
          by_cases h8 : i < 2146
          · exact (by omega : 2145 = i) ▸ st_2145_ok
          · 
            by_cases h9 : i < 2147
            · exact (by omega : 2146 = i) ▸ st_2146_ok
            · exact (by omega : 2147 = i) ▸ st_2147_ok
        · 
          by_cases h10 : i < 2149
          · exact (by omega : 2148 = i) ▸ st_2148_ok
          · 
            by_cases h11 : i < 2150
            · exact (by omega : 2149 = i) ▸ st_2149_ok
            · exact (by omega : 2150 = i) ▸ st_2150_ok
    · 
      by_cases h12 : i < 2156
      · 
        by_cases h13 : i < 2153
        · 
          by_cases h14 : i < 2152
          · exact (by omega : 2151 = i) ▸ st_2151_ok
          · exact (by omega : 2152 = i) ▸ st_2152_ok
        · 
          by_cases h15 : i < 2154
          · exact (by omega : 2153 = i) ▸ st_2153_ok
          · 
            by_cases h16 : i < 2155
            · exact (by omega : 2154 = i) ▸ st_2154_ok
            · exact (by omega : 2155 = i) ▸ st_2155_ok
      · 
        by_cases h17 : i < 2159
        · 
          by_cases h18 : i < 2157
          · exact (by omega : 2156 = i) ▸ st_2156_ok
          · 
            by_cases h19 : i < 2158
            · exact (by omega : 2157 = i) ▸ st_2157_ok
            · exact (by omega : 2158 = i) ▸ st_2158_ok
        · 
          by_cases h20 : i < 2160
          · exact (by omega : 2159 = i) ▸ st_2159_ok
          · 
            by_cases h21 : i < 2161
            · exact (by omega : 2160 = i) ▸ st_2160_ok
            · exact (by omega : 2161 = i) ▸ st_2161_ok
  · 
    by_cases h22 : i < 2173
    · 
      by_cases h23 : i < 2167
      · 
        by_cases h24 : i < 2164
        · 
          by_cases h25 : i < 2163
          · exact (by omega : 2162 = i) ▸ st_2162_ok
          · exact (by omega : 2163 = i) ▸ st_2163_ok
        · 
          by_cases h26 : i < 2165
          · exact (by omega : 2164 = i) ▸ st_2164_ok
          · 
            by_cases h27 : i < 2166
            · exact (by omega : 2165 = i) ▸ st_2165_ok
            · exact (by omega : 2166 = i) ▸ st_2166_ok
      · 
        by_cases h28 : i < 2170
        · 
          by_cases h29 : i < 2168
          · exact (by omega : 2167 = i) ▸ st_2167_ok
          · 
            by_cases h30 : i < 2169
            · exact (by omega : 2168 = i) ▸ st_2168_ok
            · exact (by omega : 2169 = i) ▸ st_2169_ok
        · 
          by_cases h31 : i < 2171
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2171; omega)
          · 
            by_cases h32 : i < 2172
            · exact (by omega : 2171 = i) ▸ st_2171_ok
            · exact (by omega : 2172 = i) ▸ st_2172_ok
    · 
      by_cases h33 : i < 2180
      · 
        by_cases h34 : i < 2176
        · 
          by_cases h35 : i < 2174
          · exact (by omega : 2173 = i) ▸ st_2173_ok
          · 
            by_cases h36 : i < 2175
            · exact (by omega : 2174 = i) ▸ st_2174_ok
            · exact (by omega : 2175 = i) ▸ st_2175_ok
        · 
          by_cases h37 : i < 2178
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2178; omega)
          · 
            by_cases h38 : i < 2179
            · exact (by omega : 2178 = i) ▸ st_2178_ok
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2180; omega)
      · 
        by_cases h39 : i < 2183
        · 
          by_cases h40 : i < 2181
          · exact (by omega : 2180 = i) ▸ st_2180_ok
          · 
            by_cases h41 : i < 2182
            · exact (by omega : 2181 = i) ▸ st_2181_ok
            · exact (by omega : 2182 = i) ▸ st_2182_ok
        · 
          by_cases h42 : i < 2184
          · exact (by omega : 2183 = i) ▸ st_2183_ok
          · 
            by_cases h43 : i < 2185
            · exact (by omega : 2184 = i) ▸ st_2184_ok
            · exact (by omega : 2185 = i) ▸ st_2185_ok

end SigmaS1P31

end XYXAvoid
