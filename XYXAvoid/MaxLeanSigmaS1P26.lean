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
# Pure-Kernel `W_sigma` Verification Part 26 for `S1` (states 2038..2066)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P26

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

private def st_2038 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 3)
private def h2 : HereWit := (DF 3)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2038 2 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 3 2)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [F,F] t3 = true := rfl
private def h5 : HereWit := (DF 8)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_2038 2 [T,F] h5 = true := rfl
private def t6 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2424 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [F,T,F] t6 = true := rfl
private def t7 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2425 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2426 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SL (DF 8)) PF)) PF))) PF) PF)) PF)
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [T,T,F] t7 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def t8 : ShortTree := (PR 8 0)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [T] t8 = true := rfl
private def t0 : ShortTree := SN none t1 t8
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2038 2 F [] t0 = true := checkShortTree_node_of rfl t1_ok t8_ok
private theorem st_2038_ok : ∃ st mv, certSigmaS1Tbl.get 2038 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2038) (mv := MF 2 F (LS (SW 2423 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2039 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 1)
private def h11 : HereWit := (DF 4)
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_2039 1 [F] h11 = true := rfl
private def t12 : ShortTree := (PR 4 2)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [F,F] t12 = true := rfl
private def h14 : HereWit := (DF 5)
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_2039 1 [T,F] h14 = true := rfl
private def t15 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2428 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [F,T,F] t15 = true := rfl
private def t16 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [T,T,F] t16 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [T,F] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t17 : ShortTree := (PR 5 0)
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [T] t17 = true := rfl
private def t9 : ShortTree := SN none t10 t17
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2039 1 F [] t9 = true := checkShortTree_node_of rfl t10_ok t17_ok
private theorem st_2039_ok : ∃ st mv, certSigmaS1Tbl.get 2039 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2039) (mv := MF 1 F (LS (SW 2427 0 1 0 0 [0,1,2,3,4,5,6])) t9) rfl (checkSigmaMove_freeze_of rfl rfl t9_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 2429 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2040 sl0 = true := rfl

private def st_2041 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 3)
private def h20 : HereWit := (DF 3)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_2041 2 [F] h20 = true := rfl
private def t21 : ShortTree := (PR 3 2)
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [F,F] t21 = true := rfl
private def h23 : HereWit := (DF 8)
private theorem h23_ok : checkHereWit certSigmaS1Tbl st_2041 2 [T,F] h23 = true := rfl
private def t24 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF))) (PR 3 2)) PF))) PF)
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [F,T,F] t24 = true := rfl
private def t25 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2431 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2432 0 1 0 0 [0,1,3,2,4,5,6,7]))))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [T,T,F] t25 = true := rfl
private def t22 : ShortTree := SN (some h23) t24 t25
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [T,F] t22 = true := checkShortTree_node_of h23_ok t24_ok t25_ok
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [F] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t26 : ShortTree := (PR 8 0)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [T] t26 = true := rfl
private def t18 : ShortTree := SN none t19 t26
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_2041 2 F [] t18 = true := checkShortTree_node_of rfl t19_ok t26_ok
private theorem st_2041_ok : ∃ st mv, certSigmaS1Tbl.get 2041 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2041) (mv := MF 2 F (LS (SW 2430 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t18) rfl (checkSigmaMove_freeze_of rfl rfl t18_ok)

private def st_2042 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h29 : HereWit := (DF 4)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_2042 1 [F] h29 = true := rfl
private def t30 : ShortTree := (PR 4 2)
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [F,F] t30 = true := rfl
private def h32 : HereWit := (DF 5)
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_2042 1 [T,F] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF))) (PR 4 2)) PF))) PF)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [F,T,F] t33 = true := rfl
private def t34 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2434 0 0 0 0 [0,1,2,3,4]))))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [T,T,F] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [T,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [F] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t35 : ShortTree := (PR 5 0)
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [T] t35 = true := rfl
private def t27 : ShortTree := SN none t28 t35
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_2042 1 F [] t27 = true := checkShortTree_node_of rfl t28_ok t35_ok
private theorem st_2042_ok : ∃ st mv, certSigmaS1Tbl.get 2042 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2042) (mv := MF 1 F (LS (SW 2433 0 1 0 0 [0,1,2,3,4,5,6])) t27) rfl (checkSigmaMove_freeze_of rfl rfl t27_ok)

private def st_2043 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h38 : HereWit := (DF 0)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_2043 0 [F] h38 = true := rfl
private def t39 : ShortTree := (PR 0 0)
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [F,F] t39 = true := rfl
private def h41 : HereWit := (DF 0)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_2043 0 [T,F] h41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [F,T,F] t42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [T,T,F] t43 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [F] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t44 : ShortTree := (PR 0 0)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [T] t44 = true := rfl
private def t36 : ShortTree := SN none t37 t44
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2043 0 F [] t36 = true := checkShortTree_node_of rfl t37_ok t44_ok
private theorem st_2043_ok : ∃ st mv, certSigmaS1Tbl.get 2043 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2043) (mv := MF 0 F (LS (SW 2435 0 0 0 0 [0,1,2])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def st_2044 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h47 : HereWit := (DF 4)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_2044 1 [F] h47 = true := rfl
private def t48 : ShortTree := (PR 4 2)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [F,F] t48 = true := rfl
private def h50 : HereWit := (DF 5)
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_2044 1 [T,F] h50 = true := rfl
private def t51 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 5))) PF))) (PR 4 2)) PF))) PF)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [F,T,F] t51 = true := rfl
private def t52 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (HS (SW 2437 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [T,T,F] t52 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t53 : ShortTree := (PR 5 0)
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [T] t53 = true := rfl
private def t45 : ShortTree := SN none t46 t53
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2044 1 F [] t45 = true := checkShortTree_node_of rfl t46_ok t53_ok
private theorem st_2044_ok : ∃ st mv, certSigmaS1Tbl.get 2044 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2044) (mv := MF 1 F (LS (SW 2436 0 1 0 0 [0,1,2,3,4,5,6])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def st_2045 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 3)
private def t54 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2439 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0))
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2045 2 F [] t54 = true := rfl
private theorem st_2045_ok : ∃ st mv, certSigmaS1Tbl.get 2045 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2045) (mv := MF 2 F (LS (SW 2438 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def sl1 : List SigmaMove := [
  (MF 2 F (LS (SW 2440 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2046 sl1 = true := rfl

private def st_2047 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F])] 3)
private def h57 : HereWit := (DF 3)
private theorem h57_ok : checkHereWit certSigmaS1Tbl st_2047 2 [F] h57 = true := rfl
private def t58 : ShortTree := (PR 3 2)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [F,F] t58 = true := rfl
private def h60 : HereWit := (DF 8)
private theorem h60_ok : checkHereWit certSigmaS1Tbl st_2047 2 [T,F] h60 = true := rfl
private def t61 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2442 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2443 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF))) (PR 3 2)) PF))) PF)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [F,T,F] t61 = true := rfl
private def t62 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2444 0 1 0 0 [0,1,3,2,4,5,6,7]))))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [T,T,F] t62 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t62
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [T,F] t59 = true := checkShortTree_node_of h60_ok t61_ok t62_ok
private def t56 : ShortTree := SN (some h57) t58 t59
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [F] t56 = true := checkShortTree_node_of h57_ok t58_ok t59_ok
private def t63 : ShortTree := (PR 8 0)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [T] t63 = true := rfl
private def t55 : ShortTree := SN none t56 t63
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_2047 2 F [] t55 = true := checkShortTree_node_of rfl t56_ok t63_ok
private theorem st_2047_ok : ∃ st mv, certSigmaS1Tbl.get 2047 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2047) (mv := MF 2 F (LS (SW 2441 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t55) rfl (checkSigmaMove_freeze_of rfl rfl t55_ok)

private def st_2048 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h66 : HereWit := (DF 4)
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_2048 1 [F] h66 = true := rfl
private def t67 : ShortTree := (PR 4 2)
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [F,F] t67 = true := rfl
private def h69 : HereWit := (DF 5)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_2048 1 [T,F] h69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (HS (SW 2446 0 0 0 0 [0,1,2,4,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2447 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [F,T,F] t70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [T,T,F] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [T,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t72 : ShortTree := (PR 5 0)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [T] t72 = true := rfl
private def t64 : ShortTree := SN none t65 t72
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_2048 1 F [] t64 = true := checkShortTree_node_of rfl t65_ok t72_ok
private theorem st_2048_ok : ∃ st mv, certSigmaS1Tbl.get 2048 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2048) (mv := MF 1 F (LS (SW 2445 0 1 0 0 [0,1,2,3,4,5,6])) t64) rfl (checkSigmaMove_freeze_of rfl rfl t64_ok)

private def st_2049 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def h75 : HereWit := (DF 3)
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_2049 2 [F] h75 = true := rfl
private def t76 : ShortTree := (PR 3 2)
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [F,F] t76 = true := rfl
private def h78 : HereWit := (DF 8)
private theorem h78_ok : checkHereWit certSigmaS1Tbl st_2049 2 [T,F] h78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2449 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2450 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [F,T,F] t79 = true := rfl
private def t80 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2451 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF))) PF) PF)) PF)
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [T,T,F] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t81 : ShortTree := (PR 8 0)
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [T] t81 = true := rfl
private def t73 : ShortTree := SN none t74 t81
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_2049 2 F [] t73 = true := checkShortTree_node_of rfl t74_ok t81_ok
private theorem st_2049_ok : ∃ st mv, certSigmaS1Tbl.get 2049 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2049) (mv := MF 2 F (LS (SW 2448 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t73) rfl (checkSigmaMove_freeze_of rfl rfl t73_ok)

private def st_2050 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F])] 3)
private def t83 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2453 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF))) (PR 3 2)) PF))) PF) (PR 8 0)))
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_2050 2 F [F] t83 = true := rfl
private def t84 : ShortTree := (PR 8 0)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_2050 2 F [T] t84 = true := rfl
private def t82 : ShortTree := SN none t83 t84
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_2050 2 F [] t82 = true := checkShortTree_node_of rfl t83_ok t84_ok
private theorem st_2050_ok : ∃ st mv, certSigmaS1Tbl.get 2050 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2050) (mv := MF 2 F (LS (SW 2452 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t82) rfl (checkSigmaMove_freeze_of rfl rfl t82_ok)

private def st_2051 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F])] 3)
private def t85 : ShortTree := (SN none (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2455 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 8 0)))
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_2051 2 F [] t85 = true := rfl
private theorem st_2051_ok : ∃ st mv, certSigmaS1Tbl.get 2051 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2051) (mv := MF 2 F (LS (SW 2454 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t85) rfl (checkSigmaMove_freeze_of rfl rfl t85_ok)

private def sl2 : List SigmaMove := [
  (MF 1 F (LS (SW 2456 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) (PR 4 2)) (PR 5 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2052 sl2 = true := rfl

private def st_2053 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F])] 3)
private def h88 : HereWit := (DF 3)
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F] h88 = true := rfl
private def t89 : ShortTree := (PL 3 1)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,F] t89 = true := rfl
private def h91 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h91_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T] h91 = true := rfl
private def h93 : HereWit := (DF 8)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F] h93 = true := rfl
private def t94 : ShortTree := (PL 8 0)
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,F] t94 = true := rfl
private def h96 : HereWit := (DF 3)
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F,T] h96 = true := rfl
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,F] t97 = true := rfl
private def h99 : HereWit := (DF 8)
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F,T,T] h99 = true := rfl
private def h101 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h101_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F,T,T,F] h101 = true := rfl
private def h103 : HereWit := (DF 3)
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F,T,T,F,F] h103 = true := rfl
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,F,F] t104 = true := rfl
private def h106 : HereWit := (DF 8)
private theorem h106_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,F,T,T,F,F,T] h106 = true := rfl
private def t107 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF)))
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,F,T,F] t107 = true := rfl
private def t108 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,F,T,T] t108 = true := rfl
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,F,T] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F,T] t109 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t109
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t109_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T,T] t110 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t110
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t110_ok
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def h112 : HereWit := (DF 8)
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T] h112 = true := rfl
private def h114 : HereWit := (DF 8)
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T,F] h114 = true := rfl
private def h116 : HereWit := (DF 3)
private theorem h116_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T,F,F] h116 = true := rfl
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,F] t117 = true := rfl
private def h119 : HereWit := (DF 8)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T,F,F,T] h119 = true := rfl
private def h121 : HereWit := (DF 8)
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T,F,F,T,F] h121 = true := rfl
private def h123 : HereWit := (DF 3)
private theorem h123_ok : checkHereWit certSigmaS1Tbl st_2053 2 [F,T,T,F,F,T,F,F] h123 = true := rfl
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,F,F,F] t124 = true := rfl
private def t125 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) (PL 8 0))
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,F,F,T] t125 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,F,F] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def t126 : ShortTree := (PL 3 1)
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,F,T] t126 = true := rfl
private def t120 : ShortTree := SN (some h121) t122 t126
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t126_ok
private def t127 : ShortTree := (PL 3 1)
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T,T] t127 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t127
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F,T] t118 = true := checkShortTree_node_of h119_ok t120_ok t127_ok
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F,T] t128 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t128
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t128_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T,T] t129 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t129
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t129_ok
private def t90 : ShortTree := SN (some h91) t92 t111
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F,T] t90 = true := checkShortTree_node_of h91_ok t92_ok t111_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def h131 : HereWit := (DF 8)
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T] h131 = true := rfl
private def t132 : ShortTree := (PL 8 0)
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,F] t132 = true := rfl
private def h134 : HereWit := (DF 8)
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T] h134 = true := rfl
private def h136 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F] h136 = true := rfl
private def h138 : HereWit := (DF 3)
private theorem h138_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F] h138 = true := rfl
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,F] t139 = true := rfl
private def h141 : HereWit := (DF 8)
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F,T] h141 = true := rfl
private def t142 : ShortTree := (PL 8 0)
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,F] t142 = true := rfl
private def h144 : HereWit := (DF 8)
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F,T,T] h144 = true := rfl
private def h146 : HereWit := (DF 8)
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F,T,T,F] h146 = true := rfl
private def h148 : HereWit := (DF 3)
private theorem h148_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F,T,T,F,F] h148 = true := rfl
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,F,F] t149 = true := rfl
private def h151 : HereWit := (DF 8)
private theorem h151_ok : checkHereWit certSigmaS1Tbl st_2053 2 [T,T,F,F,T,T,F,F,T] h151 = true := rfl
private def t152 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2458 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF)
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,F,T,F] t152 = true := rfl
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,F,T,T] t153 = true := rfl
private def t150 : ShortTree := SN (some h151) t152 t153
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,F,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t153_ok
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F,T] t154 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t154
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,F] t145 = true := checkShortTree_node_of h146_ok t147_ok t154_ok
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T,T] t155 = true := rfl
private def t143 : ShortTree := SN (some h144) t145 t155
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T,T] t143 = true := checkShortTree_node_of h144_ok t145_ok t155_ok
private def t140 : ShortTree := SN (some h141) t142 t143
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t143_ok
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,F] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def t156 : ShortTree := PF
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F,T] t156 = true := rfl
private def t135 : ShortTree := SN (some h136) t137 t156
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t156_ok
private def t157 : ShortTree := PF
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T,T] t157 = true := rfl
private def t133 : ShortTree := SN (some h134) t135 t157
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T,T] t133 = true := checkShortTree_node_of h134_ok t135_ok t157_ok
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [T] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t86 : ShortTree := SN none t87 t130
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_2053 2 T [] t86 = true := checkShortTree_node_of rfl t87_ok t130_ok
private theorem st_2053_ok : ∃ st mv, certSigmaS1Tbl.get 2053 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2053) (mv := MF 2 T (LS (SW 2457 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t86) rfl (checkSigmaMove_freeze_of rfl rfl t86_ok)

private def st_2054 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 3)
private def t159 : ShortTree := (PR 8 0)
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F] t159 = true := rfl
private def h161 : HereWit := (DF 8)
private theorem h161_ok : checkHereWit certSigmaS1Tbl st_2054 2 [T] h161 = true := rfl
private def h163 : HereWit := (DF 8)
private theorem h163_ok : checkHereWit certSigmaS1Tbl st_2054 2 [F,T] h163 = true := rfl
private def h165 : HereWit := (DF 3)
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_2054 2 [F,F,T] h165 = true := rfl
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,F,F,T] t166 = true := rfl
private def h168 : HereWit := (DF 8)
private theorem h168_ok : checkHereWit certSigmaS1Tbl st_2054 2 [T,F,F,T] h168 = true := rfl
private def t169 : ShortTree := (PR 8 0)
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,T,F,F,T] t169 = true := rfl
private def h171 : HereWit := (DF 8)
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_2054 2 [T,T,F,F,T] h171 = true := rfl
private def h173 : HereWit := (DF 8)
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_2054 2 [F,T,T,F,F,T] h173 = true := rfl
private def t174 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HS (SW 2460 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF)) PF)))
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,F,T,T,F,F,T] t174 = true := rfl
private def t175 : ShortTree := (PR 8 0)
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,F,T,T,F,F,T] t175 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,T,T,F,F,T] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,T,T,F,F,T] t176 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t176
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,T,F,F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t176_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,F,F,T] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,F,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t177 : ShortTree := (PR 3 2)
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,F,T] t177 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t177
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t177_ok
private def h179 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h179_ok : checkHereWit certSigmaS1Tbl st_2054 2 [T,T] h179 = true := rfl
private def h181 : HereWit := (DF 8)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_2054 2 [F,T,T] h181 = true := rfl
private def t182 : ShortTree := (PR 8 0)
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,F,T,T] t182 = true := rfl
private def t183 : ShortTree := (SN (some (DF 8)) (SN (some (HS (SW 2461 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (HS (SW 2462 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SL (DF 3)) PF) PF)) PF))) PF) PF)
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,F,T,T] t183 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [F,T,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,T,T] t184 = true := rfl
private def t178 : ShortTree := SN (some h179) t180 t184
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T,T] t178 = true := checkShortTree_node_of h179_ok t180_ok t184_ok
private def t160 : ShortTree := SN (some h161) t162 t178
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [T] t160 = true := checkShortTree_node_of h161_ok t162_ok t178_ok
private def t158 : ShortTree := SN none t159 t160
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_2054 2 F [] t158 = true := checkShortTree_node_of rfl t159_ok t160_ok
private theorem st_2054_ok : ∃ st mv, certSigmaS1Tbl.get 2054 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2054) (mv := MF 2 F (LS (SW 2459 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t158) rfl (checkSigmaMove_freeze_of rfl rfl t158_ok)

private def st_2055 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 1)
private def h187 : HereWit := (DF 4)
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_2055 1 [F] h187 = true := rfl
private def t188 : ShortTree := (PL 4 1)
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [F,F] t188 = true := rfl
private def h190 : HereWit := (DF 5)
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_2055 1 [F,T] h190 = true := rfl
private def t191 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2464 0 0 0 0 [0,1,2,4,3])))) PF) PF))) PF) PF)))
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [F,T,F] t191 = true := rfl
private def t192 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [F,T,T] t192 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t193 : ShortTree := (PL 5 0)
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [T] t193 = true := rfl
private def t185 : ShortTree := SN none t186 t193
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_2055 1 T [] t185 = true := checkShortTree_node_of rfl t186_ok t193_ok
private theorem st_2055_ok : ∃ st mv, certSigmaS1Tbl.get 2055 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2055) (mv := MF 1 T (LS (SW 2463 0 1 0 0 [0,1,2,3,4,5,6])) t185) rfl (checkSigmaMove_freeze_of rfl rfl t185_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 2465 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 4)) (PL 4 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 5 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2056 sl3 = true := rfl

private def st_2057 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 3)
private def t195 : ShortTree := (PR 8 0)
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_2057 2 F [F] t195 = true := rfl
private def h197 : HereWit := (DF 8)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_2057 2 [T] h197 = true := rfl
private def t198 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF))) (PR 8 0)) PF))) (PR 3 2))
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_2057 2 F [F,T] t198 = true := rfl
private def t199 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (HS (SW 2467 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HS (SW 2468 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_2057 2 F [T,T] t199 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_2057 2 F [T] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t194 : ShortTree := SN none t195 t196
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_2057 2 F [] t194 = true := checkShortTree_node_of rfl t195_ok t196_ok
private theorem st_2057_ok : ∃ st mv, certSigmaS1Tbl.get 2057 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2057) (mv := MF 2 F (LS (SW 2466 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t194) rfl (checkSigmaMove_freeze_of rfl rfl t194_ok)

private def st_2058 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def h202 : HereWit := (DF 4)
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_2058 1 [F] h202 = true := rfl
private def t203 : ShortTree := (PL 4 1)
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [F,F] t203 = true := rfl
private def h205 : HereWit := (DF 5)
private theorem h205_ok : checkHereWit certSigmaS1Tbl st_2058 1 [F,T] h205 = true := rfl
private def t206 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [F,T,F] t206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2470 0 0 0 0 [0,1,2,3,4]))))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [F,T,T] t207 = true := rfl
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [F] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t208 : ShortTree := (PL 5 0)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [T] t208 = true := rfl
private def t200 : ShortTree := SN none t201 t208
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_2058 1 T [] t200 = true := checkShortTree_node_of rfl t201_ok t208_ok
private theorem st_2058_ok : ∃ st mv, certSigmaS1Tbl.get 2058 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2058) (mv := MF 1 T (LS (SW 2469 0 1 0 0 [0,1,2,3,4,5,6])) t200) rfl (checkSigmaMove_freeze_of rfl rfl t200_ok)

private def st_2059 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def t210 : ShortTree := (PR 0 0)
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_2059 0 F [F] t210 = true := rfl
private def h212 : HereWit := (DF 0)
private theorem h212_ok : checkHereWit certSigmaS1Tbl st_2059 0 [T] h212 = true := rfl
private def t213 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_2059 0 F [F,T] t213 = true := rfl
private def t214 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2059 0 F [T,T] t214 = true := rfl
private def t211 : ShortTree := SN (some h212) t213 t214
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_2059 0 F [T] t211 = true := checkShortTree_node_of h212_ok t213_ok t214_ok
private def t209 : ShortTree := SN none t210 t211
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_2059 0 F [] t209 = true := checkShortTree_node_of rfl t210_ok t211_ok
private theorem st_2059_ok : ∃ st mv, certSigmaS1Tbl.get 2059 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2059) (mv := MF 0 F (LS (SW 2471 0 0 0 0 [0,1,2])) t209) rfl (checkSigmaMove_freeze_of rfl rfl t209_ok)

private def st_2060 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def t216 : ShortTree := (PR 5 0)
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_2060 1 F [F] t216 = true := rfl
private def h218 : HereWit := (DF 5)
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_2060 1 [T] h218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_2060 1 F [F,T] t219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 2473 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_2060 1 F [T,T] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_2060 1 F [T] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t215 : ShortTree := SN none t216 t217
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_2060 1 F [] t215 = true := checkShortTree_node_of rfl t216_ok t217_ok
private theorem st_2060_ok : ∃ st mv, certSigmaS1Tbl.get 2060 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2060) (mv := MF 1 F (LS (SW 2472 0 1 0 0 [0,1,2,3,4,5,6])) t215) rfl (checkSigmaMove_freeze_of rfl rfl t215_ok)

private def sl4 : List SigmaMove := [
  (MF 2 T (LS (SW 2474 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 3)) (PL 8 0))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2061 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 2 T (LS (SW 2475 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2062 sl5 = true := rfl

private def st_2063 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F])] 3)
private def h223 : HereWit := (DF 3)
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_2063 2 [F] h223 = true := rfl
private def t224 : ShortTree := (PL 3 1)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [F,F] t224 = true := rfl
private def h226 : HereWit := (DF 8)
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_2063 2 [F,T] h226 = true := rfl
private def t227 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2477 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) PF)))
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [F,T,F] t227 = true := rfl
private def t228 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2478 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2479 0 1 0 0 [0,1,3,2,4,5,6,7]))))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [F,T,T] t228 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t228
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [F,T] t225 = true := checkShortTree_node_of h226_ok t227_ok t228_ok
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [F] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def t229 : ShortTree := (PL 8 0)
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [T] t229 = true := rfl
private def t221 : ShortTree := SN none t222 t229
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2063 2 T [] t221 = true := checkShortTree_node_of rfl t222_ok t229_ok
private theorem st_2063_ok : ∃ st mv, certSigmaS1Tbl.get 2063 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2063) (mv := MF 2 T (LS (SW 2476 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t221) rfl (checkSigmaMove_freeze_of rfl rfl t221_ok)

private def st_2064 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def t231 : ShortTree := (PR 5 0)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_2064 1 F [F] t231 = true := rfl
private def h233 : HereWit := (DF 5)
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_2064 1 [T] h233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 2481 0 0 0 0 [0,1,2,4,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (HS (SW 2482 0 0 0 0 [0,1,2,4,3]))) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_2064 1 F [F,T] t234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_2064 1 F [T,T] t235 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_2064 1 F [T] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t230 : ShortTree := SN none t231 t232
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_2064 1 F [] t230 = true := checkShortTree_node_of rfl t231_ok t232_ok
private theorem st_2064_ok : ∃ st mv, certSigmaS1Tbl.get 2064 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2064) (mv := MF 1 F (LS (SW 2480 0 1 0 0 [0,1,2,3,4,5,6])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def st_2065 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def h238 : HereWit := (DF 3)
private theorem h238_ok : checkHereWit certSigmaS1Tbl st_2065 2 [F] h238 = true := rfl
private def t239 : ShortTree := (PL 3 1)
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [F,F] t239 = true := rfl
private def h241 : HereWit := (DF 8)
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_2065 2 [F,T] h241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2484 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2485 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF))) PF) PF)))
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [F,T,F] t242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2486 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [F,T,T] t243 = true := rfl
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [F,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [F] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t244 : ShortTree := (PL 8 0)
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [T] t244 = true := rfl
private def t236 : ShortTree := SN none t237 t244
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_2065 2 T [] t236 = true := checkShortTree_node_of rfl t237_ok t244_ok
private theorem st_2065_ok : ∃ st mv, certSigmaS1Tbl.get 2065 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2065) (mv := MF 2 T (LS (SW 2483 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def st_2066 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 3)
private def t246 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2488 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_2066 2 T [F] t246 = true := rfl
private def t247 : ShortTree := (PL 8 0)
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_2066 2 T [T] t247 = true := rfl
private def t245 : ShortTree := SN none t246 t247
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_2066 2 T [] t245 = true := checkShortTree_node_of rfl t246_ok t247_ok
private theorem st_2066_ok : ∃ st mv, certSigmaS1Tbl.get 2066 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2066) (mv := MF 2 T (LS (SW 2487 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

theorem sigmaS1P26_ok :
    ∀ i, 2038 ≤ i → i < 2067 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2052
  · 
    by_cases h1 : i < 2045
    · 
      by_cases h2 : i < 2041
      · 
        by_cases h3 : i < 2039
        · exact (by omega : 2038 = i) ▸ st_2038_ok
        · 
          by_cases h4 : i < 2040
          · exact (by omega : 2039 = i) ▸ st_2039_ok
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2041; omega)
      · 
        by_cases h5 : i < 2043
        · 
          by_cases h6 : i < 2042
          · exact (by omega : 2041 = i) ▸ st_2041_ok
          · exact (by omega : 2042 = i) ▸ st_2042_ok
        · 
          by_cases h7 : i < 2044
          · exact (by omega : 2043 = i) ▸ st_2043_ok
          · exact (by omega : 2044 = i) ▸ st_2044_ok
    · 
      by_cases h8 : i < 2048
      · 
        by_cases h9 : i < 2046
        · exact (by omega : 2045 = i) ▸ st_2045_ok
        · 
          by_cases h10 : i < 2047
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2047; omega)
          · exact (by omega : 2047 = i) ▸ st_2047_ok
      · 
        by_cases h11 : i < 2050
        · 
          by_cases h12 : i < 2049
          · exact (by omega : 2048 = i) ▸ st_2048_ok
          · exact (by omega : 2049 = i) ▸ st_2049_ok
        · 
          by_cases h13 : i < 2051
          · exact (by omega : 2050 = i) ▸ st_2050_ok
          · exact (by omega : 2051 = i) ▸ st_2051_ok
  · 
    by_cases h14 : i < 2059
    · 
      by_cases h15 : i < 2055
      · 
        by_cases h16 : i < 2053
        · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2053; omega)
        · 
          by_cases h17 : i < 2054
          · exact (by omega : 2053 = i) ▸ st_2053_ok
          · exact (by omega : 2054 = i) ▸ st_2054_ok
      · 
        by_cases h18 : i < 2057
        · 
          by_cases h19 : i < 2056
          · exact (by omega : 2055 = i) ▸ st_2055_ok
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2057; omega)
        · 
          by_cases h20 : i < 2058
          · exact (by omega : 2057 = i) ▸ st_2057_ok
          · exact (by omega : 2058 = i) ▸ st_2058_ok
    · 
      by_cases h21 : i < 2063
      · 
        by_cases h22 : i < 2061
        · 
          by_cases h23 : i < 2060
          · exact (by omega : 2059 = i) ▸ st_2059_ok
          · exact (by omega : 2060 = i) ▸ st_2060_ok
        · 
          by_cases h24 : i < 2062
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2062; omega)
          · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2063; omega)
      · 
        by_cases h25 : i < 2065
        · 
          by_cases h26 : i < 2064
          · exact (by omega : 2063 = i) ▸ st_2063_ok
          · exact (by omega : 2064 = i) ▸ st_2064_ok
        · 
          by_cases h27 : i < 2066
          · exact (by omega : 2065 = i) ▸ st_2065_ok
          · exact (by omega : 2066 = i) ▸ st_2066_ok

end SigmaS1P26

end XYXAvoid
