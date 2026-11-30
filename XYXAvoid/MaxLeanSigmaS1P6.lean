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
# Pure-Kernel `W_sigma` Verification Part 6 for `S1` (states 504..543)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P6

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
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 0) (PL 1 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 504 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 552 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 505 sl1 = true := rfl

private def st_506 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T])] 3)
private def h2 : HereWit := (DF 8)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_506 2 [F] h2 = true := rfl
private def h4 : HereWit := (DF 8)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_506 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 8)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_506 2 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,F,T,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 554 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF)) PF) PF)
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,F,T,T] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PL 8 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F,T] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_506 2 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PL 8 0)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_506 2 T [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_506 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_506_ok : ∃ st mv, certSigmaS1Tbl.get 506 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_506) (mv := MF 2 T (LS (SW 553 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_507 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 1)
private def h14 : HereWit := (DF 5)
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_507 1 [F] h14 = true := rfl
private def h16 : HereWit := (DF 5)
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_507 1 [F,F] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,F,F] t17 = true := rfl
private def h19 : HereWit := (DF 5)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_507 1 [F,F,T] h19 = true := rfl
private def t20 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) PF))) PF) PF)))
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,F,T,F] t20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,F,T,T] t21 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,F,T] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,F] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t22 : ShortTree := (PL 5 0)
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F,T] t22 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t22
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_507 1 T [F] t13 = true := checkShortTree_node_of h14_ok t15_ok t22_ok
private def t23 : ShortTree := (PL 5 0)
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_507 1 T [T] t23 = true := rfl
private def t12 : ShortTree := SN none t13 t23
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_507 1 T [] t12 = true := checkShortTree_node_of rfl t13_ok t23_ok
private theorem st_507_ok : ∃ st mv, certSigmaS1Tbl.get 507 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_507) (mv := MF 1 T (LS (SW 555 0 1 0 0 [0,1,2,3,4,5,6])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_508 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T])] 3)
private def t24 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 557 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_508 2 T [] t24 = true := rfl
private theorem st_508_ok : ∃ st mv, certSigmaS1Tbl.get 508 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_508) (mv := MF 2 T (LS (SW 556 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 558 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 509 sl2 = true := rfl

private def st_510 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 3)
private def h27 : HereWit := (DF 8)
private theorem h27_ok : checkHereWit certSigmaS1Tbl st_510 2 [F] h27 = true := rfl
private def h29 : HereWit := (DF 8)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_510 2 [F,F] h29 = true := rfl
private def t30 : ShortTree := PF
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,F,F] t30 = true := rfl
private def h32 : HereWit := (DF 8)
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_510 2 [F,F,T] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (HS (SW 560 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (HS (SW 561 0 1 0 0 [0,3,1,2,4,5,7,6]))))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,F,T,F] t33 = true := rfl
private def t34 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (PL 8 0))) PF) PF)) PF) PF)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,F,T,T] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,F,T] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t35 : ShortTree := (PL 8 0)
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F,T] t35 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t35
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_510 2 T [F] t26 = true := checkShortTree_node_of h27_ok t28_ok t35_ok
private def t36 : ShortTree := (PL 8 0)
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_510 2 T [T] t36 = true := rfl
private def t25 : ShortTree := SN none t26 t36
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_510 2 T [] t25 = true := checkShortTree_node_of rfl t26_ok t36_ok
private theorem st_510_ok : ∃ st mv, certSigmaS1Tbl.get 510 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_510) (mv := MF 2 T (LS (SW 559 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t25) rfl (checkSigmaMove_freeze_of rfl rfl t25_ok)

private def sl3 : List SigmaMove := [
  (MF 2 T (LS (SW 562 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) (PL 8 0))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 511 sl3 = true := rfl

private def st_512 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F])] 3)
private def h39 : HereWit := (DF 8)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_512 2 [F] h39 = true := rfl
private def t40 : ShortTree := (PL 8 0)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_512 2 T [F,F] t40 = true := rfl
private def h42 : HereWit := (DF 8)
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_512 2 [F,T] h42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF))) PF) PF)))
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_512 2 T [F,T,F] t43 = true := rfl
private def t44 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (HS (SW 564 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 8)))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) PF))) (PL 8 0)) (PL 8 0))) PF) PF)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_512 2 T [F,T,T] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_512 2 T [F,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_512 2 T [F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t45 : ShortTree := (PL 8 0)
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_512 2 T [T] t45 = true := rfl
private def t37 : ShortTree := SN none t38 t45
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_512 2 T [] t37 = true := checkShortTree_node_of rfl t38_ok t45_ok
private theorem st_512_ok : ∃ st mv, certSigmaS1Tbl.get 512 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_512) (mv := MF 2 T (LS (SW 563 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def st_513 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 1)
private def h48 : HereWit := (DF 5)
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_513 1 [F] h48 = true := rfl
private def t49 : ShortTree := (PL 5 0)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_513 1 T [F,F] t49 = true := rfl
private def h51 : HereWit := (DF 5)
private theorem h51_ok : checkHereWit certSigmaS1Tbl st_513 1 [F,T] h51 = true := rfl
private def t52 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF))) PF) PF)))
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_513 1 T [F,T,F] t52 = true := rfl
private def t53 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 5)))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF)
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_513 1 T [F,T,T] t53 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t53
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_513 1 T [F,T] t50 = true := checkShortTree_node_of h51_ok t52_ok t53_ok
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_513 1 T [F] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t54 : ShortTree := (PL 5 0)
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_513 1 T [T] t54 = true := rfl
private def t46 : ShortTree := SN none t47 t54
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_513 1 T [] t46 = true := checkShortTree_node_of rfl t47_ok t54_ok
private theorem st_513_ok : ∃ st mv, certSigmaS1Tbl.get 513 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_513) (mv := MF 1 T (LS (SW 565 0 1 0 0 [0,1,2,3,4,5,6])) t46) rfl (checkSigmaMove_freeze_of rfl rfl t46_ok)

private def st_514 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 3)
private def t56 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (HS (SW 567 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 8)))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) PF))) (PL 8 0)) (PL 8 0))) PF) PF)))
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_514 2 T [F] t56 = true := rfl
private def t57 : ShortTree := (PL 8 0)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_514 2 T [T] t57 = true := rfl
private def t55 : ShortTree := SN none t56 t57
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_514 2 T [] t55 = true := checkShortTree_node_of rfl t56_ok t57_ok
private theorem st_514_ok : ∃ st mv, certSigmaS1Tbl.get 514 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_514) (mv := MF 2 T (LS (SW 566 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t55) rfl (checkSigmaMove_freeze_of rfl rfl t55_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 568 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SL (DF 5)))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))) (PL 5 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 515 sl4 = true := rfl

private def st_516 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 3)
private def h60 : HereWit := (HS (SW 1114 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h60_ok : checkHereWit certSigmaS1Tbl st_516 2 [F] h60 = true := rfl
private def t61 : ShortTree := (PR 8 0)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F] t61 = true := rfl
private def h63 : HereWit := (DF 8)
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F] h63 = true := rfl
private def h65 : HereWit := (DF 8)
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,F] h65 = true := rfl
private def h67 : HereWit := (DF 8)
private theorem h67_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,F,T,F] h67 = true := rfl
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,F,T,F] t68 = true := rfl
private def h70 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h70_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,F,T,F] h70 = true := rfl
private def t71 : ShortTree := (PR 8 0)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,F,T,F] t71 = true := rfl
private def h73 : HereWit := (DF 8)
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,T,F,F,T,F] h73 = true := rfl
private def h75 : HereWit := (DF 8)
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,T,F,F,T,F] h75 = true := rfl
private def h77 : HereWit := (DF 8)
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,F,T,T,F,F,T,F] h77 = true := rfl
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,F,T,T,F,F,T,F] t78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 8))) PF))
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,F,T,T,F,F,T,F] t79 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,T,F,F,T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t80 : ShortTree := (PR 8 0)
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,T,F,F,T,F] t80 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t80
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,T,F,F,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t80_ok
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,T,F,F,T,F] t81 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t81
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,F,T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t81_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,F,T,F] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,F] t82 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t82
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t82_ok
private def h84 : HereWit := (DF 8)
private theorem h84_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,T,F] h84 = true := rfl
private def h86 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,T,F] h86 = true := rfl
private def t87 : ShortTree := (PR 8 0)
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,T,F] t87 = true := rfl
private def h89 : HereWit := (DF 8)
private theorem h89_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,T,T,F] h89 = true := rfl
private def h91 : HereWit := (DF 8)
private theorem h91_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,F,T,T,F] h91 = true := rfl
private def h93 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,F,T,F,T,T,F] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,F,T,F,T,T,F] t94 = true := rfl
private def h96 : HereWit := (DF 8)
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,F,T,F,T,T,F] h96 = true := rfl
private def t97 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SL (DF 8)))) PF)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,F,T,F,T,T,F] t97 = true := rfl
private def t98 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF)
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,F,T,F,T,T,F] t98 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,F,T,F,T,T,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,F,T,T,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t99 : ShortTree := PF
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,F,T,T,F] t99 = true := rfl
private def t90 : ShortTree := SN (some h91) t92 t99
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,T,T,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t99_ok
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,T,T,F] t100 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t100
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,T,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t100_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,T,F] t101 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t101
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t101_ok
private def t62 : ShortTree := SN (some h63) t64 t83
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t83_ok
private def t59 : ShortTree := SN (some h60) t61 t62
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F] t59 = true := checkShortTree_node_of h60_ok t61_ok t62_ok
private def h103 : HereWit := (DF 8)
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_516 2 [T] h103 = true := rfl
private def h105 : HereWit := (DF 8)
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T] h105 = true := rfl
private def h107 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,F,T] h107 = true := rfl
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,F,T] t108 = true := rfl
private def h110 : HereWit := (DF 8)
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,F,T] h110 = true := rfl
private def h112 : HereWit := (DF 8)
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,F,F,T] h112 = true := rfl
private def h114 : HereWit := (DF 8)
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,F,T,F,F,T] h114 = true := rfl
private def t115 : ShortTree := PF
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,F,T,F,F,T] t115 = true := rfl
private def h117 : HereWit := (HS (SW 570 0 1 0 0 [0,1,3,2,4,5,6,7]))
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,F,T,F,F,T] h117 = true := rfl
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,F,T,F,F,T] t118 = true := rfl
private def h120 : HereWit := (DF 8)
private theorem h120_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,T,F,F,T,F,F,T] h120 = true := rfl
private def h122 : HereWit := (DF 8)
private theorem h122_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,T,F,F,T,F,F,T] h122 = true := rfl
private def t123 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 8)) (SL (DF 8)) (SL (DF 8))))
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,T,F,F,T,F,F,T] t123 = true := rfl
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,T,F,F,T,F,F,T] t124 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t124
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,T,F,F,T,F,F,T] t121 = true := checkShortTree_node_of h122_ok t123_ok t124_ok
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,T,F,F,T,F,F,T] t125 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t125
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,F,T,F,F,T] t119 = true := checkShortTree_node_of h120_ok t121_ok t125_ok
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,F,T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,F,F,T] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,F,F,T] t126 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t126
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,F,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t126_ok
private def h128 : HereWit := (DF 8)
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,T,F,F,T] h128 = true := rfl
private def h130 : HereWit := (DF 8)
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,T,F,F,T] h130 = true := rfl
private def t131 : ShortTree := (PR 8 0)
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,T,F,F,T] t131 = true := rfl
private def h133 : HereWit := (DF 8)
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_516 2 [T,F,T,T,F,F,T] h133 = true := rfl
private def h135 : HereWit := (DF 8)
private theorem h135_ok : checkHereWit certSigmaS1Tbl st_516 2 [F,T,F,T,T,F,F,T] h135 = true := rfl
private def t136 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) (PR 8 0)))
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T,F,T,T,F,F,T] t136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,F,T,T,F,F,T] t137 = true := rfl
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,F,T,T,F,F,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t138 : ShortTree := PF
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,T,T,F,F,T] t138 = true := rfl
private def t132 : ShortTree := SN (some h133) t134 t138
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T,T,F,F,T] t132 = true := checkShortTree_node_of h133_ok t134_ok t138_ok
private def t129 : ShortTree := SN (some h130) t131 t132
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T,T,F,F,T] t129 = true := checkShortTree_node_of h130_ok t131_ok t132_ok
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,T,F,F,T] t139 = true := rfl
private def t127 : ShortTree := SN (some h128) t129 t139
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T,F,F,T] t127 = true := checkShortTree_node_of h128_ok t129_ok t139_ok
private def t109 : ShortTree := SN (some h110) t111 t127
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,F,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t127_ok
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,F,T] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t140 : ShortTree := (PR 8 0)
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,F,T] t140 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t140
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_516 2 F [F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t140_ok
private def t141 : ShortTree := (PR 8 0)
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T,T] t141 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t141
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_516 2 F [T] t102 = true := checkShortTree_node_of h103_ok t104_ok t141_ok
private def t58 : ShortTree := SN none t59 t102
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_516 2 F [] t58 = true := checkShortTree_node_of rfl t59_ok t102_ok
private theorem st_516_ok : ∃ st mv, certSigmaS1Tbl.get 516 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_516) (mv := MF 2 F (LS (SW 569 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t58) rfl (checkSigmaMove_freeze_of rfl rfl t58_ok)

private def st_517 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 1)
private def t143 : ShortTree := (PR 6 0)
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_517 1 F [F] t143 = true := rfl
private def h145 : HereWit := (DF 5)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_517 1 [T] h145 = true := rfl
private def h147 : HereWit := (DF 5)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_517 1 [F,T] h147 = true := rfl
private def h149 : HereWit := (DF 6)
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_517 1 [F,F,T] h149 = true := rfl
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_517 1 F [F,F,F,T] t150 = true := rfl
private def h152 : HereWit := (DF 5)
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_517 1 [T,F,F,T] h152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SL (DF 5)))) PF) PF))) PF)
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_517 1 F [F,T,F,F,T] t153 = true := rfl
private def t154 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) (PR 5 0))) PF) PF)) PF)
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_517 1 F [T,T,F,F,T] t154 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_517 1 F [T,F,F,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_517 1 F [F,F,T] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t155 : ShortTree := (PR 5 0)
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_517 1 F [T,F,T] t155 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t155
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_517 1 F [F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t155_ok
private def t156 : ShortTree := (PR 5 0)
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_517 1 F [T,T] t156 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t156
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_517 1 F [T] t144 = true := checkShortTree_node_of h145_ok t146_ok t156_ok
private def t142 : ShortTree := SN none t143 t144
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_517 1 F [] t142 = true := checkShortTree_node_of rfl t143_ok t144_ok
private theorem st_517_ok : ∃ st mv, certSigmaS1Tbl.get 517 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_517) (mv := MF 1 F (LS (SW 571 0 1 0 0 [0,1,2,3,4,5,6])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def st_518 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 3)
private def h159 : HereWit := (DF 8)
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_518 2 [F] h159 = true := rfl
private def t160 : ShortTree := (PL 8 0)
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,F] t160 = true := rfl
private def h162 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T] h162 = true := rfl
private def t163 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (HS (SW 573 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (HS (SW 574 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF))) PF) PF)))
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,F] t163 = true := rfl
private def h165 : HereWit := (DF 8)
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T] h165 = true := rfl
private def h167 : HereWit := (DF 8)
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T,F] h167 = true := rfl
private def h169 : HereWit := (DF 8)
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T,F,F] h169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,F] t170 = true := rfl
private def h172 : HereWit := (DF 8)
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T,F,F,T] h172 = true := rfl
private def h174 : HereWit := (DF 8)
private theorem h174_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T,F,F,T,F] h174 = true := rfl
private def h176 : HereWit := (DF 8)
private theorem h176_ok : checkHereWit certSigmaS1Tbl st_518 2 [F,T,T,F,F,T,F,F] h176 = true := rfl
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,F,F,F] t177 = true := rfl
private def t178 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 8)))) (PL 8 0))
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,F,F,T] t178 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t178
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,F,F] t175 = true := checkShortTree_node_of h176_ok t177_ok t178_ok
private def t179 : ShortTree := (PL 8 0)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,F,T] t179 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t179
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t179_ok
private def t180 : ShortTree := (PL 8 0)
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F,T] t181 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t181
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t181_ok
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T,T] t182 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t182
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t182_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F,T] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t158 : ShortTree := SN (some h159) t160 t161
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_518 2 T [F] t158 = true := checkShortTree_node_of h159_ok t160_ok t161_ok
private def h184 : HereWit := (DF 8)
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_518 2 [T] h184 = true := rfl
private def t185 : ShortTree := (PL 8 0)
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,F] t185 = true := rfl
private def h187 : HereWit := (DF 8)
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T] h187 = true := rfl
private def h189 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h189_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F] h189 = true := rfl
private def h191 : HereWit := (DF 8)
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F] h191 = true := rfl
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,F] t192 = true := rfl
private def h194 : HereWit := (DF 8)
private theorem h194_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T] h194 = true := rfl
private def t195 : ShortTree := (PL 8 0)
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,F] t195 = true := rfl
private def h197 : HereWit := (DF 8)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T,T] h197 = true := rfl
private def h199 : HereWit := (DF 8)
private theorem h199_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T,T,F] h199 = true := rfl
private def h201 : HereWit := (DF 8)
private theorem h201_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T,T,F,F] h201 = true := rfl
private def t202 : ShortTree := PF
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,F] t202 = true := rfl
private def h204 : HereWit := (DF 8)
private theorem h204_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T,T,F,F,T] h204 = true := rfl
private def h206 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_518 2 [T,T,F,F,T,T,F,F,T,F] h206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 8)) PF (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))))
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,T,F,F] t207 = true := rfl
private def t208 : ShortTree := PF
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,T,F,T] t208 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,T,F] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,T,T] t209 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t209
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t209_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,F] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F,T] t210 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t210
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t210_ok
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T,T] t211 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t211
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t211_ok
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,F] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F,T] t212 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t212
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,F] t188 = true := checkShortTree_node_of h189_ok t190_ok t212_ok
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T,T] t213 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t213
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T,T] t186 = true := checkShortTree_node_of h187_ok t188_ok t213_ok
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_518 2 T [T] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t157 : ShortTree := SN none t158 t183
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_518 2 T [] t157 = true := checkShortTree_node_of rfl t158_ok t183_ok
private theorem st_518_ok : ∃ st mv, certSigmaS1Tbl.get 518 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_518) (mv := MF 2 T (LS (SW 572 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t157) rfl (checkSigmaMove_freeze_of rfl rfl t157_ok)

private def st_519 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T])] 3)
private def t214 : ShortTree := (SN none (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 576 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) (SL (DF 8)))) PF) PF))) PF) (PR 8 0))) (PR 8 0)) (PR 8 0)))
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_519 2 F [] t214 = true := rfl
private theorem st_519_ok : ∃ st mv, certSigmaS1Tbl.get 519 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_519) (mv := MF 2 F (LS (SW 575 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t214) rfl (checkSigmaMove_freeze_of rfl rfl t214_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 577 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 520 sl5 = true := rfl

private def st_521 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 3)
private def t216 : ShortTree := (PR 8 0)
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_521 2 F [F] t216 = true := rfl
private def h218 : HereWit := (DF 8)
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_521 2 [T] h218 = true := rfl
private def h220 : HereWit := (DF 8)
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_521 2 [F,T] h220 = true := rfl
private def h222 : HereWit := (DF 8)
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_521 2 [F,F,T] h222 = true := rfl
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_521 2 F [F,F,F,T] t223 = true := rfl
private def h225 : HereWit := (DF 8)
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_521 2 [T,F,F,T] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SL (DF 8)))) PF) PF))) PF)
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_521 2 F [F,T,F,F,T] t226 = true := rfl
private def t227 : ShortTree := (SN (some (DF 8)) (SN (some (HS (SW 579 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) (SN (some (DF 8)) (SL (HS (SW 580 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) PF) PF)) PF)
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_521 2 F [T,T,F,F,T] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_521 2 F [T,F,F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_521 2 F [F,F,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t228 : ShortTree := (PR 8 0)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_521 2 F [T,F,T] t228 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t228
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_521 2 F [F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t228_ok
private def t229 : ShortTree := (PR 8 0)
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_521 2 F [T,T] t229 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t229
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_521 2 F [T] t217 = true := checkShortTree_node_of h218_ok t219_ok t229_ok
private def t215 : ShortTree := SN none t216 t217
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_521 2 F [] t215 = true := checkShortTree_node_of rfl t216_ok t217_ok
private theorem st_521_ok : ∃ st mv, certSigmaS1Tbl.get 521 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_521) (mv := MF 2 F (LS (SW 578 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t215) rfl (checkSigmaMove_freeze_of rfl rfl t215_ok)

private def st_522 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T])] 3)
private def t231 : ShortTree := (PL 8 0)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_522 2 T [F] t231 = true := rfl
private def h233 : HereWit := (DF 8)
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_522 2 [T] h233 = true := rfl
private def h235 : HereWit := (DF 8)
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_522 2 [T,F] h235 = true := rfl
private def h237 : HereWit := (DF 8)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_522 2 [T,F,F] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,F,F] t238 = true := rfl
private def h240 : HereWit := (DF 8)
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_522 2 [T,F,F,T] h240 = true := rfl
private def t241 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF)))
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,F,T,F] t241 = true := rfl
private def t242 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (HS (SW 582 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) (SL (DF 8)))) PF) PF)) PF) PF)
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,F,T,T] t242 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,F] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t243 : ShortTree := (PL 8 0)
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F,T] t243 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t243
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,F] t234 = true := checkShortTree_node_of h235_ok t236_ok t243_ok
private def t244 : ShortTree := (PL 8 0)
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T,T] t244 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t244
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_522 2 T [T] t232 = true := checkShortTree_node_of h233_ok t234_ok t244_ok
private def t230 : ShortTree := SN none t231 t232
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_522 2 T [] t230 = true := checkShortTree_node_of rfl t231_ok t232_ok
private theorem st_522_ok : ∃ st mv, certSigmaS1Tbl.get 522 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_522) (mv := MF 2 T (LS (SW 581 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def st_523 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 1)
private def t246 : ShortTree := (PL 5 0)
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_523 1 T [F] t246 = true := rfl
private def h248 : HereWit := (DF 5)
private theorem h248_ok : checkHereWit certSigmaS1Tbl st_523 1 [T] h248 = true := rfl
private def h250 : HereWit := (DF 5)
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_523 1 [T,F] h250 = true := rfl
private def h252 : HereWit := (DF 5)
private theorem h252_ok : checkHereWit certSigmaS1Tbl st_523 1 [T,F,F] h252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,F,F] t253 = true := rfl
private def h255 : HereWit := (DF 5)
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_523 1 [T,F,F,T] h255 = true := rfl
private def t256 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,F,T,F] t256 = true := rfl
private def t257 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF)
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,F,T,T] t257 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,F] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t258 : ShortTree := (PL 5 0)
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F,T] t258 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t258
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,F] t249 = true := checkShortTree_node_of h250_ok t251_ok t258_ok
private def t259 : ShortTree := (PL 5 0)
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T,T] t259 = true := rfl
private def t247 : ShortTree := SN (some h248) t249 t259
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_523 1 T [T] t247 = true := checkShortTree_node_of h248_ok t249_ok t259_ok
private def t245 : ShortTree := SN none t246 t247
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_523 1 T [] t245 = true := checkShortTree_node_of rfl t246_ok t247_ok
private theorem st_523_ok : ∃ st mv, certSigmaS1Tbl.get 523 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_523) (mv := MF 1 T (LS (SW 583 0 1 0 0 [0,1,2,3,4,5,6])) t245) rfl (checkSigmaMove_freeze_of rfl rfl t245_ok)

private def st_524 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 3)
private def t260 : ShortTree := (SN none (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (HS (SW 585 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) (SL (DF 8)))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0)))
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_524 2 T [] t260 = true := rfl
private theorem st_524_ok : ∃ st mv, certSigmaS1Tbl.get 524 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_524) (mv := MF 2 T (LS (SW 584 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t260) rfl (checkSigmaMove_freeze_of rfl rfl t260_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 586 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 525 sl6 = true := rfl

private def st_526 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 3)
private def t262 : ShortTree := (PL 8 0)
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_526 2 T [F] t262 = true := rfl
private def h264 : HereWit := (DF 8)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_526 2 [T] h264 = true := rfl
private def h266 : HereWit := (DF 8)
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_526 2 [T,F] h266 = true := rfl
private def h268 : HereWit := (DF 8)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_526 2 [T,F,F] h268 = true := rfl
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,F,F] t269 = true := rfl
private def h271 : HereWit := (DF 8)
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_526 2 [T,F,F,T] h271 = true := rfl
private def t272 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 588 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 589 0 1 0 0 [0,3,1,2,4,5,7,6])))) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF)))
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,F,T,F] t272 = true := rfl
private def t273 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SL (DF 8)) (PL 8 0))) PF) PF)) PF) PF)
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,F,T,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,F] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t274 : ShortTree := (PL 8 0)
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F,T] t274 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t274
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,F] t265 = true := checkShortTree_node_of h266_ok t267_ok t274_ok
private def t275 : ShortTree := (PL 8 0)
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_526 2 T [T] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t261 : ShortTree := SN none t262 t263
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_526 2 T [] t261 = true := checkShortTree_node_of rfl t262_ok t263_ok
private theorem st_526_ok : ∃ st mv, certSigmaS1Tbl.get 526 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_526) (mv := MF 2 T (LS (SW 587 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t261) rfl (checkSigmaMove_freeze_of rfl rfl t261_ok)

private def st_527 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F])] 3)
private def h278 : HereWit := (DF 8)
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_527 2 [F] h278 = true := rfl
private def h280 : HereWit := (DF 8)
private theorem h280_ok : checkHereWit certSigmaS1Tbl st_527 2 [F,F] h280 = true := rfl
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_527 2 F [F,F,F] t281 = true := rfl
private def h283 : HereWit := (DF 8)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_527 2 [T,F,F] h283 = true := rfl
private def t284 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (HS (SW 591 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF))) PF)
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_527 2 F [F,T,F,F] t284 = true := rfl
private def t285 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_527 2 F [T,T,F,F] t285 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_527 2 F [T,F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_527 2 F [F,F] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t286 : ShortTree := (PR 8 0)
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_527 2 F [T,F] t286 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t286
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_527 2 F [F] t277 = true := checkShortTree_node_of h278_ok t279_ok t286_ok
private def t287 : ShortTree := (PR 8 0)
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_527 2 F [T] t287 = true := rfl
private def t276 : ShortTree := SN none t277 t287
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_527 2 F [] t276 = true := checkShortTree_node_of rfl t277_ok t287_ok
private theorem st_527_ok : ∃ st mv, certSigmaS1Tbl.get 527 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_527) (mv := MF 2 F (LS (SW 590 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def st_528 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 1)
private def h290 : HereWit := (DF 5)
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_528 1 [F] h290 = true := rfl
private def h292 : HereWit := (DF 5)
private theorem h292_ok : checkHereWit certSigmaS1Tbl st_528 1 [F,F] h292 = true := rfl
private def t293 : ShortTree := PF
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_528 1 F [F,F,F] t293 = true := rfl
private def h295 : HereWit := (DF 5)
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_528 1 [T,F,F] h295 = true := rfl
private def t296 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_528 1 F [F,T,F,F] t296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_528 1 F [T,T,F,F] t297 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_528 1 F [T,F,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_528 1 F [F,F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t298 : ShortTree := (PR 5 0)
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_528 1 F [T,F] t298 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t298
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_528 1 F [F] t289 = true := checkShortTree_node_of h290_ok t291_ok t298_ok
private def t299 : ShortTree := (PR 5 0)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_528 1 F [T] t299 = true := rfl
private def t288 : ShortTree := SN none t289 t299
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_528 1 F [] t288 = true := checkShortTree_node_of rfl t289_ok t299_ok
private theorem st_528_ok : ∃ st mv, certSigmaS1Tbl.get 528 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_528) (mv := MF 1 F (LS (SW 592 0 1 0 0 [0,1,2,3,4,5,6])) t288) rfl (checkSigmaMove_freeze_of rfl rfl t288_ok)

private def st_529 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F])] 3)
private def t300 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (HS (SW 594 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 8)) PF) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF))) PF) (PR 8 0))) (PR 8 0)) (PR 8 0))
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_529 2 F [] t300 = true := rfl
private theorem st_529_ok : ∃ st mv, certSigmaS1Tbl.get 529 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_529) (mv := MF 2 F (LS (SW 593 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t300) rfl (checkSigmaMove_freeze_of rfl rfl t300_ok)

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 595 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 530 sl7 = true := rfl

private def st_531 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F])] 3)
private def h303 : HereWit := (HS (SW 1105 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_531 2 [F] h303 = true := rfl
private def h305 : HereWit := (DF 8)
private theorem h305_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,F] h305 = true := rfl
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,F] t306 = true := rfl
private def h308 : HereWit := (DF 8)
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F,F] h308 = true := rfl
private def h310 : HereWit := (DF 8)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,F,F] h310 = true := rfl
private def h312 : HereWit := (DF 8)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,F,T,F,F] h312 = true := rfl
private def t313 : ShortTree := PF
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,F,T,F,F] t313 = true := rfl
private def h315 : HereWit := (DF 8)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F,F,T,F,F] h315 = true := rfl
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F,F,T,F,F] t316 = true := rfl
private def h318 : HereWit := (DF 8)
private theorem h318_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,T,F,F,T,F,F] h318 = true := rfl
private def h320 : HereWit := (DF 8)
private theorem h320_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,T,F,F,T,F,F] h320 = true := rfl
private def t321 : ShortTree := (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 8)) PF)))
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,T,F,F,T,F,F] t321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,T,F,F,T,F,F] t322 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,T,F,F,T,F,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t323 : ShortTree := PF
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,T,F,F,T,F,F] t323 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t323
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F,F,T,F,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t323_ok
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,F,T,F,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,F,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,F,F] t324 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t324
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t324_ok
private def h326 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h326_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,T,F,F] h326 = true := rfl
private def h328 : HereWit := (DF 8)
private theorem h328_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,T,F,F] h328 = true := rfl
private def t329 : ShortTree := (PR 8 0)
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,T,F,F] t329 = true := rfl
private def h331 : HereWit := (DF 8)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F,T,T,F,F] h331 = true := rfl
private def h333 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,F,T,T,F,F] h333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF)))
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,F,T,T,F,F] t334 = true := rfl
private def t335 : ShortTree := PF
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,F,T,T,F,F] t335 = true := rfl
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F,T,T,F,F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t336 : ShortTree := PF
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F,T,T,F,F] t336 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t336
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,T,F,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t336_ok
private def t327 : ShortTree := SN (some h328) t329 t330
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,T,F,F] t327 = true := checkShortTree_node_of h328_ok t329_ok t330_ok
private def t337 : ShortTree := PF
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,T,F,F] t337 = true := rfl
private def t325 : ShortTree := SN (some h326) t327 t337
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F,F] t325 = true := checkShortTree_node_of h326_ok t327_ok t337_ok
private def t307 : ShortTree := SN (some h308) t309 t325
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,F] t307 = true := checkShortTree_node_of h308_ok t309_ok t325_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def h339 : HereWit := (DF 8)
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F] h339 = true := rfl
private def h341 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,F] h341 = true := rfl
private def h343 : HereWit := (DF 8)
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,F,T,F] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,F,T,F] t344 = true := rfl
private def h346 : HereWit := (DF 8)
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F,F,T,F] h346 = true := rfl
private def h348 : HereWit := (DF 8)
private theorem h348_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,T,F,F,T,F] h348 = true := rfl
private def h350 : HereWit := (DF 8)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_531 2 [F,F,T,F,F,T,F] h350 = true := rfl
private def t351 : ShortTree := PF
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,F,T,F,F,T,F] t351 = true := rfl
private def h353 : HereWit := (DF 8)
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_531 2 [T,F,F,T,F,F,T,F] h353 = true := rfl
private def t354 : ShortTree := PF
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F,F,T,F,F,T,F] t354 = true := rfl
private def t355 : ShortTree := (SN (some (DF 8)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F,F,T,F,F,T,F] t355 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,F,T,F,F,T,F] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,F,F,T,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,F,F,T,F] t356 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t356
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F,F,T,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t356_ok
private def t357 : ShortTree := (PR 8 0)
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F,F,T,F] t357 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t357
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,F,T,F] t345 = true := checkShortTree_node_of h346_ok t347_ok t357_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,F,T,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F,T,F] t358 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t358
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F,T,F] t340 = true := checkShortTree_node_of h341_ok t342_ok t358_ok
private def t359 : ShortTree := (PR 8 0)
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,T,F] t359 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t359
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T,F] t338 = true := checkShortTree_node_of h339_ok t340_ok t359_ok
private def t302 : ShortTree := SN (some h303) t304 t338
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_531 2 F [F] t302 = true := checkShortTree_node_of h303_ok t304_ok t338_ok
private def t360 : ShortTree := (PR 8 0)
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_531 2 F [T] t360 = true := rfl
private def t301 : ShortTree := SN none t302 t360
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_531 2 F [] t301 = true := checkShortTree_node_of rfl t302_ok t360_ok
private theorem st_531_ok : ∃ st mv, certSigmaS1Tbl.get 531 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_531) (mv := MF 2 F (LS (SW 596 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def st_532 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 3)
private def h363 : HereWit := (DF 8)
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_532 2 [F] h363 = true := rfl
private def h365 : HereWit := (DF 8)
private theorem h365_ok : checkHereWit certSigmaS1Tbl st_532 2 [F,F] h365 = true := rfl
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_532 2 F [F,F,F] t366 = true := rfl
private def h368 : HereWit := (DF 8)
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_532 2 [T,F,F] h368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SL (DF 8)) PF))) PF) PF))) PF)
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_532 2 F [F,T,F,F] t369 = true := rfl
private def t370 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 598 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) PF) (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 599 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF))) PF) PF)) PF)
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_532 2 F [T,T,F,F] t370 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_532 2 F [T,F,F] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_532 2 F [F,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t371 : ShortTree := (PR 8 0)
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_532 2 F [T,F] t371 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t371
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_532 2 F [F] t362 = true := checkShortTree_node_of h363_ok t364_ok t371_ok
private def t372 : ShortTree := (PR 8 0)
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_532 2 F [T] t372 = true := rfl
private def t361 : ShortTree := SN none t362 t372
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_532 2 F [] t361 = true := checkShortTree_node_of rfl t362_ok t372_ok
private theorem st_532_ok : ∃ st mv, certSigmaS1Tbl.get 532 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_532) (mv := MF 2 F (LS (SW 597 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t361) rfl (checkSigmaMove_freeze_of rfl rfl t361_ok)

private def st_533 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] [])] 15)
private def d373_tl : List DesubTree := []
private theorem d373_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 9 d373_tl = true := rfl
private def d374_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d374_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 7 d374_tl = true := rfl
private def d375_tl : List DesubTree := []
private theorem d375_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 9 d375_tl = true := rfl
private def d376_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 7 d376_tl = true := rfl
private def d377_tl : List DesubTree := []
private theorem d377_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 9 d377_tl = true := rfl
private def d378_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 7 d378_tl = true := rfl
private def d379 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 614 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 615 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 6) d379 = true := rfl
private def d378_l6 : List DesubTree := d379 :: d378_tl
private theorem d378_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 6 d378_l6 = true := checkDesubChildren_cons_of d379_ok d378_tl_ok
private def d380 : DesubTree := (DG 1 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 5) d380 = true := rfl
private def d378_l5 : List DesubTree := d380 :: d378_l6
private theorem d378_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 5 d378_l5 = true := checkDesubChildren_cons_of d380_ok d378_l6_ok
private def d381 : DesubTree := (DG 1 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 4) d381 = true := rfl
private def d378_l4 : List DesubTree := d381 :: d378_l5
private theorem d378_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 4 d378_l4 = true := checkDesubChildren_cons_of d381_ok d378_l5_ok
private def d382 : DesubTree := (DG 1 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 3) d382 = true := rfl
private def d378_l3 : List DesubTree := d382 :: d378_l4
private theorem d378_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 3 d378_l3 = true := checkDesubChildren_cons_of d382_ok d378_l4_ok
private def d383 : DesubTree := (DG 1 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 2) d383 = true := rfl
private def d378_l2 : List DesubTree := d383 :: d378_l3
private theorem d378_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 2 d378_l2 = true := checkDesubChildren_cons_of d383_ok d378_l3_ok
private def d384 : DesubTree := (DG 1 0)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 1) d384 = true := rfl
private def d378_l1 : List DesubTree := d384 :: d378_l2
private theorem d378_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 1 d378_l1 = true := checkDesubChildren_cons_of d384_ok d378_l2_ok
private def d385 : DesubTree := (DG 1 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 0) d385 = true := rfl
private def d378_l0 : List DesubTree := d385 :: d378_l1
private theorem d378_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 0 d378_l0 = true := checkDesubChildren_cons_of d385_ok d378_l1_ok
private def d378 : DesubTree := BS 2 d378_l0
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 8) d378 = true := checkDesubTree_branchS_of rfl d378_l0_ok
private def d377_l8 : List DesubTree := d378 :: d377_tl
private theorem d377_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 8 d377_l8 = true := checkDesubChildren_cons_of d378_ok d377_tl_ok
private def d386 : DesubTree := (DG 0 1)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 7) d386 = true := rfl
private def d377_l7 : List DesubTree := d386 :: d377_l8
private theorem d377_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 7 d377_l7 = true := checkDesubChildren_cons_of d386_ok d377_l8_ok
private def d387 : DesubTree := (DG 0 1)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 6) d387 = true := rfl
private def d377_l6 : List DesubTree := d387 :: d377_l7
private theorem d377_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 6 d377_l6 = true := checkDesubChildren_cons_of d387_ok d377_l7_ok
private def d388_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d388_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 7 d388_tl = true := rfl
private def d389 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 612 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 613 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 6) d389 = true := rfl
private def d388_l6 : List DesubTree := d389 :: d388_tl
private theorem d388_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 6 d388_l6 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DG 1 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 5) d390 = true := rfl
private def d388_l5 : List DesubTree := d390 :: d388_l6
private theorem d388_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 5 d388_l5 = true := checkDesubChildren_cons_of d390_ok d388_l6_ok
private def d391 : DesubTree := (DG 1 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 4) d391 = true := rfl
private def d388_l4 : List DesubTree := d391 :: d388_l5
private theorem d388_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 4 d388_l4 = true := checkDesubChildren_cons_of d391_ok d388_l5_ok
private def d392 : DesubTree := (DG 1 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 3) d392 = true := rfl
private def d388_l3 : List DesubTree := d392 :: d388_l4
private theorem d388_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 3 d388_l3 = true := checkDesubChildren_cons_of d392_ok d388_l4_ok
private def d393 : DesubTree := (DG 1 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 2) d393 = true := rfl
private def d388_l2 : List DesubTree := d393 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 2 d388_l2 = true := checkDesubChildren_cons_of d393_ok d388_l3_ok
private def d394 : DesubTree := (DG 1 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 1) d394 = true := rfl
private def d388_l1 : List DesubTree := d394 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 1 d388_l1 = true := checkDesubChildren_cons_of d394_ok d388_l2_ok
private def d395 : DesubTree := (DG 1 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 0) d395 = true := rfl
private def d388_l0 : List DesubTree := d395 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 0 d388_l0 = true := checkDesubChildren_cons_of d395_ok d388_l1_ok
private def d388 : DesubTree := BS 2 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 5) d388 = true := checkDesubTree_branchS_of rfl d388_l0_ok
private def d377_l5 : List DesubTree := d388 :: d377_l6
private theorem d377_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 5 d377_l5 = true := checkDesubChildren_cons_of d388_ok d377_l6_ok
private def d396 : DesubTree := (DG 0 1)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 4) d396 = true := rfl
private def d377_l4 : List DesubTree := d396 :: d377_l5
private theorem d377_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 4 d377_l4 = true := checkDesubChildren_cons_of d396_ok d377_l5_ok
private def d397 : DesubTree := (DG 0 1)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 3) d397 = true := rfl
private def d377_l3 : List DesubTree := d397 :: d377_l4
private theorem d377_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 3 d377_l3 = true := checkDesubChildren_cons_of d397_ok d377_l4_ok
private def d398 : DesubTree := (DG 0 1)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 2) d398 = true := rfl
private def d377_l2 : List DesubTree := d398 :: d377_l3
private theorem d377_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 2 d377_l2 = true := checkDesubChildren_cons_of d398_ok d377_l3_ok
private def d399 : DesubTree := (DG 0 1)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 1) d399 = true := rfl
private def d377_l1 : List DesubTree := d399 :: d377_l2
private theorem d377_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 1 d377_l1 = true := checkDesubChildren_cons_of d399_ok d377_l2_ok
private def d400 : DesubTree := (DG 0 1)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6).setP 1 0) d400 = true := rfl
private def d377_l0 : List DesubTree := d400 :: d377_l1
private theorem d377_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) 1 F 0 d377_l0 = true := checkDesubChildren_cons_of d400_ok d377_l1_ok
private def d377 : DesubTree := BP 1 d377_l0
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) d377 = true := checkDesubTree_branchP_of rfl d377_l0_ok
private def d376_l6 : List DesubTree := d377 :: d376_tl
private theorem d376_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 6 d376_l6 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d401 : DesubTree := (DG 1 1)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 5) d401 = true := rfl
private def d376_l5 : List DesubTree := d401 :: d376_l6
private theorem d376_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 5 d376_l5 = true := checkDesubChildren_cons_of d401_ok d376_l6_ok
private def d402 : DesubTree := (DG 1 1)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 4) d402 = true := rfl
private def d376_l4 : List DesubTree := d402 :: d376_l5
private theorem d376_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 4 d376_l4 = true := checkDesubChildren_cons_of d402_ok d376_l5_ok
private def d403 : DesubTree := (DG 1 1)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 3) d403 = true := rfl
private def d376_l3 : List DesubTree := d403 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 3 d376_l3 = true := checkDesubChildren_cons_of d403_ok d376_l4_ok
private def d404 : DesubTree := (DG 1 1)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 2) d404 = true := rfl
private def d376_l2 : List DesubTree := d404 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 2 d376_l2 = true := checkDesubChildren_cons_of d404_ok d376_l3_ok
private def d405 : DesubTree := (DG 1 1)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 1) d405 = true := rfl
private def d376_l1 : List DesubTree := d405 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 1 d376_l1 = true := checkDesubChildren_cons_of d405_ok d376_l2_ok
private def d406 : DesubTree := (DG 1 1)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 0) d406 = true := rfl
private def d376_l0 : List DesubTree := d406 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 0 d376_l0 = true := checkDesubChildren_cons_of d406_ok d376_l1_ok
private def d376 : DesubTree := BS 0 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 8) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d375_l8 : List DesubTree := d376 :: d375_tl
private theorem d375_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 8 d375_l8 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d407 : DesubTree := (DG 4 1)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 7) d407 = true := rfl
private def d375_l7 : List DesubTree := d407 :: d375_l8
private theorem d375_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 7 d375_l7 = true := checkDesubChildren_cons_of d407_ok d375_l8_ok
private def d408 : DesubTree := (DG 4 1)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 6) d408 = true := rfl
private def d375_l6 : List DesubTree := d408 :: d375_l7
private theorem d375_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 6 d375_l6 = true := checkDesubChildren_cons_of d408_ok d375_l7_ok
private def d409_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d409_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 7 d409_tl = true := rfl
private def d410_tl : List DesubTree := []
private theorem d410_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 9 d410_tl = true := rfl
private def d411_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 7 d411_tl = true := rfl
private def d412 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 612 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 613 2 0 1 3 [6,7,8,1,0,2,4,3,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 6) d412 = true := rfl
private def d411_l6 : List DesubTree := d412 :: d411_tl
private theorem d411_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 6 d411_l6 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d413 : DesubTree := (DG 1 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 5) d413 = true := rfl
private def d411_l5 : List DesubTree := d413 :: d411_l6
private theorem d411_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 5 d411_l5 = true := checkDesubChildren_cons_of d413_ok d411_l6_ok
private def d414 : DesubTree := (DG 1 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 4) d414 = true := rfl
private def d411_l4 : List DesubTree := d414 :: d411_l5
private theorem d411_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 4 d411_l4 = true := checkDesubChildren_cons_of d414_ok d411_l5_ok
private def d415 : DesubTree := (DG 1 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 3) d415 = true := rfl
private def d411_l3 : List DesubTree := d415 :: d411_l4
private theorem d411_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 3 d411_l3 = true := checkDesubChildren_cons_of d415_ok d411_l4_ok
private def d416 : DesubTree := (DG 1 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 2) d416 = true := rfl
private def d411_l2 : List DesubTree := d416 :: d411_l3
private theorem d411_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 2 d411_l2 = true := checkDesubChildren_cons_of d416_ok d411_l3_ok
private def d417 : DesubTree := (DG 1 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 1) d417 = true := rfl
private def d411_l1 : List DesubTree := d417 :: d411_l2
private theorem d411_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 1 d411_l1 = true := checkDesubChildren_cons_of d417_ok d411_l2_ok
private def d418 : DesubTree := (DG 1 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 0) d418 = true := rfl
private def d411_l0 : List DesubTree := d418 :: d411_l1
private theorem d411_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 0 d411_l0 = true := checkDesubChildren_cons_of d418_ok d411_l1_ok
private def d411 : DesubTree := BS 2 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 8) d411 = true := checkDesubTree_branchS_of rfl d411_l0_ok
private def d410_l8 : List DesubTree := d411 :: d410_tl
private theorem d410_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 8 d410_l8 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d419 : DesubTree := (DG 0 1)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 7) d419 = true := rfl
private def d410_l7 : List DesubTree := d419 :: d410_l8
private theorem d410_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 7 d410_l7 = true := checkDesubChildren_cons_of d419_ok d410_l8_ok
private def d420 : DesubTree := (DG 0 1)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 6) d420 = true := rfl
private def d410_l6 : List DesubTree := d420 :: d410_l7
private theorem d410_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 6 d410_l6 = true := checkDesubChildren_cons_of d420_ok d410_l7_ok
private def d421_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d421_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 7 d421_tl = true := rfl
private def d422 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 610 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 611 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 6) d422 = true := rfl
private def d421_l6 : List DesubTree := d422 :: d421_tl
private theorem d421_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 6 d421_l6 = true := checkDesubChildren_cons_of d422_ok d421_tl_ok
private def d423 : DesubTree := (DG 1 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 5) d423 = true := rfl
private def d421_l5 : List DesubTree := d423 :: d421_l6
private theorem d421_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 5 d421_l5 = true := checkDesubChildren_cons_of d423_ok d421_l6_ok
private def d424 : DesubTree := (DG 1 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 4) d424 = true := rfl
private def d421_l4 : List DesubTree := d424 :: d421_l5
private theorem d421_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 4 d421_l4 = true := checkDesubChildren_cons_of d424_ok d421_l5_ok
private def d425 : DesubTree := (DG 1 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 3) d425 = true := rfl
private def d421_l3 : List DesubTree := d425 :: d421_l4
private theorem d421_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 3 d421_l3 = true := checkDesubChildren_cons_of d425_ok d421_l4_ok
private def d426 : DesubTree := (DG 1 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 2) d426 = true := rfl
private def d421_l2 : List DesubTree := d426 :: d421_l3
private theorem d421_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 2 d421_l2 = true := checkDesubChildren_cons_of d426_ok d421_l3_ok
private def d427 : DesubTree := (DG 1 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 1) d427 = true := rfl
private def d421_l1 : List DesubTree := d427 :: d421_l2
private theorem d421_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 1 d421_l1 = true := checkDesubChildren_cons_of d427_ok d421_l2_ok
private def d428 : DesubTree := (DG 1 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 0) d428 = true := rfl
private def d421_l0 : List DesubTree := d428 :: d421_l1
private theorem d421_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 0 d421_l0 = true := checkDesubChildren_cons_of d428_ok d421_l1_ok
private def d421 : DesubTree := BS 2 d421_l0
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 5) d421 = true := checkDesubTree_branchS_of rfl d421_l0_ok
private def d410_l5 : List DesubTree := d421 :: d410_l6
private theorem d410_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 5 d410_l5 = true := checkDesubChildren_cons_of d421_ok d410_l6_ok
private def d429 : DesubTree := (DG 0 1)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 4) d429 = true := rfl
private def d410_l4 : List DesubTree := d429 :: d410_l5
private theorem d410_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 4 d410_l4 = true := checkDesubChildren_cons_of d429_ok d410_l5_ok
private def d430 : DesubTree := (DG 0 1)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 3) d430 = true := rfl
private def d410_l3 : List DesubTree := d430 :: d410_l4
private theorem d410_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 3 d410_l3 = true := checkDesubChildren_cons_of d430_ok d410_l4_ok
private def d431 : DesubTree := (DG 0 1)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 2) d431 = true := rfl
private def d410_l2 : List DesubTree := d431 :: d410_l3
private theorem d410_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 2 d410_l2 = true := checkDesubChildren_cons_of d431_ok d410_l3_ok
private def d432 : DesubTree := (DG 0 1)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 1) d432 = true := rfl
private def d410_l1 : List DesubTree := d432 :: d410_l2
private theorem d410_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 1 d410_l1 = true := checkDesubChildren_cons_of d432_ok d410_l2_ok
private def d433 : DesubTree := (DG 0 1)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6).setP 1 0) d433 = true := rfl
private def d410_l0 : List DesubTree := d433 :: d410_l1
private theorem d410_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) 1 F 0 d410_l0 = true := checkDesubChildren_cons_of d433_ok d410_l1_ok
private def d410 : DesubTree := BP 1 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) d410 = true := checkDesubTree_branchP_of rfl d410_l0_ok
private def d409_l6 : List DesubTree := d410 :: d409_tl
private theorem d409_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 6 d409_l6 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d434 : DesubTree := (DG 1 1)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 5) d434 = true := rfl
private def d409_l5 : List DesubTree := d434 :: d409_l6
private theorem d409_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 5 d409_l5 = true := checkDesubChildren_cons_of d434_ok d409_l6_ok
private def d435 : DesubTree := (DG 1 1)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 4) d435 = true := rfl
private def d409_l4 : List DesubTree := d435 :: d409_l5
private theorem d409_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 4 d409_l4 = true := checkDesubChildren_cons_of d435_ok d409_l5_ok
private def d436 : DesubTree := (DG 1 1)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 3) d436 = true := rfl
private def d409_l3 : List DesubTree := d436 :: d409_l4
private theorem d409_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 3 d409_l3 = true := checkDesubChildren_cons_of d436_ok d409_l4_ok
private def d437 : DesubTree := (DG 1 1)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 2) d437 = true := rfl
private def d409_l2 : List DesubTree := d437 :: d409_l3
private theorem d409_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 2 d409_l2 = true := checkDesubChildren_cons_of d437_ok d409_l3_ok
private def d438 : DesubTree := (DG 1 1)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 1) d438 = true := rfl
private def d409_l1 : List DesubTree := d438 :: d409_l2
private theorem d409_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 1 d409_l1 = true := checkDesubChildren_cons_of d438_ok d409_l2_ok
private def d439 : DesubTree := (DG 1 1)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 0) d439 = true := rfl
private def d409_l0 : List DesubTree := d439 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 0 d409_l0 = true := checkDesubChildren_cons_of d439_ok d409_l1_ok
private def d409 : DesubTree := BS 0 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 5) d409 = true := checkDesubTree_branchS_of rfl d409_l0_ok
private def d375_l5 : List DesubTree := d409 :: d375_l6
private theorem d375_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 5 d375_l5 = true := checkDesubChildren_cons_of d409_ok d375_l6_ok
private def d440 : DesubTree := (DG 4 1)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 4) d440 = true := rfl
private def d375_l4 : List DesubTree := d440 :: d375_l5
private theorem d375_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 4 d375_l4 = true := checkDesubChildren_cons_of d440_ok d375_l5_ok
private def d441 : DesubTree := (DG 4 1)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 3) d441 = true := rfl
private def d375_l3 : List DesubTree := d441 :: d375_l4
private theorem d375_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 3 d375_l3 = true := checkDesubChildren_cons_of d441_ok d375_l4_ok
private def d442 : DesubTree := (DG 4 1)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 2) d442 = true := rfl
private def d375_l2 : List DesubTree := d442 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 2 d375_l2 = true := checkDesubChildren_cons_of d442_ok d375_l3_ok
private def d443 : DesubTree := (DG 4 1)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 1) d443 = true := rfl
private def d375_l1 : List DesubTree := d443 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 1 d375_l1 = true := checkDesubChildren_cons_of d443_ok d375_l2_ok
private def d444 : DesubTree := (DG 4 1)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 8).setS 1 6).setP 2 0) d444 = true := rfl
private def d375_l0 : List DesubTree := d444 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) 2 F 0 d375_l0 = true := checkDesubChildren_cons_of d444_ok d375_l1_ok
private def d375 : DesubTree := BP 2 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 6) d375 = true := checkDesubTree_branchP_of rfl d375_l0_ok
private def d374_l6 : List DesubTree := d375 :: d374_tl
private theorem d374_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 6 d374_l6 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d445 : DesubTree := (DG 0 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 5) d445 = true := rfl
private def d374_l5 : List DesubTree := d445 :: d374_l6
private theorem d374_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 5 d374_l5 = true := checkDesubChildren_cons_of d445_ok d374_l6_ok
private def d446 : DesubTree := (DG 0 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 4) d446 = true := rfl
private def d374_l4 : List DesubTree := d446 :: d374_l5
private theorem d374_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 4 d374_l4 = true := checkDesubChildren_cons_of d446_ok d374_l5_ok
private def d447 : DesubTree := (DG 0 0)
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 3) d447 = true := rfl
private def d374_l3 : List DesubTree := d447 :: d374_l4
private theorem d374_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 3 d374_l3 = true := checkDesubChildren_cons_of d447_ok d374_l4_ok
private def d448 : DesubTree := (DG 0 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 2) d448 = true := rfl
private def d374_l2 : List DesubTree := d448 :: d374_l3
private theorem d374_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 2 d374_l2 = true := checkDesubChildren_cons_of d448_ok d374_l3_ok
private def d449 : DesubTree := (DG 0 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 1) d449 = true := rfl
private def d374_l1 : List DesubTree := d449 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 1 d374_l1 = true := checkDesubChildren_cons_of d449_ok d374_l2_ok
private def d450 : DesubTree := (DG 0 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 8).setS 1 0) d450 = true := rfl
private def d374_l0 : List DesubTree := d450 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 8) 1 T 0 d374_l0 = true := checkDesubChildren_cons_of d450_ok d374_l1_ok
private def d374 : DesubTree := BS 1 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 8) d374 = true := checkDesubTree_branchS_of rfl d374_l0_ok
private def d373_l8 : List DesubTree := d374 :: d373_tl
private theorem d373_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 8 d373_l8 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d451_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d451_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 7) 1 T 3 d451_tl = true := rfl
private def d452_tl : List DesubTree := [(DG 4 1)]
private theorem d452_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 8 d452_tl = true := rfl
private def d453_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 7) 0 T 3 d453_tl = true := rfl
private def d454_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]
private theorem d454_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 7).setS 1 2).setP 2 7).setS 0 2) 1 F 0 d454_tl = true := rfl
private def d454 : DesubTree := BP 1 d454_tl
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 7).setS 1 2).setP 2 7).setS 0 2) d454 = true := checkDesubTree_branchP_of rfl d454_tl_ok
private def d453_l2 : List DesubTree := d454 :: d453_tl
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 7) 0 T 2 d453_l2 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DG 1 1)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 7).setS 1 2).setP 2 7).setS 0 1) d455 = true := rfl
private def d453_l1 : List DesubTree := d455 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 7) 0 T 1 d453_l1 = true := checkDesubChildren_cons_of d455_ok d453_l2_ok
private def d456 : DesubTree := (DG 1 1)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 7).setS 1 2).setP 2 7).setS 0 0) d456 = true := rfl
private def d453_l0 : List DesubTree := d456 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 7) 0 T 0 d453_l0 = true := checkDesubChildren_cons_of d456_ok d453_l1_ok
private def d453 : DesubTree := BS 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 7) d453 = true := checkDesubTree_branchS_of rfl d453_l0_ok
private def d452_l7 : List DesubTree := d453 :: d452_tl
private theorem d452_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 7 d452_l7 = true := checkDesubChildren_cons_of d453_ok d452_tl_ok
private def d457 : DesubTree := (DG 4 1)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 6) d457 = true := rfl
private def d452_l6 : List DesubTree := d457 :: d452_l7
private theorem d452_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 6 d452_l6 = true := checkDesubChildren_cons_of d457_ok d452_l7_ok
private def d458 : DesubTree := (DG 4 1)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 5) d458 = true := rfl
private def d452_l5 : List DesubTree := d458 :: d452_l6
private theorem d452_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 5 d452_l5 = true := checkDesubChildren_cons_of d458_ok d452_l6_ok
private def d459 : DesubTree := (DG 4 1)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 4) d459 = true := rfl
private def d452_l4 : List DesubTree := d459 :: d452_l5
private theorem d452_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 4 d452_l4 = true := checkDesubChildren_cons_of d459_ok d452_l5_ok
private def d460 : DesubTree := (DG 4 1)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 3) d460 = true := rfl
private def d452_l3 : List DesubTree := d460 :: d452_l4
private theorem d452_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 3 d452_l3 = true := checkDesubChildren_cons_of d460_ok d452_l4_ok
private def d461 : DesubTree := (DG 4 1)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 2) d461 = true := rfl
private def d452_l2 : List DesubTree := d461 :: d452_l3
private theorem d452_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 2 d452_l2 = true := checkDesubChildren_cons_of d461_ok d452_l3_ok
private def d462 : DesubTree := (DG 4 1)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 1) d462 = true := rfl
private def d452_l1 : List DesubTree := d462 :: d452_l2
private theorem d452_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 1 d452_l1 = true := checkDesubChildren_cons_of d462_ok d452_l2_ok
private def d463 : DesubTree := (DG 4 1)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 7).setS 1 2).setP 2 0) d463 = true := rfl
private def d452_l0 : List DesubTree := d463 :: d452_l1
private theorem d452_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) 2 F 0 d452_l0 = true := checkDesubChildren_cons_of d463_ok d452_l1_ok
private def d452 : DesubTree := BP 2 d452_l0
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 2) d452 = true := checkDesubTree_branchP_of rfl d452_l0_ok
private def d451_l2 : List DesubTree := d452 :: d451_tl
private theorem d451_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 7) 1 T 2 d451_l2 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d464 : DesubTree := (DG 0 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 1) d464 = true := rfl
private def d451_l1 : List DesubTree := d464 :: d451_l2
private theorem d451_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 7) 1 T 1 d451_l1 = true := checkDesubChildren_cons_of d464_ok d451_l2_ok
private def d465 : DesubTree := (DG 0 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 7).setS 1 0) d465 = true := rfl
private def d451_l0 : List DesubTree := d465 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 7) 1 T 0 d451_l0 = true := checkDesubChildren_cons_of d465_ok d451_l1_ok
private def d451 : DesubTree := BS 1 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 7) d451 = true := checkDesubTree_branchS_of rfl d451_l0_ok
private def d373_l7 : List DesubTree := d451 :: d373_l8
private theorem d373_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 7 d373_l7 = true := checkDesubChildren_cons_of d451_ok d373_l8_ok
private def d466_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 6) 1 T 2 d466_tl = true := rfl
private def d467_tl : List DesubTree := [(DG 4 1),(DG 4 1)]
private theorem d467_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 7 d467_tl = true := rfl
private def d468_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 6) 0 T 2 d468_tl = true := rfl
private def d469_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]
private theorem d469_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 6).setS 1 1).setP 2 6).setS 0 1) 1 F 0 d469_tl = true := rfl
private def d469 : DesubTree := BP 1 d469_tl
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 6).setS 1 1).setP 2 6).setS 0 1) d469 = true := checkDesubTree_branchP_of rfl d469_tl_ok
private def d468_l1 : List DesubTree := d469 :: d468_tl
private theorem d468_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 6) 0 T 1 d468_l1 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (DG 1 1)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 6).setS 1 1).setP 2 6).setS 0 0) d470 = true := rfl
private def d468_l0 : List DesubTree := d470 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 6) 0 T 0 d468_l0 = true := checkDesubChildren_cons_of d470_ok d468_l1_ok
private def d468 : DesubTree := BS 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 6) d468 = true := checkDesubTree_branchS_of rfl d468_l0_ok
private def d467_l6 : List DesubTree := d468 :: d467_tl
private theorem d467_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 6 d467_l6 = true := checkDesubChildren_cons_of d468_ok d467_tl_ok
private def d471 : DesubTree := (DG 4 1)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 5) d471 = true := rfl
private def d467_l5 : List DesubTree := d471 :: d467_l6
private theorem d467_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 5 d467_l5 = true := checkDesubChildren_cons_of d471_ok d467_l6_ok
private def d472 : DesubTree := (DG 4 1)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 4) d472 = true := rfl
private def d467_l4 : List DesubTree := d472 :: d467_l5
private theorem d467_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 4 d467_l4 = true := checkDesubChildren_cons_of d472_ok d467_l5_ok
private def d473 : DesubTree := (DG 4 1)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 3) d473 = true := rfl
private def d467_l3 : List DesubTree := d473 :: d467_l4
private theorem d467_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 3 d467_l3 = true := checkDesubChildren_cons_of d473_ok d467_l4_ok
private def d474 : DesubTree := (DG 4 1)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 2) d474 = true := rfl
private def d467_l2 : List DesubTree := d474 :: d467_l3
private theorem d467_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 2 d467_l2 = true := checkDesubChildren_cons_of d474_ok d467_l3_ok
private def d475 : DesubTree := (DG 4 1)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 1) d475 = true := rfl
private def d467_l1 : List DesubTree := d475 :: d467_l2
private theorem d467_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 1 d467_l1 = true := checkDesubChildren_cons_of d475_ok d467_l2_ok
private def d476 : DesubTree := (DG 4 1)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 6).setS 1 1).setP 2 0) d476 = true := rfl
private def d467_l0 : List DesubTree := d476 :: d467_l1
private theorem d467_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) 2 F 0 d467_l0 = true := checkDesubChildren_cons_of d476_ok d467_l1_ok
private def d467 : DesubTree := BP 2 d467_l0
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 1) d467 = true := checkDesubTree_branchP_of rfl d467_l0_ok
private def d466_l1 : List DesubTree := d467 :: d466_tl
private theorem d466_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 6) 1 T 1 d466_l1 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d477 : DesubTree := (DG 0 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 6).setS 1 0) d477 = true := rfl
private def d466_l0 : List DesubTree := d477 :: d466_l1
private theorem d466_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 6) 1 T 0 d466_l0 = true := checkDesubChildren_cons_of d477_ok d466_l1_ok
private def d466 : DesubTree := BS 1 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 6) d466 = true := checkDesubTree_branchS_of rfl d466_l0_ok
private def d373_l6 : List DesubTree := d466 :: d373_l7
private theorem d373_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 6 d373_l6 = true := checkDesubChildren_cons_of d466_ok d373_l7_ok
private def d478_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d478_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 7 d478_tl = true := rfl
private def d479_tl : List DesubTree := []
private theorem d479_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 9 d479_tl = true := rfl
private def d480_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 7 d480_tl = true := rfl
private def d481_tl : List DesubTree := []
private theorem d481_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 9 d481_tl = true := rfl
private def d482_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 7 d482_tl = true := rfl
private def d483 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 612 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 613 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 6) d483 = true := rfl
private def d482_l6 : List DesubTree := d483 :: d482_tl
private theorem d482_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 6 d482_l6 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d484 : DesubTree := (DG 1 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 5) d484 = true := rfl
private def d482_l5 : List DesubTree := d484 :: d482_l6
private theorem d482_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 5 d482_l5 = true := checkDesubChildren_cons_of d484_ok d482_l6_ok
private def d485 : DesubTree := (DG 1 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 4) d485 = true := rfl
private def d482_l4 : List DesubTree := d485 :: d482_l5
private theorem d482_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 4 d482_l4 = true := checkDesubChildren_cons_of d485_ok d482_l5_ok
private def d486 : DesubTree := (DG 1 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 3) d486 = true := rfl
private def d482_l3 : List DesubTree := d486 :: d482_l4
private theorem d482_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 3 d482_l3 = true := checkDesubChildren_cons_of d486_ok d482_l4_ok
private def d487 : DesubTree := (DG 1 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 2) d487 = true := rfl
private def d482_l2 : List DesubTree := d487 :: d482_l3
private theorem d482_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 2 d482_l2 = true := checkDesubChildren_cons_of d487_ok d482_l3_ok
private def d488 : DesubTree := (DG 1 0)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 1) d488 = true := rfl
private def d482_l1 : List DesubTree := d488 :: d482_l2
private theorem d482_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 1 d482_l1 = true := checkDesubChildren_cons_of d488_ok d482_l2_ok
private def d489 : DesubTree := (DG 1 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8).setS 2 0) d489 = true := rfl
private def d482_l0 : List DesubTree := d489 :: d482_l1
private theorem d482_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) 2 T 0 d482_l0 = true := checkDesubChildren_cons_of d489_ok d482_l1_ok
private def d482 : DesubTree := BS 2 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 8) d482 = true := checkDesubTree_branchS_of rfl d482_l0_ok
private def d481_l8 : List DesubTree := d482 :: d481_tl
private theorem d481_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 8 d481_l8 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d490 : DesubTree := (DG 0 1)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 7) d490 = true := rfl
private def d481_l7 : List DesubTree := d490 :: d481_l8
private theorem d481_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 7 d481_l7 = true := checkDesubChildren_cons_of d490_ok d481_l8_ok
private def d491 : DesubTree := (DG 0 1)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 6) d491 = true := rfl
private def d481_l6 : List DesubTree := d491 :: d481_l7
private theorem d481_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 6 d481_l6 = true := checkDesubChildren_cons_of d491_ok d481_l7_ok
private def d492_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d492_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 7 d492_tl = true := rfl
private def d493 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 610 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 611 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 6) d493 = true := rfl
private def d492_l6 : List DesubTree := d493 :: d492_tl
private theorem d492_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 6 d492_l6 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d494 : DesubTree := (DG 1 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 5) d494 = true := rfl
private def d492_l5 : List DesubTree := d494 :: d492_l6
private theorem d492_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 5 d492_l5 = true := checkDesubChildren_cons_of d494_ok d492_l6_ok
private def d495 : DesubTree := (DG 1 0)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 4) d495 = true := rfl
private def d492_l4 : List DesubTree := d495 :: d492_l5
private theorem d492_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 4 d492_l4 = true := checkDesubChildren_cons_of d495_ok d492_l5_ok
private def d496 : DesubTree := (DG 1 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 3) d496 = true := rfl
private def d492_l3 : List DesubTree := d496 :: d492_l4
private theorem d492_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 3 d492_l3 = true := checkDesubChildren_cons_of d496_ok d492_l4_ok
private def d497 : DesubTree := (DG 1 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 2) d497 = true := rfl
private def d492_l2 : List DesubTree := d497 :: d492_l3
private theorem d492_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 2 d492_l2 = true := checkDesubChildren_cons_of d497_ok d492_l3_ok
private def d498 : DesubTree := (DG 1 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 1) d498 = true := rfl
private def d492_l1 : List DesubTree := d498 :: d492_l2
private theorem d492_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 1 d492_l1 = true := checkDesubChildren_cons_of d498_ok d492_l2_ok
private def d499 : DesubTree := (DG 1 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5).setS 2 0) d499 = true := rfl
private def d492_l0 : List DesubTree := d499 :: d492_l1
private theorem d492_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) 2 T 0 d492_l0 = true := checkDesubChildren_cons_of d499_ok d492_l1_ok
private def d492 : DesubTree := BS 2 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 5) d492 = true := checkDesubTree_branchS_of rfl d492_l0_ok
private def d481_l5 : List DesubTree := d492 :: d481_l6
private theorem d481_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 5 d481_l5 = true := checkDesubChildren_cons_of d492_ok d481_l6_ok
private def d500 : DesubTree := (DG 0 1)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 4) d500 = true := rfl
private def d481_l4 : List DesubTree := d500 :: d481_l5
private theorem d481_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 4 d481_l4 = true := checkDesubChildren_cons_of d500_ok d481_l5_ok
private def d501 : DesubTree := (DG 0 1)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 3) d501 = true := rfl
private def d481_l3 : List DesubTree := d501 :: d481_l4
private theorem d481_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 3 d481_l3 = true := checkDesubChildren_cons_of d501_ok d481_l4_ok
private def d502 : DesubTree := (DG 0 1)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 2) d502 = true := rfl
private def d481_l2 : List DesubTree := d502 :: d481_l3
private theorem d481_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 2 d481_l2 = true := checkDesubChildren_cons_of d502_ok d481_l3_ok
private def d503 : DesubTree := (DG 0 1)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 1) d503 = true := rfl
private def d481_l1 : List DesubTree := d503 :: d481_l2
private theorem d481_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 1 d481_l1 = true := checkDesubChildren_cons_of d503_ok d481_l2_ok
private def d504 : DesubTree := (DG 0 1)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6).setP 1 0) d504 = true := rfl
private def d481_l0 : List DesubTree := d504 :: d481_l1
private theorem d481_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) 1 F 0 d481_l0 = true := checkDesubChildren_cons_of d504_ok d481_l1_ok
private def d481 : DesubTree := BP 1 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) d481 = true := checkDesubTree_branchP_of rfl d481_l0_ok
private def d480_l6 : List DesubTree := d481 :: d480_tl
private theorem d480_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 6 d480_l6 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d505 : DesubTree := (DG 1 1)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 5) d505 = true := rfl
private def d480_l5 : List DesubTree := d505 :: d480_l6
private theorem d480_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 5 d480_l5 = true := checkDesubChildren_cons_of d505_ok d480_l6_ok
private def d506 : DesubTree := (DG 1 1)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 4) d506 = true := rfl
private def d480_l4 : List DesubTree := d506 :: d480_l5
private theorem d480_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 4 d480_l4 = true := checkDesubChildren_cons_of d506_ok d480_l5_ok
private def d507 : DesubTree := (DG 1 1)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 3) d507 = true := rfl
private def d480_l3 : List DesubTree := d507 :: d480_l4
private theorem d480_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 3 d480_l3 = true := checkDesubChildren_cons_of d507_ok d480_l4_ok
private def d508 : DesubTree := (DG 1 1)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 2) d508 = true := rfl
private def d480_l2 : List DesubTree := d508 :: d480_l3
private theorem d480_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 2 d480_l2 = true := checkDesubChildren_cons_of d508_ok d480_l3_ok
private def d509 : DesubTree := (DG 1 1)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 1) d509 = true := rfl
private def d480_l1 : List DesubTree := d509 :: d480_l2
private theorem d480_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 1 d480_l1 = true := checkDesubChildren_cons_of d509_ok d480_l2_ok
private def d510 : DesubTree := (DG 1 1)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 0) d510 = true := rfl
private def d480_l0 : List DesubTree := d510 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 0 d480_l0 = true := checkDesubChildren_cons_of d510_ok d480_l1_ok
private def d480 : DesubTree := BS 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 8) d480 = true := checkDesubTree_branchS_of rfl d480_l0_ok
private def d479_l8 : List DesubTree := d480 :: d479_tl
private theorem d479_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 8 d479_l8 = true := checkDesubChildren_cons_of d480_ok d479_tl_ok
private def d511 : DesubTree := (DG 4 1)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 7) d511 = true := rfl
private def d479_l7 : List DesubTree := d511 :: d479_l8
private theorem d479_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 7 d479_l7 = true := checkDesubChildren_cons_of d511_ok d479_l8_ok
private def d512 : DesubTree := (DG 4 1)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 6) d512 = true := rfl
private def d479_l6 : List DesubTree := d512 :: d479_l7
private theorem d479_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 6 d479_l6 = true := checkDesubChildren_cons_of d512_ok d479_l7_ok
private def d513_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d513_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 7 d513_tl = true := rfl
private def d514_tl : List DesubTree := []
private theorem d514_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 9 d514_tl = true := rfl
private def d515_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 7 d515_tl = true := rfl
private def d516 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 610 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 611 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 6) d516 = true := rfl
private def d515_l6 : List DesubTree := d516 :: d515_tl
private theorem d515_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 6 d515_l6 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DG 1 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 5) d517 = true := rfl
private def d515_l5 : List DesubTree := d517 :: d515_l6
private theorem d515_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 5 d515_l5 = true := checkDesubChildren_cons_of d517_ok d515_l6_ok
private def d518 : DesubTree := (DG 1 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 4) d518 = true := rfl
private def d515_l4 : List DesubTree := d518 :: d515_l5
private theorem d515_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 4 d515_l4 = true := checkDesubChildren_cons_of d518_ok d515_l5_ok
private def d519 : DesubTree := (DG 1 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 3) d519 = true := rfl
private def d515_l3 : List DesubTree := d519 :: d515_l4
private theorem d515_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 3 d515_l3 = true := checkDesubChildren_cons_of d519_ok d515_l4_ok
private def d520 : DesubTree := (DG 1 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 2) d520 = true := rfl
private def d515_l2 : List DesubTree := d520 :: d515_l3
private theorem d515_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 2 d515_l2 = true := checkDesubChildren_cons_of d520_ok d515_l3_ok
private def d521 : DesubTree := (DG 1 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 1) d521 = true := rfl
private def d515_l1 : List DesubTree := d521 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 1 d515_l1 = true := checkDesubChildren_cons_of d521_ok d515_l2_ok
private def d522 : DesubTree := (DG 1 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8).setS 2 0) d522 = true := rfl
private def d515_l0 : List DesubTree := d522 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) 2 T 0 d515_l0 = true := checkDesubChildren_cons_of d522_ok d515_l1_ok
private def d515 : DesubTree := BS 2 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 8) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d514_l8 : List DesubTree := d515 :: d514_tl
private theorem d514_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 8 d514_l8 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d523 : DesubTree := (DG 0 1)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 7) d523 = true := rfl
private def d514_l7 : List DesubTree := d523 :: d514_l8
private theorem d514_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 7 d514_l7 = true := checkDesubChildren_cons_of d523_ok d514_l8_ok
private def d524 : DesubTree := (DG 0 1)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 6) d524 = true := rfl
private def d514_l6 : List DesubTree := d524 :: d514_l7
private theorem d514_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 6 d514_l6 = true := checkDesubChildren_cons_of d524_ok d514_l7_ok
private def d525_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d525_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 7 d525_tl = true := rfl
private def d526 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 608 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 609 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 6) d526 = true := rfl
private def d525_l6 : List DesubTree := d526 :: d525_tl
private theorem d525_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 6 d525_l6 = true := checkDesubChildren_cons_of d526_ok d525_tl_ok
private def d527 : DesubTree := (DG 1 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 5) d527 = true := rfl
private def d525_l5 : List DesubTree := d527 :: d525_l6
private theorem d525_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 5 d525_l5 = true := checkDesubChildren_cons_of d527_ok d525_l6_ok
private def d528 : DesubTree := (DG 1 0)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 4) d528 = true := rfl
private def d525_l4 : List DesubTree := d528 :: d525_l5
private theorem d525_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 4 d525_l4 = true := checkDesubChildren_cons_of d528_ok d525_l5_ok
private def d529 : DesubTree := (DG 1 0)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 3) d529 = true := rfl
private def d525_l3 : List DesubTree := d529 :: d525_l4
private theorem d525_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 3 d525_l3 = true := checkDesubChildren_cons_of d529_ok d525_l4_ok
private def d530 : DesubTree := (DG 1 0)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 2) d530 = true := rfl
private def d525_l2 : List DesubTree := d530 :: d525_l3
private theorem d525_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 2 d525_l2 = true := checkDesubChildren_cons_of d530_ok d525_l3_ok
private def d531 : DesubTree := (DG 1 0)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 1) d531 = true := rfl
private def d525_l1 : List DesubTree := d531 :: d525_l2
private theorem d525_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 1 d525_l1 = true := checkDesubChildren_cons_of d531_ok d525_l2_ok
private def d532 : DesubTree := (DG 1 0)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5).setS 2 0) d532 = true := rfl
private def d525_l0 : List DesubTree := d532 :: d525_l1
private theorem d525_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) 2 T 0 d525_l0 = true := checkDesubChildren_cons_of d532_ok d525_l1_ok
private def d525 : DesubTree := BS 2 d525_l0
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 5) d525 = true := checkDesubTree_branchS_of rfl d525_l0_ok
private def d514_l5 : List DesubTree := d525 :: d514_l6
private theorem d514_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 5 d514_l5 = true := checkDesubChildren_cons_of d525_ok d514_l6_ok
private def d533 : DesubTree := (DG 0 1)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 4) d533 = true := rfl
private def d514_l4 : List DesubTree := d533 :: d514_l5
private theorem d514_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 4 d514_l4 = true := checkDesubChildren_cons_of d533_ok d514_l5_ok
private def d534 : DesubTree := (DG 0 1)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 3) d534 = true := rfl
private def d514_l3 : List DesubTree := d534 :: d514_l4
private theorem d514_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 3 d514_l3 = true := checkDesubChildren_cons_of d534_ok d514_l4_ok
private def d535 : DesubTree := (DG 0 1)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 2) d535 = true := rfl
private def d514_l2 : List DesubTree := d535 :: d514_l3
private theorem d514_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 2 d514_l2 = true := checkDesubChildren_cons_of d535_ok d514_l3_ok
private def d536 : DesubTree := (DG 0 1)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 1) d536 = true := rfl
private def d514_l1 : List DesubTree := d536 :: d514_l2
private theorem d514_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 1 d514_l1 = true := checkDesubChildren_cons_of d536_ok d514_l2_ok
private def d537 : DesubTree := (DG 0 1)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6).setP 1 0) d537 = true := rfl
private def d514_l0 : List DesubTree := d537 :: d514_l1
private theorem d514_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) 1 F 0 d514_l0 = true := checkDesubChildren_cons_of d537_ok d514_l1_ok
private def d514 : DesubTree := BP 1 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private def d513_l6 : List DesubTree := d514 :: d513_tl
private theorem d513_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 6 d513_l6 = true := checkDesubChildren_cons_of d514_ok d513_tl_ok
private def d538 : DesubTree := (DG 1 1)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 5) d538 = true := rfl
private def d513_l5 : List DesubTree := d538 :: d513_l6
private theorem d513_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 5 d513_l5 = true := checkDesubChildren_cons_of d538_ok d513_l6_ok
private def d539 : DesubTree := (DG 1 1)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 4) d539 = true := rfl
private def d513_l4 : List DesubTree := d539 :: d513_l5
private theorem d513_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 4 d513_l4 = true := checkDesubChildren_cons_of d539_ok d513_l5_ok
private def d540 : DesubTree := (DG 1 1)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 3) d540 = true := rfl
private def d513_l3 : List DesubTree := d540 :: d513_l4
private theorem d513_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 3 d513_l3 = true := checkDesubChildren_cons_of d540_ok d513_l4_ok
private def d541 : DesubTree := (DG 1 1)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 2) d541 = true := rfl
private def d513_l2 : List DesubTree := d541 :: d513_l3
private theorem d513_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 2 d513_l2 = true := checkDesubChildren_cons_of d541_ok d513_l3_ok
private def d542 : DesubTree := (DG 1 1)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 1) d542 = true := rfl
private def d513_l1 : List DesubTree := d542 :: d513_l2
private theorem d513_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 1 d513_l1 = true := checkDesubChildren_cons_of d542_ok d513_l2_ok
private def d543 : DesubTree := (DG 1 1)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 0) d543 = true := rfl
private def d513_l0 : List DesubTree := d543 :: d513_l1
private theorem d513_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 0 d513_l0 = true := checkDesubChildren_cons_of d543_ok d513_l1_ok
private def d513 : DesubTree := BS 0 d513_l0
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 5) d513 = true := checkDesubTree_branchS_of rfl d513_l0_ok
private def d479_l5 : List DesubTree := d513 :: d479_l6
private theorem d479_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 5 d479_l5 = true := checkDesubChildren_cons_of d513_ok d479_l6_ok
private def d544 : DesubTree := (DG 4 1)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 4) d544 = true := rfl
private def d479_l4 : List DesubTree := d544 :: d479_l5
private theorem d479_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 4 d479_l4 = true := checkDesubChildren_cons_of d544_ok d479_l5_ok
private def d545 : DesubTree := (DG 4 1)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 3) d545 = true := rfl
private def d479_l3 : List DesubTree := d545 :: d479_l4
private theorem d479_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 3 d479_l3 = true := checkDesubChildren_cons_of d545_ok d479_l4_ok
private def d546 : DesubTree := (DG 4 1)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 2) d546 = true := rfl
private def d479_l2 : List DesubTree := d546 :: d479_l3
private theorem d479_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 2 d479_l2 = true := checkDesubChildren_cons_of d546_ok d479_l3_ok
private def d547 : DesubTree := (DG 4 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 1) d547 = true := rfl
private def d479_l1 : List DesubTree := d547 :: d479_l2
private theorem d479_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 1 d479_l1 = true := checkDesubChildren_cons_of d547_ok d479_l2_ok
private def d548 : DesubTree := (DG 4 1)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 5).setS 1 6).setP 2 0) d548 = true := rfl
private def d479_l0 : List DesubTree := d548 :: d479_l1
private theorem d479_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) 2 F 0 d479_l0 = true := checkDesubChildren_cons_of d548_ok d479_l1_ok
private def d479 : DesubTree := BP 2 d479_l0
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 6) d479 = true := checkDesubTree_branchP_of rfl d479_l0_ok
private def d478_l6 : List DesubTree := d479 :: d478_tl
private theorem d478_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 6 d478_l6 = true := checkDesubChildren_cons_of d479_ok d478_tl_ok
private def d549 : DesubTree := (DG 0 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 5) d549 = true := rfl
private def d478_l5 : List DesubTree := d549 :: d478_l6
private theorem d478_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 5 d478_l5 = true := checkDesubChildren_cons_of d549_ok d478_l6_ok
private def d550 : DesubTree := (DG 0 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 4) d550 = true := rfl
private def d478_l4 : List DesubTree := d550 :: d478_l5
private theorem d478_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 4 d478_l4 = true := checkDesubChildren_cons_of d550_ok d478_l5_ok
private def d551 : DesubTree := (DG 0 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 3) d551 = true := rfl
private def d478_l3 : List DesubTree := d551 :: d478_l4
private theorem d478_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 3 d478_l3 = true := checkDesubChildren_cons_of d551_ok d478_l4_ok
private def d552 : DesubTree := (DG 0 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 2) d552 = true := rfl
private def d478_l2 : List DesubTree := d552 :: d478_l3
private theorem d478_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 2 d478_l2 = true := checkDesubChildren_cons_of d552_ok d478_l3_ok
private def d553 : DesubTree := (DG 0 0)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 1) d553 = true := rfl
private def d478_l1 : List DesubTree := d553 :: d478_l2
private theorem d478_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 1 d478_l1 = true := checkDesubChildren_cons_of d553_ok d478_l2_ok
private def d554 : DesubTree := (DG 0 0)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 5).setS 1 0) d554 = true := rfl
private def d478_l0 : List DesubTree := d554 :: d478_l1
private theorem d478_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 5) 1 T 0 d478_l0 = true := checkDesubChildren_cons_of d554_ok d478_l1_ok
private def d478 : DesubTree := BS 1 d478_l0
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 5) d478 = true := checkDesubTree_branchS_of rfl d478_l0_ok
private def d373_l5 : List DesubTree := d478 :: d373_l6
private theorem d373_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 5 d373_l5 = true := checkDesubChildren_cons_of d478_ok d373_l6_ok
private def d555_tl : List DesubTree := [(DG 0 0)]
private theorem d555_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 10 d555_tl = true := rfl
private def d556_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d556_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 5 d556_tl = true := rfl
private def d557_tl : List DesubTree := [(DG 1 1)]
private theorem d557_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 10 d557_tl = true := rfl
private def d558_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 9) 1 F 0 d558_tl = true := rfl
private def d558 : DesubTree := BP 1 d558_tl
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 9) d558 = true := checkDesubTree_branchP_of rfl d558_tl_ok
private def d557_l9 : List DesubTree := d558 :: d557_tl
private theorem d557_l9_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 9 d557_l9 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (DG 1 1)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 8) d559 = true := rfl
private def d557_l8 : List DesubTree := d559 :: d557_l9
private theorem d557_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 8 d557_l8 = true := checkDesubChildren_cons_of d559_ok d557_l9_ok
private def d560 : DesubTree := (DG 1 1)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 7) d560 = true := rfl
private def d557_l7 : List DesubTree := d560 :: d557_l8
private theorem d557_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 7 d557_l7 = true := checkDesubChildren_cons_of d560_ok d557_l8_ok
private def d561 : DesubTree := (DG 1 1)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 6) d561 = true := rfl
private def d557_l6 : List DesubTree := d561 :: d557_l7
private theorem d557_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 6 d557_l6 = true := checkDesubChildren_cons_of d561_ok d557_l7_ok
private def d562 : DesubTree := (DG 1 1)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 5) d562 = true := rfl
private def d557_l5 : List DesubTree := d562 :: d557_l6
private theorem d557_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 5 d557_l5 = true := checkDesubChildren_cons_of d562_ok d557_l6_ok
private def d563 : DesubTree := (DG 1 1)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 4) d563 = true := rfl
private def d557_l4 : List DesubTree := d563 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 4 d557_l4 = true := checkDesubChildren_cons_of d563_ok d557_l5_ok
private def d564 : DesubTree := (DG 1 1)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 3) d564 = true := rfl
private def d557_l3 : List DesubTree := d564 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 3 d557_l3 = true := checkDesubChildren_cons_of d564_ok d557_l4_ok
private def d565 : DesubTree := (DG 1 1)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 2) d565 = true := rfl
private def d557_l2 : List DesubTree := d565 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 2 d557_l2 = true := checkDesubChildren_cons_of d565_ok d557_l3_ok
private def d566 : DesubTree := (DG 1 1)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 1) d566 = true := rfl
private def d557_l1 : List DesubTree := d566 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 1 d557_l1 = true := checkDesubChildren_cons_of d566_ok d557_l2_ok
private def d567 : DesubTree := (DG 1 1)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 4).setS 1 9).setP 2 4).setS 0 0) d567 = true := rfl
private def d557_l0 : List DesubTree := d567 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) 0 T 0 d557_l0 = true := checkDesubChildren_cons_of d567_ok d557_l1_ok
private def d557 : DesubTree := BS 0 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 4) d557 = true := checkDesubTree_branchS_of rfl d557_l0_ok
private def d556_l4 : List DesubTree := d557 :: d556_tl
private theorem d556_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 4 d556_l4 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d568 : DesubTree := (DG 4 1)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 3) d568 = true := rfl
private def d556_l3 : List DesubTree := d568 :: d556_l4
private theorem d556_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 3 d556_l3 = true := checkDesubChildren_cons_of d568_ok d556_l4_ok
private def d569 : DesubTree := (DG 4 1)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 2) d569 = true := rfl
private def d556_l2 : List DesubTree := d569 :: d556_l3
private theorem d556_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 2 d556_l2 = true := checkDesubChildren_cons_of d569_ok d556_l3_ok
private def d570 : DesubTree := (DG 4 1)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 1) d570 = true := rfl
private def d556_l1 : List DesubTree := d570 :: d556_l2
private theorem d556_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 1 d556_l1 = true := checkDesubChildren_cons_of d570_ok d556_l2_ok
private def d571 : DesubTree := (DG 4 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 4).setS 1 9).setP 2 0) d571 = true := rfl
private def d556_l0 : List DesubTree := d571 :: d556_l1
private theorem d556_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) 2 F 0 d556_l0 = true := checkDesubChildren_cons_of d571_ok d556_l1_ok
private def d556 : DesubTree := BP 2 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 9) d556 = true := checkDesubTree_branchP_of rfl d556_l0_ok
private def d555_l9 : List DesubTree := d556 :: d555_tl
private theorem d555_l9_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 9 d555_l9 = true := checkDesubChildren_cons_of d556_ok d555_tl_ok
private def d572 : DesubTree := (DG 0 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 8) d572 = true := rfl
private def d555_l8 : List DesubTree := d572 :: d555_l9
private theorem d555_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 8 d555_l8 = true := checkDesubChildren_cons_of d572_ok d555_l9_ok
private def d573 : DesubTree := (DG 0 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 7) d573 = true := rfl
private def d555_l7 : List DesubTree := d573 :: d555_l8
private theorem d555_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 7 d555_l7 = true := checkDesubChildren_cons_of d573_ok d555_l8_ok
private def d574 : DesubTree := (DG 0 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 6) d574 = true := rfl
private def d555_l6 : List DesubTree := d574 :: d555_l7
private theorem d555_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 6 d555_l6 = true := checkDesubChildren_cons_of d574_ok d555_l7_ok
private def d575 : DesubTree := (DG 0 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 5) d575 = true := rfl
private def d555_l5 : List DesubTree := d575 :: d555_l6
private theorem d555_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 5 d555_l5 = true := checkDesubChildren_cons_of d575_ok d555_l6_ok
private def d576 : DesubTree := (DG 0 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 4) d576 = true := rfl
private def d555_l4 : List DesubTree := d576 :: d555_l5
private theorem d555_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 4 d555_l4 = true := checkDesubChildren_cons_of d576_ok d555_l5_ok
private def d577 : DesubTree := (DG 0 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 3) d577 = true := rfl
private def d555_l3 : List DesubTree := d577 :: d555_l4
private theorem d555_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 3 d555_l3 = true := checkDesubChildren_cons_of d577_ok d555_l4_ok
private def d578 : DesubTree := (DG 0 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 2) d578 = true := rfl
private def d555_l2 : List DesubTree := d578 :: d555_l3
private theorem d555_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 2 d555_l2 = true := checkDesubChildren_cons_of d578_ok d555_l3_ok
private def d579 : DesubTree := (DG 0 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 1) d579 = true := rfl
private def d555_l1 : List DesubTree := d579 :: d555_l2
private theorem d555_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 1 d555_l1 = true := checkDesubChildren_cons_of d579_ok d555_l2_ok
private def d580 : DesubTree := (DG 0 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 4).setS 1 0) d580 = true := rfl
private def d555_l0 : List DesubTree := d580 :: d555_l1
private theorem d555_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 4) 1 T 0 d555_l0 = true := checkDesubChildren_cons_of d580_ok d555_l1_ok
private def d555 : DesubTree := BS 1 d555_l0
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 4) d555 = true := checkDesubTree_branchS_of rfl d555_l0_ok
private def d373_l4 : List DesubTree := d555 :: d373_l5
private theorem d373_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 4 d373_l4 = true := checkDesubChildren_cons_of d555_ok d373_l5_ok
private def d581_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 8 d581_tl = true := rfl
private def d582_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) 2 F 4 d582_tl = true := rfl
private def d583_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 8 d583_tl = true := rfl
private def d584_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) 1 F 4 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 5 d585_tl = true := rfl
private def d586 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3).setS 2 4) d586 = true := rfl
private def d585_l4 : List DesubTree := d586 :: d585_tl
private theorem d585_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 4 d585_l4 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d587 : DesubTree := (DG 1 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3).setS 2 3) d587 = true := rfl
private def d585_l3 : List DesubTree := d587 :: d585_l4
private theorem d585_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 3 d585_l3 = true := checkDesubChildren_cons_of d587_ok d585_l4_ok
private def d588 : DesubTree := (DG 1 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3).setS 2 2) d588 = true := rfl
private def d585_l2 : List DesubTree := d588 :: d585_l3
private theorem d585_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 2 d585_l2 = true := checkDesubChildren_cons_of d588_ok d585_l3_ok
private def d589 : DesubTree := (DG 1 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3).setS 2 1) d589 = true := rfl
private def d585_l1 : List DesubTree := d589 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 1 d585_l1 = true := checkDesubChildren_cons_of d589_ok d585_l2_ok
private def d590 : DesubTree := (DG 1 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3).setS 2 0) d590 = true := rfl
private def d585_l0 : List DesubTree := d590 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) 2 T 0 d585_l0 = true := checkDesubChildren_cons_of d590_ok d585_l1_ok
private def d585 : DesubTree := BS 2 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 3) d585 = true := checkDesubTree_branchS_of rfl d585_l0_ok
private def d584_l3 : List DesubTree := d585 :: d584_tl
private theorem d584_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) 1 F 3 d584_l3 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d591 : DesubTree := (DG 0 1)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 2) d591 = true := rfl
private def d584_l2 : List DesubTree := d591 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) 1 F 2 d584_l2 = true := checkDesubChildren_cons_of d591_ok d584_l3_ok
private def d592 : DesubTree := (DG 0 1)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 1) d592 = true := rfl
private def d584_l1 : List DesubTree := d592 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) 1 F 1 d584_l1 = true := checkDesubChildren_cons_of d592_ok d584_l2_ok
private def d593 : DesubTree := (DG 0 1)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7).setP 1 0) d593 = true := rfl
private def d584_l0 : List DesubTree := d593 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) 1 F 0 d584_l0 = true := checkDesubChildren_cons_of d593_ok d584_l1_ok
private def d584 : DesubTree := BP 1 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 7) d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private def d583_l7 : List DesubTree := d584 :: d583_tl
private theorem d583_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 7 d583_l7 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 6) d594 = true := rfl
private def d583_l6 : List DesubTree := d594 :: d583_l7
private theorem d583_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 6 d583_l6 = true := checkDesubChildren_cons_of d594_ok d583_l7_ok
private def d595 : DesubTree := (DG 1 1)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 5) d595 = true := rfl
private def d583_l5 : List DesubTree := d595 :: d583_l6
private theorem d583_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 5 d583_l5 = true := checkDesubChildren_cons_of d595_ok d583_l6_ok
private def d596_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) 1 F 4 d596_tl = true := rfl
private def d597_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d597_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 5 d597_tl = true := rfl
private def d598 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3).setS 2 4) d598 = true := rfl
private def d597_l4 : List DesubTree := d598 :: d597_tl
private theorem d597_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 4 d597_l4 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d599 : DesubTree := (DG 1 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3).setS 2 3) d599 = true := rfl
private def d597_l3 : List DesubTree := d599 :: d597_l4
private theorem d597_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 3 d597_l3 = true := checkDesubChildren_cons_of d599_ok d597_l4_ok
private def d600 : DesubTree := (DG 1 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3).setS 2 2) d600 = true := rfl
private def d597_l2 : List DesubTree := d600 :: d597_l3
private theorem d597_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 2 d597_l2 = true := checkDesubChildren_cons_of d600_ok d597_l3_ok
private def d601 : DesubTree := (DG 1 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3).setS 2 1) d601 = true := rfl
private def d597_l1 : List DesubTree := d601 :: d597_l2
private theorem d597_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 1 d597_l1 = true := checkDesubChildren_cons_of d601_ok d597_l2_ok
private def d602 : DesubTree := (DG 1 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3).setS 2 0) d602 = true := rfl
private def d597_l0 : List DesubTree := d602 :: d597_l1
private theorem d597_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) 2 T 0 d597_l0 = true := checkDesubChildren_cons_of d602_ok d597_l1_ok
private def d597 : DesubTree := BS 2 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 3) d597 = true := checkDesubTree_branchS_of rfl d597_l0_ok
private def d596_l3 : List DesubTree := d597 :: d596_tl
private theorem d596_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) 1 F 3 d596_l3 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d603 : DesubTree := (DG 0 1)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 2) d603 = true := rfl
private def d596_l2 : List DesubTree := d603 :: d596_l3
private theorem d596_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) 1 F 2 d596_l2 = true := checkDesubChildren_cons_of d603_ok d596_l3_ok
private def d604 : DesubTree := (DG 0 1)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 1) d604 = true := rfl
private def d596_l1 : List DesubTree := d604 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) 1 F 1 d596_l1 = true := checkDesubChildren_cons_of d604_ok d596_l2_ok
private def d605 : DesubTree := (DG 0 1)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4).setP 1 0) d605 = true := rfl
private def d596_l0 : List DesubTree := d605 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) 1 F 0 d596_l0 = true := checkDesubChildren_cons_of d605_ok d596_l1_ok
private def d596 : DesubTree := BP 1 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) d596 = true := checkDesubTree_branchP_of rfl d596_l0_ok
private def d583_l4 : List DesubTree := d596 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 4 d583_l4 = true := checkDesubChildren_cons_of d596_ok d583_l5_ok
private def d606 : DesubTree := (DG 1 1)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 3) d606 = true := rfl
private def d583_l3 : List DesubTree := d606 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 3 d583_l3 = true := checkDesubChildren_cons_of d606_ok d583_l4_ok
private def d607 : DesubTree := (DG 1 1)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 2) d607 = true := rfl
private def d583_l2 : List DesubTree := d607 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 2 d583_l2 = true := checkDesubChildren_cons_of d607_ok d583_l3_ok
private def d608 : DesubTree := (DG 1 1)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 1) d608 = true := rfl
private def d583_l1 : List DesubTree := d608 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 1 d583_l1 = true := checkDesubChildren_cons_of d608_ok d583_l2_ok
private def d609 : DesubTree := (DG 1 1)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 0) d609 = true := rfl
private def d583_l0 : List DesubTree := d609 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 0 d583_l0 = true := checkDesubChildren_cons_of d609_ok d583_l1_ok
private def d583 : DesubTree := BS 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 3) d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private def d582_l3 : List DesubTree := d583 :: d582_tl
private theorem d582_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) 2 F 3 d582_l3 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d610 : DesubTree := (DG 4 1)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 2) d610 = true := rfl
private def d582_l2 : List DesubTree := d610 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) 2 F 2 d582_l2 = true := checkDesubChildren_cons_of d610_ok d582_l3_ok
private def d611 : DesubTree := (DG 4 1)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 1) d611 = true := rfl
private def d582_l1 : List DesubTree := d611 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) 2 F 1 d582_l1 = true := checkDesubChildren_cons_of d611_ok d582_l2_ok
private def d612 : DesubTree := (DG 4 1)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 7).setP 2 0) d612 = true := rfl
private def d582_l0 : List DesubTree := d612 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) 2 F 0 d582_l0 = true := checkDesubChildren_cons_of d612_ok d582_l1_ok
private def d582 : DesubTree := BP 2 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 7) d582 = true := checkDesubTree_branchP_of rfl d582_l0_ok
private def d581_l7 : List DesubTree := d582 :: d581_tl
private theorem d581_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 7 d581_l7 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d613 : DesubTree := (DG 0 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 6) d613 = true := rfl
private def d581_l6 : List DesubTree := d613 :: d581_l7
private theorem d581_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 6 d581_l6 = true := checkDesubChildren_cons_of d613_ok d581_l7_ok
private def d614 : DesubTree := (DG 0 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 5) d614 = true := rfl
private def d581_l5 : List DesubTree := d614 :: d581_l6
private theorem d581_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 5 d581_l5 = true := checkDesubChildren_cons_of d614_ok d581_l6_ok
private def d615_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d615_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) 2 F 4 d615_tl = true := rfl
private def d616_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 8 d616_tl = true := rfl
private def d617_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) 1 F 4 d617_tl = true := rfl
private def d618_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 5 d618_tl = true := rfl
private def d619 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3).setS 2 4) d619 = true := rfl
private def d618_l4 : List DesubTree := d619 :: d618_tl
private theorem d618_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 4 d618_l4 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d620 : DesubTree := (DG 1 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3).setS 2 3) d620 = true := rfl
private def d618_l3 : List DesubTree := d620 :: d618_l4
private theorem d618_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 3 d618_l3 = true := checkDesubChildren_cons_of d620_ok d618_l4_ok
private def d621 : DesubTree := (DG 1 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3).setS 2 2) d621 = true := rfl
private def d618_l2 : List DesubTree := d621 :: d618_l3
private theorem d618_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 2 d618_l2 = true := checkDesubChildren_cons_of d621_ok d618_l3_ok
private def d622 : DesubTree := (DG 1 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3).setS 2 1) d622 = true := rfl
private def d618_l1 : List DesubTree := d622 :: d618_l2
private theorem d618_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 1 d618_l1 = true := checkDesubChildren_cons_of d622_ok d618_l2_ok
private def d623 : DesubTree := (DG 1 0)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3).setS 2 0) d623 = true := rfl
private def d618_l0 : List DesubTree := d623 :: d618_l1
private theorem d618_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) 2 T 0 d618_l0 = true := checkDesubChildren_cons_of d623_ok d618_l1_ok
private def d618 : DesubTree := BS 2 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 3) d618 = true := checkDesubTree_branchS_of rfl d618_l0_ok
private def d617_l3 : List DesubTree := d618 :: d617_tl
private theorem d617_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) 1 F 3 d617_l3 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d624 : DesubTree := (DG 0 1)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 2) d624 = true := rfl
private def d617_l2 : List DesubTree := d624 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) 1 F 2 d617_l2 = true := checkDesubChildren_cons_of d624_ok d617_l3_ok
private def d625 : DesubTree := (DG 0 1)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 1) d625 = true := rfl
private def d617_l1 : List DesubTree := d625 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) 1 F 1 d617_l1 = true := checkDesubChildren_cons_of d625_ok d617_l2_ok
private def d626 : DesubTree := (DG 0 1)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7).setP 1 0) d626 = true := rfl
private def d617_l0 : List DesubTree := d626 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) 1 F 0 d617_l0 = true := checkDesubChildren_cons_of d626_ok d617_l1_ok
private def d617 : DesubTree := BP 1 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 7) d617 = true := checkDesubTree_branchP_of rfl d617_l0_ok
private def d616_l7 : List DesubTree := d617 :: d616_tl
private theorem d616_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 7 d616_l7 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d627 : DesubTree := (DG 1 1)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 6) d627 = true := rfl
private def d616_l6 : List DesubTree := d627 :: d616_l7
private theorem d616_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 6 d616_l6 = true := checkDesubChildren_cons_of d627_ok d616_l7_ok
private def d628 : DesubTree := (DG 1 1)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 5) d628 = true := rfl
private def d616_l5 : List DesubTree := d628 :: d616_l6
private theorem d616_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 5 d616_l5 = true := checkDesubChildren_cons_of d628_ok d616_l6_ok
private def d629_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) 1 F 4 d629_tl = true := rfl
private def d630_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d630_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 5 d630_tl = true := rfl
private def d631 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3).setS 2 4) d631 = true := rfl
private def d630_l4 : List DesubTree := d631 :: d630_tl
private theorem d630_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 4 d630_l4 = true := checkDesubChildren_cons_of d631_ok d630_tl_ok
private def d632 : DesubTree := (DG 1 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3).setS 2 3) d632 = true := rfl
private def d630_l3 : List DesubTree := d632 :: d630_l4
private theorem d630_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 3 d630_l3 = true := checkDesubChildren_cons_of d632_ok d630_l4_ok
private def d633 : DesubTree := (DG 1 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3).setS 2 2) d633 = true := rfl
private def d630_l2 : List DesubTree := d633 :: d630_l3
private theorem d630_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 2 d630_l2 = true := checkDesubChildren_cons_of d633_ok d630_l3_ok
private def d634 : DesubTree := (DG 1 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3).setS 2 1) d634 = true := rfl
private def d630_l1 : List DesubTree := d634 :: d630_l2
private theorem d630_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 1 d630_l1 = true := checkDesubChildren_cons_of d634_ok d630_l2_ok
private def d635 : DesubTree := (DG 1 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3).setS 2 0) d635 = true := rfl
private def d630_l0 : List DesubTree := d635 :: d630_l1
private theorem d630_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) 2 T 0 d630_l0 = true := checkDesubChildren_cons_of d635_ok d630_l1_ok
private def d630 : DesubTree := BS 2 d630_l0
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 3) d630 = true := checkDesubTree_branchS_of rfl d630_l0_ok
private def d629_l3 : List DesubTree := d630 :: d629_tl
private theorem d629_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) 1 F 3 d629_l3 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d636 : DesubTree := (DG 0 1)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 2) d636 = true := rfl
private def d629_l2 : List DesubTree := d636 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) 1 F 2 d629_l2 = true := checkDesubChildren_cons_of d636_ok d629_l3_ok
private def d637 : DesubTree := (DG 0 1)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 1) d637 = true := rfl
private def d629_l1 : List DesubTree := d637 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) 1 F 1 d629_l1 = true := checkDesubChildren_cons_of d637_ok d629_l2_ok
private def d638 : DesubTree := (DG 0 1)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4).setP 1 0) d638 = true := rfl
private def d629_l0 : List DesubTree := d638 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) 1 F 0 d629_l0 = true := checkDesubChildren_cons_of d638_ok d629_l1_ok
private def d629 : DesubTree := BP 1 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) d629 = true := checkDesubTree_branchP_of rfl d629_l0_ok
private def d616_l4 : List DesubTree := d629 :: d616_l5
private theorem d616_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 4 d616_l4 = true := checkDesubChildren_cons_of d629_ok d616_l5_ok
private def d639 : DesubTree := (DG 1 1)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 3) d639 = true := rfl
private def d616_l3 : List DesubTree := d639 :: d616_l4
private theorem d616_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 3 d616_l3 = true := checkDesubChildren_cons_of d639_ok d616_l4_ok
private def d640 : DesubTree := (DG 1 1)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 2) d640 = true := rfl
private def d616_l2 : List DesubTree := d640 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 2 d616_l2 = true := checkDesubChildren_cons_of d640_ok d616_l3_ok
private def d641 : DesubTree := (DG 1 1)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 1) d641 = true := rfl
private def d616_l1 : List DesubTree := d641 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 1 d616_l1 = true := checkDesubChildren_cons_of d641_ok d616_l2_ok
private def d642 : DesubTree := (DG 1 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 0) d642 = true := rfl
private def d616_l0 : List DesubTree := d642 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 0 d616_l0 = true := checkDesubChildren_cons_of d642_ok d616_l1_ok
private def d616 : DesubTree := BS 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 3) d616 = true := checkDesubTree_branchS_of rfl d616_l0_ok
private def d615_l3 : List DesubTree := d616 :: d615_tl
private theorem d615_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) 2 F 3 d615_l3 = true := checkDesubChildren_cons_of d616_ok d615_tl_ok
private def d643 : DesubTree := (DG 4 1)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 2) d643 = true := rfl
private def d615_l2 : List DesubTree := d643 :: d615_l3
private theorem d615_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) 2 F 2 d615_l2 = true := checkDesubChildren_cons_of d643_ok d615_l3_ok
private def d644 : DesubTree := (DG 4 1)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 1) d644 = true := rfl
private def d615_l1 : List DesubTree := d644 :: d615_l2
private theorem d615_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) 2 F 1 d615_l1 = true := checkDesubChildren_cons_of d644_ok d615_l2_ok
private def d645 : DesubTree := (DG 4 1)
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 3).setS 1 4).setP 2 0) d645 = true := rfl
private def d615_l0 : List DesubTree := d645 :: d615_l1
private theorem d615_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) 2 F 0 d615_l0 = true := checkDesubChildren_cons_of d645_ok d615_l1_ok
private def d615 : DesubTree := BP 2 d615_l0
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 4) d615 = true := checkDesubTree_branchP_of rfl d615_l0_ok
private def d581_l4 : List DesubTree := d615 :: d581_l5
private theorem d581_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 4 d581_l4 = true := checkDesubChildren_cons_of d615_ok d581_l5_ok
private def d646 : DesubTree := (DG 0 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 3) d646 = true := rfl
private def d581_l3 : List DesubTree := d646 :: d581_l4
private theorem d581_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 3 d581_l3 = true := checkDesubChildren_cons_of d646_ok d581_l4_ok
private def d647 : DesubTree := (DG 0 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 2) d647 = true := rfl
private def d581_l2 : List DesubTree := d647 :: d581_l3
private theorem d581_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 2 d581_l2 = true := checkDesubChildren_cons_of d647_ok d581_l3_ok
private def d648 : DesubTree := (DG 0 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 1) d648 = true := rfl
private def d581_l1 : List DesubTree := d648 :: d581_l2
private theorem d581_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 1 d581_l1 = true := checkDesubChildren_cons_of d648_ok d581_l2_ok
private def d649 : DesubTree := (DG 0 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 3).setS 1 0) d649 = true := rfl
private def d581_l0 : List DesubTree := d649 :: d581_l1
private theorem d581_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 3) 1 T 0 d581_l0 = true := checkDesubChildren_cons_of d649_ok d581_l1_ok
private def d581 : DesubTree := BS 1 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 3) d581 = true := checkDesubTree_branchS_of rfl d581_l0_ok
private def d373_l3 : List DesubTree := d581 :: d373_l4
private theorem d373_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 3 d373_l3 = true := checkDesubChildren_cons_of d581_ok d373_l4_ok
private def d650_tl : List DesubTree := []
private theorem d650_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 11 d650_tl = true := rfl
private def d651_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 10) 2 F 3 d651_tl = true := rfl
private def d652_tl : List DesubTree := []
private theorem d652_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 11 d652_tl = true := rfl
private def d653_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10) 1 F 3 d653_tl = true := rfl
private def d654_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 9 d654_tl = true := rfl
private def d655 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 8) d655 = true := rfl
private def d654_l8 : List DesubTree := d655 :: d654_tl
private theorem d654_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 8 d654_l8 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DG 1 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 7) d656 = true := rfl
private def d654_l7 : List DesubTree := d656 :: d654_l8
private theorem d654_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 7 d654_l7 = true := checkDesubChildren_cons_of d656_ok d654_l8_ok
private def d657 : DesubTree := (DG 1 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 6) d657 = true := rfl
private def d654_l6 : List DesubTree := d657 :: d654_l7
private theorem d654_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 6 d654_l6 = true := checkDesubChildren_cons_of d657_ok d654_l7_ok
private def d658 : DesubTree := (DG 1 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 5) d658 = true := rfl
private def d654_l5 : List DesubTree := d658 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 5 d654_l5 = true := checkDesubChildren_cons_of d658_ok d654_l6_ok
private def d659 : DesubTree := (DG 1 0)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 4) d659 = true := rfl
private def d654_l4 : List DesubTree := d659 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 4 d654_l4 = true := checkDesubChildren_cons_of d659_ok d654_l5_ok
private def d660 : DesubTree := (DG 1 0)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 3) d660 = true := rfl
private def d654_l3 : List DesubTree := d660 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 3 d654_l3 = true := checkDesubChildren_cons_of d660_ok d654_l4_ok
private def d661 : DesubTree := (DG 1 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 2) d661 = true := rfl
private def d654_l2 : List DesubTree := d661 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 2 d654_l2 = true := checkDesubChildren_cons_of d661_ok d654_l3_ok
private def d662 : DesubTree := (DG 1 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 1) d662 = true := rfl
private def d654_l1 : List DesubTree := d662 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 1 d654_l1 = true := checkDesubChildren_cons_of d662_ok d654_l2_ok
private def d663 : DesubTree := (DG 1 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2).setS 2 0) d663 = true := rfl
private def d654_l0 : List DesubTree := d663 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) 2 T 0 d654_l0 = true := checkDesubChildren_cons_of d663_ok d654_l1_ok
private def d654 : DesubTree := BS 2 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 2) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d653_l2 : List DesubTree := d654 :: d653_tl
private theorem d653_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10) 1 F 2 d653_l2 = true := checkDesubChildren_cons_of d654_ok d653_tl_ok
private def d664 : DesubTree := (DG 0 1)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 1) d664 = true := rfl
private def d653_l1 : List DesubTree := d664 :: d653_l2
private theorem d653_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10) 1 F 1 d653_l1 = true := checkDesubChildren_cons_of d664_ok d653_l2_ok
private def d665 : DesubTree := (DG 0 1)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10).setP 1 0) d665 = true := rfl
private def d653_l0 : List DesubTree := d665 :: d653_l1
private theorem d653_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10) 1 F 0 d653_l0 = true := checkDesubChildren_cons_of d665_ok d653_l1_ok
private def d653 : DesubTree := BP 1 d653_l0
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 10) d653 = true := checkDesubTree_branchP_of rfl d653_l0_ok
private def d652_l10 : List DesubTree := d653 :: d652_tl
private theorem d652_l10_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 10 d652_l10 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d666 : DesubTree := (DG 1 1)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 9) d666 = true := rfl
private def d652_l9 : List DesubTree := d666 :: d652_l10
private theorem d652_l9_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 9 d652_l9 = true := checkDesubChildren_cons_of d666_ok d652_l10_ok
private def d667_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d667_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) 1 F 3 d667_tl = true := rfl
private def d668_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d668_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 9 d668_tl = true := rfl
private def d669 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 8) d669 = true := rfl
private def d668_l8 : List DesubTree := d669 :: d668_tl
private theorem d668_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 8 d668_l8 = true := checkDesubChildren_cons_of d669_ok d668_tl_ok
private def d670 : DesubTree := (DG 1 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 7) d670 = true := rfl
private def d668_l7 : List DesubTree := d670 :: d668_l8
private theorem d668_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 7 d668_l7 = true := checkDesubChildren_cons_of d670_ok d668_l8_ok
private def d671 : DesubTree := (DG 1 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 6) d671 = true := rfl
private def d668_l6 : List DesubTree := d671 :: d668_l7
private theorem d668_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 6 d668_l6 = true := checkDesubChildren_cons_of d671_ok d668_l7_ok
private def d672 : DesubTree := (DG 1 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 5) d672 = true := rfl
private def d668_l5 : List DesubTree := d672 :: d668_l6
private theorem d668_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 5 d668_l5 = true := checkDesubChildren_cons_of d672_ok d668_l6_ok
private def d673 : DesubTree := (DG 1 0)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 4) d673 = true := rfl
private def d668_l4 : List DesubTree := d673 :: d668_l5
private theorem d668_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 4 d668_l4 = true := checkDesubChildren_cons_of d673_ok d668_l5_ok
private def d674 : DesubTree := (DG 1 0)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 3) d674 = true := rfl
private def d668_l3 : List DesubTree := d674 :: d668_l4
private theorem d668_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 3 d668_l3 = true := checkDesubChildren_cons_of d674_ok d668_l4_ok
private def d675 : DesubTree := (DG 1 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 2) d675 = true := rfl
private def d668_l2 : List DesubTree := d675 :: d668_l3
private theorem d668_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 2 d668_l2 = true := checkDesubChildren_cons_of d675_ok d668_l3_ok
private def d676 : DesubTree := (DG 1 0)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 1) d676 = true := rfl
private def d668_l1 : List DesubTree := d676 :: d668_l2
private theorem d668_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 1 d668_l1 = true := checkDesubChildren_cons_of d676_ok d668_l2_ok
private def d677 : DesubTree := (DG 1 0)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2).setS 2 0) d677 = true := rfl
private def d668_l0 : List DesubTree := d677 :: d668_l1
private theorem d668_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) 2 T 0 d668_l0 = true := checkDesubChildren_cons_of d677_ok d668_l1_ok
private def d668 : DesubTree := BS 2 d668_l0
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 2) d668 = true := checkDesubTree_branchS_of rfl d668_l0_ok
private def d667_l2 : List DesubTree := d668 :: d667_tl
private theorem d667_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) 1 F 2 d667_l2 = true := checkDesubChildren_cons_of d668_ok d667_tl_ok
private def d678 : DesubTree := (DG 0 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 1) d678 = true := rfl
private def d667_l1 : List DesubTree := d678 :: d667_l2
private theorem d667_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) 1 F 1 d667_l1 = true := checkDesubChildren_cons_of d678_ok d667_l2_ok
private def d679 : DesubTree := (DG 0 1)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8).setP 1 0) d679 = true := rfl
private def d667_l0 : List DesubTree := d679 :: d667_l1
private theorem d667_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) 1 F 0 d667_l0 = true := checkDesubChildren_cons_of d679_ok d667_l1_ok
private def d667 : DesubTree := BP 1 d667_l0
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) d667 = true := checkDesubTree_branchP_of rfl d667_l0_ok
private def d652_l8 : List DesubTree := d667 :: d652_l9
private theorem d652_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 8 d652_l8 = true := checkDesubChildren_cons_of d667_ok d652_l9_ok
private def d680 : DesubTree := (DG 1 1)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 7) d680 = true := rfl
private def d652_l7 : List DesubTree := d680 :: d652_l8
private theorem d652_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 7 d652_l7 = true := checkDesubChildren_cons_of d680_ok d652_l8_ok
private def d681 : DesubTree := (DG 1 1)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 6) d681 = true := rfl
private def d652_l6 : List DesubTree := d681 :: d652_l7
private theorem d652_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 6 d652_l6 = true := checkDesubChildren_cons_of d681_ok d652_l7_ok
private def d682 : DesubTree := (DG 1 1)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 5) d682 = true := rfl
private def d652_l5 : List DesubTree := d682 :: d652_l6
private theorem d652_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 5 d652_l5 = true := checkDesubChildren_cons_of d682_ok d652_l6_ok
private def d683 : DesubTree := (DG 1 1)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 4) d683 = true := rfl
private def d652_l4 : List DesubTree := d683 :: d652_l5
private theorem d652_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 4 d652_l4 = true := checkDesubChildren_cons_of d683_ok d652_l5_ok
private def d684 : DesubTree := (DG 1 1)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 3) d684 = true := rfl
private def d652_l3 : List DesubTree := d684 :: d652_l4
private theorem d652_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 3 d652_l3 = true := checkDesubChildren_cons_of d684_ok d652_l4_ok
private def d685 : DesubTree := (DG 1 1)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 2) d685 = true := rfl
private def d652_l2 : List DesubTree := d685 :: d652_l3
private theorem d652_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 2 d652_l2 = true := checkDesubChildren_cons_of d685_ok d652_l3_ok
private def d686 : DesubTree := (DG 1 1)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 1) d686 = true := rfl
private def d652_l1 : List DesubTree := d686 :: d652_l2
private theorem d652_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 1 d652_l1 = true := checkDesubChildren_cons_of d686_ok d652_l2_ok
private def d687 : DesubTree := (DG 1 1)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 0) d687 = true := rfl
private def d652_l0 : List DesubTree := d687 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 0 d652_l0 = true := checkDesubChildren_cons_of d687_ok d652_l1_ok
private def d652 : DesubTree := BS 0 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 2) d652 = true := checkDesubTree_branchS_of rfl d652_l0_ok
private def d651_l2 : List DesubTree := d652 :: d651_tl
private theorem d651_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 10) 2 F 2 d651_l2 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d688 : DesubTree := (DG 4 1)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 1) d688 = true := rfl
private def d651_l1 : List DesubTree := d688 :: d651_l2
private theorem d651_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 10) 2 F 1 d651_l1 = true := checkDesubChildren_cons_of d688_ok d651_l2_ok
private def d689 : DesubTree := (DG 4 1)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 10).setP 2 0) d689 = true := rfl
private def d651_l0 : List DesubTree := d689 :: d651_l1
private theorem d651_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 10) 2 F 0 d651_l0 = true := checkDesubChildren_cons_of d689_ok d651_l1_ok
private def d651 : DesubTree := BP 2 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 10) d651 = true := checkDesubTree_branchP_of rfl d651_l0_ok
private def d650_l10 : List DesubTree := d651 :: d650_tl
private theorem d650_l10_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 10 d650_l10 = true := checkDesubChildren_cons_of d651_ok d650_tl_ok
private def d690 : DesubTree := (DG 0 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 9) d690 = true := rfl
private def d650_l9 : List DesubTree := d690 :: d650_l10
private theorem d650_l9_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 9 d650_l9 = true := checkDesubChildren_cons_of d690_ok d650_l10_ok
private def d691_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 8) 2 F 3 d691_tl = true := rfl
private def d692_tl : List DesubTree := []
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 11 d692_tl = true := rfl
private def d693_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d693_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10) 1 F 3 d693_tl = true := rfl
private def d694_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d694_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 9 d694_tl = true := rfl
private def d695 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 8) d695 = true := rfl
private def d694_l8 : List DesubTree := d695 :: d694_tl
private theorem d694_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 8 d694_l8 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d696 : DesubTree := (DG 1 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 7) d696 = true := rfl
private def d694_l7 : List DesubTree := d696 :: d694_l8
private theorem d694_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 7 d694_l7 = true := checkDesubChildren_cons_of d696_ok d694_l8_ok
private def d697 : DesubTree := (DG 1 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 6) d697 = true := rfl
private def d694_l6 : List DesubTree := d697 :: d694_l7
private theorem d694_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 6 d694_l6 = true := checkDesubChildren_cons_of d697_ok d694_l7_ok
private def d698 : DesubTree := (DG 1 0)
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 5) d698 = true := rfl
private def d694_l5 : List DesubTree := d698 :: d694_l6
private theorem d694_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 5 d694_l5 = true := checkDesubChildren_cons_of d698_ok d694_l6_ok
private def d699 : DesubTree := (DG 1 0)
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 4) d699 = true := rfl
private def d694_l4 : List DesubTree := d699 :: d694_l5
private theorem d694_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 4 d694_l4 = true := checkDesubChildren_cons_of d699_ok d694_l5_ok
private def d700 : DesubTree := (DG 1 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 3) d700 = true := rfl
private def d694_l3 : List DesubTree := d700 :: d694_l4
private theorem d694_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 3 d694_l3 = true := checkDesubChildren_cons_of d700_ok d694_l4_ok
private def d701 : DesubTree := (DG 1 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 2) d701 = true := rfl
private def d694_l2 : List DesubTree := d701 :: d694_l3
private theorem d694_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 2 d694_l2 = true := checkDesubChildren_cons_of d701_ok d694_l3_ok
private def d702 : DesubTree := (DG 1 0)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 1) d702 = true := rfl
private def d694_l1 : List DesubTree := d702 :: d694_l2
private theorem d694_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 1 d694_l1 = true := checkDesubChildren_cons_of d702_ok d694_l2_ok
private def d703 : DesubTree := (DG 1 0)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2).setS 2 0) d703 = true := rfl
private def d694_l0 : List DesubTree := d703 :: d694_l1
private theorem d694_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) 2 T 0 d694_l0 = true := checkDesubChildren_cons_of d703_ok d694_l1_ok
private def d694 : DesubTree := BS 2 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 2) d694 = true := checkDesubTree_branchS_of rfl d694_l0_ok
private def d693_l2 : List DesubTree := d694 :: d693_tl
private theorem d693_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10) 1 F 2 d693_l2 = true := checkDesubChildren_cons_of d694_ok d693_tl_ok
private def d704 : DesubTree := (DG 0 1)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 1) d704 = true := rfl
private def d693_l1 : List DesubTree := d704 :: d693_l2
private theorem d693_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10) 1 F 1 d693_l1 = true := checkDesubChildren_cons_of d704_ok d693_l2_ok
private def d705 : DesubTree := (DG 0 1)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10).setP 1 0) d705 = true := rfl
private def d693_l0 : List DesubTree := d705 :: d693_l1
private theorem d693_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10) 1 F 0 d693_l0 = true := checkDesubChildren_cons_of d705_ok d693_l1_ok
private def d693 : DesubTree := BP 1 d693_l0
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 10) d693 = true := checkDesubTree_branchP_of rfl d693_l0_ok
private def d692_l10 : List DesubTree := d693 :: d692_tl
private theorem d692_l10_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 10 d692_l10 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d706 : DesubTree := (DG 1 1)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 9) d706 = true := rfl
private def d692_l9 : List DesubTree := d706 :: d692_l10
private theorem d692_l9_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 9 d692_l9 = true := checkDesubChildren_cons_of d706_ok d692_l10_ok
private def d707_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) 1 F 3 d707_tl = true := rfl
private def d708_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d708_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 9 d708_tl = true := rfl
private def d709 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 8) d709 = true := rfl
private def d708_l8 : List DesubTree := d709 :: d708_tl
private theorem d708_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 8 d708_l8 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d710 : DesubTree := (DG 1 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 7) d710 = true := rfl
private def d708_l7 : List DesubTree := d710 :: d708_l8
private theorem d708_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 7 d708_l7 = true := checkDesubChildren_cons_of d710_ok d708_l8_ok
private def d711 : DesubTree := (DG 1 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 6) d711 = true := rfl
private def d708_l6 : List DesubTree := d711 :: d708_l7
private theorem d708_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 6 d708_l6 = true := checkDesubChildren_cons_of d711_ok d708_l7_ok
private def d712 : DesubTree := (DG 1 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 5) d712 = true := rfl
private def d708_l5 : List DesubTree := d712 :: d708_l6
private theorem d708_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 5 d708_l5 = true := checkDesubChildren_cons_of d712_ok d708_l6_ok
private def d713 : DesubTree := (DG 1 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 4) d713 = true := rfl
private def d708_l4 : List DesubTree := d713 :: d708_l5
private theorem d708_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 4 d708_l4 = true := checkDesubChildren_cons_of d713_ok d708_l5_ok
private def d714 : DesubTree := (DG 1 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 3) d714 = true := rfl
private def d708_l3 : List DesubTree := d714 :: d708_l4
private theorem d708_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 3 d708_l3 = true := checkDesubChildren_cons_of d714_ok d708_l4_ok
private def d715 : DesubTree := (DG 1 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 2) d715 = true := rfl
private def d708_l2 : List DesubTree := d715 :: d708_l3
private theorem d708_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 2 d708_l2 = true := checkDesubChildren_cons_of d715_ok d708_l3_ok
private def d716 : DesubTree := (DG 1 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 1) d716 = true := rfl
private def d708_l1 : List DesubTree := d716 :: d708_l2
private theorem d708_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 1 d708_l1 = true := checkDesubChildren_cons_of d716_ok d708_l2_ok
private def d717 : DesubTree := (DG 1 0)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2).setS 2 0) d717 = true := rfl
private def d708_l0 : List DesubTree := d717 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) 2 T 0 d708_l0 = true := checkDesubChildren_cons_of d717_ok d708_l1_ok
private def d708 : DesubTree := BS 2 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 2) d708 = true := checkDesubTree_branchS_of rfl d708_l0_ok
private def d707_l2 : List DesubTree := d708 :: d707_tl
private theorem d707_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) 1 F 2 d707_l2 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d718 : DesubTree := (DG 0 1)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 1) d718 = true := rfl
private def d707_l1 : List DesubTree := d718 :: d707_l2
private theorem d707_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) 1 F 1 d707_l1 = true := checkDesubChildren_cons_of d718_ok d707_l2_ok
private def d719 : DesubTree := (DG 0 1)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8).setP 1 0) d719 = true := rfl
private def d707_l0 : List DesubTree := d719 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) 1 F 0 d707_l0 = true := checkDesubChildren_cons_of d719_ok d707_l1_ok
private def d707 : DesubTree := BP 1 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) d707 = true := checkDesubTree_branchP_of rfl d707_l0_ok
private def d692_l8 : List DesubTree := d707 :: d692_l9
private theorem d692_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 8 d692_l8 = true := checkDesubChildren_cons_of d707_ok d692_l9_ok
private def d720 : DesubTree := (DG 1 1)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 7) d720 = true := rfl
private def d692_l7 : List DesubTree := d720 :: d692_l8
private theorem d692_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 7 d692_l7 = true := checkDesubChildren_cons_of d720_ok d692_l8_ok
private def d721 : DesubTree := (DG 1 1)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 6) d721 = true := rfl
private def d692_l6 : List DesubTree := d721 :: d692_l7
private theorem d692_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 6 d692_l6 = true := checkDesubChildren_cons_of d721_ok d692_l7_ok
private def d722 : DesubTree := (DG 1 1)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 5) d722 = true := rfl
private def d692_l5 : List DesubTree := d722 :: d692_l6
private theorem d692_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 5 d692_l5 = true := checkDesubChildren_cons_of d722_ok d692_l6_ok
private def d723 : DesubTree := (DG 1 1)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 4) d723 = true := rfl
private def d692_l4 : List DesubTree := d723 :: d692_l5
private theorem d692_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 4 d692_l4 = true := checkDesubChildren_cons_of d723_ok d692_l5_ok
private def d724 : DesubTree := (DG 1 1)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 3) d724 = true := rfl
private def d692_l3 : List DesubTree := d724 :: d692_l4
private theorem d692_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 3 d692_l3 = true := checkDesubChildren_cons_of d724_ok d692_l4_ok
private def d725 : DesubTree := (DG 1 1)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 2) d725 = true := rfl
private def d692_l2 : List DesubTree := d725 :: d692_l3
private theorem d692_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 2 d692_l2 = true := checkDesubChildren_cons_of d725_ok d692_l3_ok
private def d726 : DesubTree := (DG 1 1)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 1) d726 = true := rfl
private def d692_l1 : List DesubTree := d726 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 1 d692_l1 = true := checkDesubChildren_cons_of d726_ok d692_l2_ok
private def d727 : DesubTree := (DG 1 1)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 0) d727 = true := rfl
private def d692_l0 : List DesubTree := d727 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 0 d692_l0 = true := checkDesubChildren_cons_of d727_ok d692_l1_ok
private def d692 : DesubTree := BS 0 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 2) d692 = true := checkDesubTree_branchS_of rfl d692_l0_ok
private def d691_l2 : List DesubTree := d692 :: d691_tl
private theorem d691_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 8) 2 F 2 d691_l2 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d728 : DesubTree := (DG 4 1)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 1) d728 = true := rfl
private def d691_l1 : List DesubTree := d728 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 8) 2 F 1 d691_l1 = true := checkDesubChildren_cons_of d728_ok d691_l2_ok
private def d729 : DesubTree := (DG 4 1)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 2).setS 1 8).setP 2 0) d729 = true := rfl
private def d691_l0 : List DesubTree := d729 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 8) 2 F 0 d691_l0 = true := checkDesubChildren_cons_of d729_ok d691_l1_ok
private def d691 : DesubTree := BP 2 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 8) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d650_l8 : List DesubTree := d691 :: d650_l9
private theorem d650_l8_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 8 d650_l8 = true := checkDesubChildren_cons_of d691_ok d650_l9_ok
private def d730 : DesubTree := (DG 0 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 7) d730 = true := rfl
private def d650_l7 : List DesubTree := d730 :: d650_l8
private theorem d650_l7_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 7 d650_l7 = true := checkDesubChildren_cons_of d730_ok d650_l8_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 6) d731 = true := rfl
private def d650_l6 : List DesubTree := d731 :: d650_l7
private theorem d650_l6_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 6 d650_l6 = true := checkDesubChildren_cons_of d731_ok d650_l7_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 5) d732 = true := rfl
private def d650_l5 : List DesubTree := d732 :: d650_l6
private theorem d650_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 5 d650_l5 = true := checkDesubChildren_cons_of d732_ok d650_l6_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 4) d733 = true := rfl
private def d650_l4 : List DesubTree := d733 :: d650_l5
private theorem d650_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 4 d650_l4 = true := checkDesubChildren_cons_of d733_ok d650_l5_ok
private def d734 : DesubTree := (DG 0 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 3) d734 = true := rfl
private def d650_l3 : List DesubTree := d734 :: d650_l4
private theorem d650_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 3 d650_l3 = true := checkDesubChildren_cons_of d734_ok d650_l4_ok
private def d735 : DesubTree := (DG 0 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 2) d735 = true := rfl
private def d650_l2 : List DesubTree := d735 :: d650_l3
private theorem d650_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 2 d650_l2 = true := checkDesubChildren_cons_of d735_ok d650_l3_ok
private def d736 : DesubTree := (DG 0 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 1) d736 = true := rfl
private def d650_l1 : List DesubTree := d736 :: d650_l2
private theorem d650_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 1 d650_l1 = true := checkDesubChildren_cons_of d736_ok d650_l2_ok
private def d737 : DesubTree := (DG 0 0)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 2).setS 1 0) d737 = true := rfl
private def d650_l0 : List DesubTree := d737 :: d650_l1
private theorem d650_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 2) 1 T 0 d650_l0 = true := checkDesubChildren_cons_of d737_ok d650_l1_ok
private def d650 : DesubTree := BS 1 d650_l0
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 2) d650 = true := checkDesubTree_branchS_of rfl d650_l0_ok
private def d373_l2 : List DesubTree := d650 :: d373_l3
private theorem d373_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 2 d373_l2 = true := checkDesubChildren_cons_of d650_ok d373_l3_ok
private def d738_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d738_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 6 d738_tl = true := rfl
private def d739_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d739_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 5) 2 F 2 d739_tl = true := rfl
private def d740_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d740_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 6 d740_tl = true := rfl
private def d741_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5) 1 F 2 d741_tl = true := rfl
private def d742_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d742_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) 2 T 4 d742_tl = true := rfl
private def d743 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1).setS 2 3) d743 = true := rfl
private def d742_l3 : List DesubTree := d743 :: d742_tl
private theorem d742_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) 2 T 3 d742_l3 = true := checkDesubChildren_cons_of d743_ok d742_tl_ok
private def d744 : DesubTree := (DG 1 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1).setS 2 2) d744 = true := rfl
private def d742_l2 : List DesubTree := d744 :: d742_l3
private theorem d742_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) 2 T 2 d742_l2 = true := checkDesubChildren_cons_of d744_ok d742_l3_ok
private def d745 : DesubTree := (DG 1 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1).setS 2 1) d745 = true := rfl
private def d742_l1 : List DesubTree := d745 :: d742_l2
private theorem d742_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) 2 T 1 d742_l1 = true := checkDesubChildren_cons_of d745_ok d742_l2_ok
private def d746 : DesubTree := (DG 1 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1).setS 2 0) d746 = true := rfl
private def d742_l0 : List DesubTree := d746 :: d742_l1
private theorem d742_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) 2 T 0 d742_l0 = true := checkDesubChildren_cons_of d746_ok d742_l1_ok
private def d742 : DesubTree := BS 2 d742_l0
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 1) d742 = true := checkDesubTree_branchS_of rfl d742_l0_ok
private def d741_l1 : List DesubTree := d742 :: d741_tl
private theorem d741_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5) 1 F 1 d741_l1 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d747 : DesubTree := (DG 0 1)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5).setP 1 0) d747 = true := rfl
private def d741_l0 : List DesubTree := d747 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5) 1 F 0 d741_l0 = true := checkDesubChildren_cons_of d747_ok d741_l1_ok
private def d741 : DesubTree := BP 1 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 5) d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private def d740_l5 : List DesubTree := d741 :: d740_tl
private theorem d740_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 5 d740_l5 = true := checkDesubChildren_cons_of d741_ok d740_tl_ok
private def d748 : DesubTree := (DG 1 1)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 4) d748 = true := rfl
private def d740_l4 : List DesubTree := d748 :: d740_l5
private theorem d740_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 4 d740_l4 = true := checkDesubChildren_cons_of d748_ok d740_l5_ok
private def d749_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) 1 F 2 d749_tl = true := rfl
private def d750_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d750_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) 2 T 4 d750_tl = true := rfl
private def d751 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1).setS 2 3) d751 = true := rfl
private def d750_l3 : List DesubTree := d751 :: d750_tl
private theorem d750_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) 2 T 3 d750_l3 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d752 : DesubTree := (DG 1 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1).setS 2 2) d752 = true := rfl
private def d750_l2 : List DesubTree := d752 :: d750_l3
private theorem d750_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) 2 T 2 d750_l2 = true := checkDesubChildren_cons_of d752_ok d750_l3_ok
private def d753 : DesubTree := (DG 1 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1).setS 2 1) d753 = true := rfl
private def d750_l1 : List DesubTree := d753 :: d750_l2
private theorem d750_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) 2 T 1 d750_l1 = true := checkDesubChildren_cons_of d753_ok d750_l2_ok
private def d754 : DesubTree := (DG 1 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1).setS 2 0) d754 = true := rfl
private def d750_l0 : List DesubTree := d754 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) 2 T 0 d750_l0 = true := checkDesubChildren_cons_of d754_ok d750_l1_ok
private def d750 : DesubTree := BS 2 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 1) d750 = true := checkDesubTree_branchS_of rfl d750_l0_ok
private def d749_l1 : List DesubTree := d750 :: d749_tl
private theorem d749_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) 1 F 1 d749_l1 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d755 : DesubTree := (DG 0 1)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3).setP 1 0) d755 = true := rfl
private def d749_l0 : List DesubTree := d755 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) 1 F 0 d749_l0 = true := checkDesubChildren_cons_of d755_ok d749_l1_ok
private def d749 : DesubTree := BP 1 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) d749 = true := checkDesubTree_branchP_of rfl d749_l0_ok
private def d740_l3 : List DesubTree := d749 :: d740_l4
private theorem d740_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 3 d740_l3 = true := checkDesubChildren_cons_of d749_ok d740_l4_ok
private def d756 : DesubTree := (DG 1 1)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 2) d756 = true := rfl
private def d740_l2 : List DesubTree := d756 :: d740_l3
private theorem d740_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 2 d740_l2 = true := checkDesubChildren_cons_of d756_ok d740_l3_ok
private def d757 : DesubTree := (DG 1 1)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 1) d757 = true := rfl
private def d740_l1 : List DesubTree := d757 :: d740_l2
private theorem d740_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 1 d740_l1 = true := checkDesubChildren_cons_of d757_ok d740_l2_ok
private def d758 : DesubTree := (DG 1 1)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 0) d758 = true := rfl
private def d740_l0 : List DesubTree := d758 :: d740_l1
private theorem d740_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 0 d740_l0 = true := checkDesubChildren_cons_of d758_ok d740_l1_ok
private def d740 : DesubTree := BS 0 d740_l0
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 1) d740 = true := checkDesubTree_branchS_of rfl d740_l0_ok
private def d739_l1 : List DesubTree := d740 :: d739_tl
private theorem d739_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 5) 2 F 1 d739_l1 = true := checkDesubChildren_cons_of d740_ok d739_tl_ok
private def d759 : DesubTree := (DG 4 1)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 5).setP 2 0) d759 = true := rfl
private def d739_l0 : List DesubTree := d759 :: d739_l1
private theorem d739_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 5) 2 F 0 d739_l0 = true := checkDesubChildren_cons_of d759_ok d739_l1_ok
private def d739 : DesubTree := BP 2 d739_l0
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 5) d739 = true := checkDesubTree_branchP_of rfl d739_l0_ok
private def d738_l5 : List DesubTree := d739 :: d738_tl
private theorem d738_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 5 d738_l5 = true := checkDesubChildren_cons_of d739_ok d738_tl_ok
private def d760 : DesubTree := (DG 0 0)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 4) d760 = true := rfl
private def d738_l4 : List DesubTree := d760 :: d738_l5
private theorem d738_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 4 d738_l4 = true := checkDesubChildren_cons_of d760_ok d738_l5_ok
private def d761_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 3) 2 F 2 d761_tl = true := rfl
private def d762_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d762_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 6 d762_tl = true := rfl
private def d763_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d763_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5) 1 F 2 d763_tl = true := rfl
private def d764_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d764_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) 2 T 4 d764_tl = true := rfl
private def d765 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1).setS 2 3) d765 = true := rfl
private def d764_l3 : List DesubTree := d765 :: d764_tl
private theorem d764_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) 2 T 3 d764_l3 = true := checkDesubChildren_cons_of d765_ok d764_tl_ok
private def d766 : DesubTree := (DG 1 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1).setS 2 2) d766 = true := rfl
private def d764_l2 : List DesubTree := d766 :: d764_l3
private theorem d764_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) 2 T 2 d764_l2 = true := checkDesubChildren_cons_of d766_ok d764_l3_ok
private def d767 : DesubTree := (DG 1 0)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1).setS 2 1) d767 = true := rfl
private def d764_l1 : List DesubTree := d767 :: d764_l2
private theorem d764_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) 2 T 1 d764_l1 = true := checkDesubChildren_cons_of d767_ok d764_l2_ok
private def d768 : DesubTree := (DG 1 0)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1).setS 2 0) d768 = true := rfl
private def d764_l0 : List DesubTree := d768 :: d764_l1
private theorem d764_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) 2 T 0 d764_l0 = true := checkDesubChildren_cons_of d768_ok d764_l1_ok
private def d764 : DesubTree := BS 2 d764_l0
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 1) d764 = true := checkDesubTree_branchS_of rfl d764_l0_ok
private def d763_l1 : List DesubTree := d764 :: d763_tl
private theorem d763_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5) 1 F 1 d763_l1 = true := checkDesubChildren_cons_of d764_ok d763_tl_ok
private def d769 : DesubTree := (DG 0 1)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5).setP 1 0) d769 = true := rfl
private def d763_l0 : List DesubTree := d769 :: d763_l1
private theorem d763_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5) 1 F 0 d763_l0 = true := checkDesubChildren_cons_of d769_ok d763_l1_ok
private def d763 : DesubTree := BP 1 d763_l0
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 5) d763 = true := checkDesubTree_branchP_of rfl d763_l0_ok
private def d762_l5 : List DesubTree := d763 :: d762_tl
private theorem d762_l5_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 5 d762_l5 = true := checkDesubChildren_cons_of d763_ok d762_tl_ok
private def d770 : DesubTree := (DG 1 1)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 4) d770 = true := rfl
private def d762_l4 : List DesubTree := d770 :: d762_l5
private theorem d762_l4_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 4 d762_l4 = true := checkDesubChildren_cons_of d770_ok d762_l5_ok
private def d771_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d771_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) 1 F 2 d771_tl = true := rfl
private def d772_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d772_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) 2 T 4 d772_tl = true := rfl
private def d773 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1).setS 2 3) d773 = true := rfl
private def d772_l3 : List DesubTree := d773 :: d772_tl
private theorem d772_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) 2 T 3 d772_l3 = true := checkDesubChildren_cons_of d773_ok d772_tl_ok
private def d774 : DesubTree := (DG 1 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1).setS 2 2) d774 = true := rfl
private def d772_l2 : List DesubTree := d774 :: d772_l3
private theorem d772_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) 2 T 2 d772_l2 = true := checkDesubChildren_cons_of d774_ok d772_l3_ok
private def d775 : DesubTree := (DG 1 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1).setS 2 1) d775 = true := rfl
private def d772_l1 : List DesubTree := d775 :: d772_l2
private theorem d772_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) 2 T 1 d772_l1 = true := checkDesubChildren_cons_of d775_ok d772_l2_ok
private def d776 : DesubTree := (DG 1 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_533 ((((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1).setS 2 0) d776 = true := rfl
private def d772_l0 : List DesubTree := d776 :: d772_l1
private theorem d772_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) 2 T 0 d772_l0 = true := checkDesubChildren_cons_of d776_ok d772_l1_ok
private def d772 : DesubTree := BS 2 d772_l0
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 1) d772 = true := checkDesubTree_branchS_of rfl d772_l0_ok
private def d771_l1 : List DesubTree := d772 :: d771_tl
private theorem d771_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) 1 F 1 d771_l1 = true := checkDesubChildren_cons_of d772_ok d771_tl_ok
private def d777 : DesubTree := (DG 0 1)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_533 (((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3).setP 1 0) d777 = true := rfl
private def d771_l0 : List DesubTree := d777 :: d771_l1
private theorem d771_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) 1 F 0 d771_l0 = true := checkDesubChildren_cons_of d777_ok d771_l1_ok
private def d771 : DesubTree := BP 1 d771_l0
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) d771 = true := checkDesubTree_branchP_of rfl d771_l0_ok
private def d762_l3 : List DesubTree := d771 :: d762_l4
private theorem d762_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 3 d762_l3 = true := checkDesubChildren_cons_of d771_ok d762_l4_ok
private def d778 : DesubTree := (DG 1 1)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 2) d778 = true := rfl
private def d762_l2 : List DesubTree := d778 :: d762_l3
private theorem d762_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 2 d762_l2 = true := checkDesubChildren_cons_of d778_ok d762_l3_ok
private def d779 : DesubTree := (DG 1 1)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 1) d779 = true := rfl
private def d762_l1 : List DesubTree := d779 :: d762_l2
private theorem d762_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 1 d762_l1 = true := checkDesubChildren_cons_of d779_ok d762_l2_ok
private def d780 : DesubTree := (DG 1 1)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 0) d780 = true := rfl
private def d762_l0 : List DesubTree := d780 :: d762_l1
private theorem d762_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 0 d762_l0 = true := checkDesubChildren_cons_of d780_ok d762_l1_ok
private def d762 : DesubTree := BS 0 d762_l0
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 1) d762 = true := checkDesubTree_branchS_of rfl d762_l0_ok
private def d761_l1 : List DesubTree := d762 :: d761_tl
private theorem d761_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 3) 2 F 1 d761_l1 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d781 : DesubTree := (DG 4 1)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 1).setS 1 3).setP 2 0) d781 = true := rfl
private def d761_l0 : List DesubTree := d781 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 3) 2 F 0 d761_l0 = true := checkDesubChildren_cons_of d781_ok d761_l1_ok
private def d761 : DesubTree := BP 2 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 3) d761 = true := checkDesubTree_branchP_of rfl d761_l0_ok
private def d738_l3 : List DesubTree := d761 :: d738_l4
private theorem d738_l3_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 3 d738_l3 = true := checkDesubChildren_cons_of d761_ok d738_l4_ok
private def d782 : DesubTree := (DG 0 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 2) d782 = true := rfl
private def d738_l2 : List DesubTree := d782 :: d738_l3
private theorem d738_l2_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 2 d738_l2 = true := checkDesubChildren_cons_of d782_ok d738_l3_ok
private def d783 : DesubTree := (DG 0 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 1) d783 = true := rfl
private def d738_l1 : List DesubTree := d783 :: d738_l2
private theorem d738_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 1 d738_l1 = true := checkDesubChildren_cons_of d783_ok d738_l2_ok
private def d784 : DesubTree := (DG 0 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 1).setS 1 0) d784 = true := rfl
private def d738_l0 : List DesubTree := d784 :: d738_l1
private theorem d738_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 1) 1 T 0 d738_l0 = true := checkDesubChildren_cons_of d784_ok d738_l1_ok
private def d738 : DesubTree := BS 1 d738_l0
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 1) d738 = true := checkDesubTree_branchS_of rfl d738_l0_ok
private def d373_l1 : List DesubTree := d738 :: d373_l2
private theorem d373_l1_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 1 d373_l1 = true := checkDesubChildren_cons_of d738_ok d373_l2_ok
private def d785_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 0) 1 T 1 d785_tl = true := rfl
private def d786_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 0).setS 1 0) 2 F 1 d786_tl = true := rfl
private def d787_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 0).setS 1 0).setP 2 0) 0 T 1 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(BS 2 [(BP 3 [(BS 3 [(DN (SW 0 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS1Tbl st_533 ((((A0.setP 0 0).setS 1 0).setP 2 0).setS 0 0) 1 F 0 d788_tl = true := rfl
private def d788 : DesubTree := BP 1 d788_tl
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_533 ((((A0.setP 0 0).setS 1 0).setP 2 0).setS 0 0) d788 = true := checkDesubTree_branchP_of rfl d788_tl_ok
private def d787_l0 : List DesubTree := d788 :: d787_tl
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (((A0.setP 0 0).setS 1 0).setP 2 0) 0 T 0 d787_l0 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d787 : DesubTree := BS 0 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_533 (((A0.setP 0 0).setS 1 0).setP 2 0) d787 = true := checkDesubTree_branchS_of rfl d787_l0_ok
private def d786_l0 : List DesubTree := d787 :: d786_tl
private theorem d786_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 ((A0.setP 0 0).setS 1 0) 2 F 0 d786_l0 = true := checkDesubChildren_cons_of d787_ok d786_tl_ok
private def d786 : DesubTree := BP 2 d786_l0
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_533 ((A0.setP 0 0).setS 1 0) d786 = true := checkDesubTree_branchP_of rfl d786_l0_ok
private def d785_l0 : List DesubTree := d786 :: d785_tl
private theorem d785_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 (A0.setP 0 0) 1 T 0 d785_l0 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d785 : DesubTree := BS 1 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_533 (A0.setP 0 0) d785 = true := checkDesubTree_branchS_of rfl d785_l0_ok
private def d373_l0 : List DesubTree := d785 :: d373_l1
private theorem d373_l0_ok : checkDesubChildren certSigmaS1Tbl st_533 A0 0 F 0 d373_l0 = true := checkDesubChildren_cons_of d785_ok d373_l1_ok
private def d373 : DesubTree := BP 0 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_533 A0 d373 = true := checkDesubTree_branchP_of rfl d373_l0_ok
private theorem st_533_ok : ∃ st mv, certSigmaS1Tbl.get 533 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_533) (mv := MD d373) rfl (checkSigmaMove_desub_of rfl d373_ok)

private def st_534 : SState := (SS [(SF [0,0] [[F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T]] [] [])] 7)
private def d789_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d789_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 8 d789_tl = true := rfl
private def d790 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 7) d790 = true := rfl
private def d789_l7 : List DesubTree := d790 :: d789_tl
private theorem d789_l7_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 7 d789_l7 = true := checkDesubChildren_cons_of d790_ok d789_tl_ok
private def d791_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 6) 1 T 2 d791_tl = true := rfl
private def d792_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 ((A0.setP 0 6).setS 1 1) 2 F 0 d792_tl = true := rfl
private def d792 : DesubTree := BP 2 d792_tl
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 6).setS 1 1) d792 = true := checkDesubTree_branchP_of rfl d792_tl_ok
private def d791_l1 : List DesubTree := d792 :: d791_tl
private theorem d791_l1_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 6) 1 T 1 d791_l1 = true := checkDesubChildren_cons_of d792_ok d791_tl_ok
private def d793 : DesubTree := (DG 1 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 6).setS 1 0) d793 = true := rfl
private def d791_l0 : List DesubTree := d793 :: d791_l1
private theorem d791_l0_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 6) 1 T 0 d791_l0 = true := checkDesubChildren_cons_of d793_ok d791_l1_ok
private def d791 : DesubTree := BS 1 d791_l0
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 6) d791 = true := checkDesubTree_branchS_of rfl d791_l0_ok
private def d789_l6 : List DesubTree := d791 :: d789_l7
private theorem d789_l6_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 6 d789_l6 = true := checkDesubChildren_cons_of d791_ok d789_l7_ok
private def d794 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 5) d794 = true := rfl
private def d789_l5 : List DesubTree := d794 :: d789_l6
private theorem d789_l5_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 5 d789_l5 = true := checkDesubChildren_cons_of d794_ok d789_l6_ok
private def d795 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 4) d795 = true := rfl
private def d789_l4 : List DesubTree := d795 :: d789_l5
private theorem d789_l4_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 4 d789_l4 = true := checkDesubChildren_cons_of d795_ok d789_l5_ok
private def d796_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d796_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 5 d796_tl = true := rfl
private def d797 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 3).setS 1 4) d797 = true := rfl
private def d796_l4 : List DesubTree := d797 :: d796_tl
private theorem d796_l4_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 4 d796_l4 = true := checkDesubChildren_cons_of d797_ok d796_tl_ok
private def d798 : DesubTree := (DG 1 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 3).setS 1 3) d798 = true := rfl
private def d796_l3 : List DesubTree := d798 :: d796_l4
private theorem d796_l3_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 3 d796_l3 = true := checkDesubChildren_cons_of d798_ok d796_l4_ok
private def d799 : DesubTree := (DG 1 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 3).setS 1 2) d799 = true := rfl
private def d796_l2 : List DesubTree := d799 :: d796_l3
private theorem d796_l2_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 2 d796_l2 = true := checkDesubChildren_cons_of d799_ok d796_l3_ok
private def d800 : DesubTree := (DG 1 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 3).setS 1 1) d800 = true := rfl
private def d796_l1 : List DesubTree := d800 :: d796_l2
private theorem d796_l1_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 1 d796_l1 = true := checkDesubChildren_cons_of d800_ok d796_l2_ok
private def d801 : DesubTree := (DG 1 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 3).setS 1 0) d801 = true := rfl
private def d796_l0 : List DesubTree := d801 :: d796_l1
private theorem d796_l0_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 3) 1 T 0 d796_l0 = true := checkDesubChildren_cons_of d801_ok d796_l1_ok
private def d796 : DesubTree := BS 1 d796_l0
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 3) d796 = true := checkDesubTree_branchS_of rfl d796_l0_ok
private def d789_l3 : List DesubTree := d796 :: d789_l4
private theorem d789_l3_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 3 d789_l3 = true := checkDesubChildren_cons_of d796_ok d789_l4_ok
private def d802_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d802_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 6 d802_tl = true := rfl
private def d803 : DesubTree := (DG 1 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 5) d803 = true := rfl
private def d802_l5 : List DesubTree := d803 :: d802_tl
private theorem d802_l5_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 5 d802_l5 = true := checkDesubChildren_cons_of d803_ok d802_tl_ok
private def d804 : DesubTree := (DG 1 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 4) d804 = true := rfl
private def d802_l4 : List DesubTree := d804 :: d802_l5
private theorem d802_l4_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 4 d802_l4 = true := checkDesubChildren_cons_of d804_ok d802_l5_ok
private def d805 : DesubTree := (DG 1 0)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 3) d805 = true := rfl
private def d802_l3 : List DesubTree := d805 :: d802_l4
private theorem d802_l3_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 3 d802_l3 = true := checkDesubChildren_cons_of d805_ok d802_l4_ok
private def d806 : DesubTree := (DG 1 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 2) d806 = true := rfl
private def d802_l2 : List DesubTree := d806 :: d802_l3
private theorem d802_l2_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 2 d802_l2 = true := checkDesubChildren_cons_of d806_ok d802_l3_ok
private def d807 : DesubTree := (DG 1 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 1) d807 = true := rfl
private def d802_l1 : List DesubTree := d807 :: d802_l2
private theorem d802_l1_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 1 d802_l1 = true := checkDesubChildren_cons_of d807_ok d802_l2_ok
private def d808 : DesubTree := (DG 1 0)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 2).setS 1 0) d808 = true := rfl
private def d802_l0 : List DesubTree := d808 :: d802_l1
private theorem d802_l0_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 2) 1 T 0 d802_l0 = true := checkDesubChildren_cons_of d808_ok d802_l1_ok
private def d802 : DesubTree := BS 1 d802_l0
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 2) d802 = true := checkDesubTree_branchS_of rfl d802_l0_ok
private def d789_l2 : List DesubTree := d802 :: d789_l3
private theorem d789_l2_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 2 d789_l2 = true := checkDesubChildren_cons_of d802_ok d789_l3_ok
private def d809_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d809_tl_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 1) 1 T 4 d809_tl = true := rfl
private def d810 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 1).setS 1 3) d810 = true := rfl
private def d809_l3 : List DesubTree := d810 :: d809_tl
private theorem d809_l3_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 1) 1 T 3 d809_l3 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DG 1 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 1).setS 1 2) d811 = true := rfl
private def d809_l2 : List DesubTree := d811 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 1) 1 T 2 d809_l2 = true := checkDesubChildren_cons_of d811_ok d809_l3_ok
private def d812 : DesubTree := (DG 1 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 1).setS 1 1) d812 = true := rfl
private def d809_l1 : List DesubTree := d812 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 1) 1 T 1 d809_l1 = true := checkDesubChildren_cons_of d812_ok d809_l2_ok
private def d813 : DesubTree := (DG 1 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_534 ((A0.setP 0 1).setS 1 0) d813 = true := rfl
private def d809_l0 : List DesubTree := d813 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS1Tbl st_534 (A0.setP 0 1) 1 T 0 d809_l0 = true := checkDesubChildren_cons_of d813_ok d809_l1_ok
private def d809 : DesubTree := BS 1 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 1) d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def d789_l1 : List DesubTree := d809 :: d789_l2
private theorem d789_l1_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 1 d789_l1 = true := checkDesubChildren_cons_of d809_ok d789_l2_ok
private def d814 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_534 (A0.setP 0 0) d814 = true := rfl
private def d789_l0 : List DesubTree := d814 :: d789_l1
private theorem d789_l0_ok : checkDesubChildren certSigmaS1Tbl st_534 A0 0 F 0 d789_l0 = true := checkDesubChildren_cons_of d814_ok d789_l1_ok
private def d789 : DesubTree := BP 0 d789_l0
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_534 A0 d789 = true := checkDesubTree_branchP_of rfl d789_l0_ok
private theorem st_534_ok : ∃ st mv, certSigmaS1Tbl.get 534 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_534) (mv := MD d789) rfl (checkSigmaMove_desub_of rfl d789_ok)

private def st_535 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 7)
private def d815_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d815_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 8 d815_tl = true := rfl
private def d816 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 7) d816 = true := rfl
private def d815_l7 : List DesubTree := d816 :: d815_tl
private theorem d815_l7_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 7 d815_l7 = true := checkDesubChildren_cons_of d816_ok d815_tl_ok
private def d817 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 6) d817 = true := rfl
private def d815_l6 : List DesubTree := d817 :: d815_l7
private theorem d815_l6_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 6 d815_l6 = true := checkDesubChildren_cons_of d817_ok d815_l7_ok
private def d818 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 5) d818 = true := rfl
private def d815_l5 : List DesubTree := d818 :: d815_l6
private theorem d815_l5_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 5 d815_l5 = true := checkDesubChildren_cons_of d818_ok d815_l6_ok
private def d819 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 4) d819 = true := rfl
private def d815_l4 : List DesubTree := d819 :: d815_l5
private theorem d815_l4_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 4 d815_l4 = true := checkDesubChildren_cons_of d819_ok d815_l5_ok
private def d820_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 5 d820_tl = true := rfl
private def d821 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 3).setS 1 4) d821 = true := rfl
private def d820_l4 : List DesubTree := d821 :: d820_tl
private theorem d820_l4_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 4 d820_l4 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DG 1 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 3).setS 1 3) d822 = true := rfl
private def d820_l3 : List DesubTree := d822 :: d820_l4
private theorem d820_l3_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 3 d820_l3 = true := checkDesubChildren_cons_of d822_ok d820_l4_ok
private def d823 : DesubTree := (DG 1 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 3).setS 1 2) d823 = true := rfl
private def d820_l2 : List DesubTree := d823 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 2 d820_l2 = true := checkDesubChildren_cons_of d823_ok d820_l3_ok
private def d824 : DesubTree := (DG 1 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 3).setS 1 1) d824 = true := rfl
private def d820_l1 : List DesubTree := d824 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 1 d820_l1 = true := checkDesubChildren_cons_of d824_ok d820_l2_ok
private def d825 : DesubTree := (DG 1 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 3).setS 1 0) d825 = true := rfl
private def d820_l0 : List DesubTree := d825 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 3) 1 T 0 d820_l0 = true := checkDesubChildren_cons_of d825_ok d820_l1_ok
private def d820 : DesubTree := BS 1 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 3) d820 = true := checkDesubTree_branchS_of rfl d820_l0_ok
private def d815_l3 : List DesubTree := d820 :: d815_l4
private theorem d815_l3_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 3 d815_l3 = true := checkDesubChildren_cons_of d820_ok d815_l4_ok
private def d826_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d826_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 6 d826_tl = true := rfl
private def d827 : DesubTree := (DG 1 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 5) d827 = true := rfl
private def d826_l5 : List DesubTree := d827 :: d826_tl
private theorem d826_l5_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 5 d826_l5 = true := checkDesubChildren_cons_of d827_ok d826_tl_ok
private def d828 : DesubTree := (DG 1 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 4) d828 = true := rfl
private def d826_l4 : List DesubTree := d828 :: d826_l5
private theorem d826_l4_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 4 d826_l4 = true := checkDesubChildren_cons_of d828_ok d826_l5_ok
private def d829 : DesubTree := (DG 1 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 3) d829 = true := rfl
private def d826_l3 : List DesubTree := d829 :: d826_l4
private theorem d826_l3_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 3 d826_l3 = true := checkDesubChildren_cons_of d829_ok d826_l4_ok
private def d830 : DesubTree := (DG 1 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 2) d830 = true := rfl
private def d826_l2 : List DesubTree := d830 :: d826_l3
private theorem d826_l2_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 2 d826_l2 = true := checkDesubChildren_cons_of d830_ok d826_l3_ok
private def d831 : DesubTree := (DG 1 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 1) d831 = true := rfl
private def d826_l1 : List DesubTree := d831 :: d826_l2
private theorem d826_l1_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 1 d826_l1 = true := checkDesubChildren_cons_of d831_ok d826_l2_ok
private def d832 : DesubTree := (DG 1 0)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 2).setS 1 0) d832 = true := rfl
private def d826_l0 : List DesubTree := d832 :: d826_l1
private theorem d826_l0_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 2) 1 T 0 d826_l0 = true := checkDesubChildren_cons_of d832_ok d826_l1_ok
private def d826 : DesubTree := BS 1 d826_l0
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 2) d826 = true := checkDesubTree_branchS_of rfl d826_l0_ok
private def d815_l2 : List DesubTree := d826 :: d815_l3
private theorem d815_l2_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 2 d815_l2 = true := checkDesubChildren_cons_of d826_ok d815_l3_ok
private def d833_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 1) 1 T 4 d833_tl = true := rfl
private def d834 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 1).setS 1 3) d834 = true := rfl
private def d833_l3 : List DesubTree := d834 :: d833_tl
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 1) 1 T 3 d833_l3 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DG 1 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 1).setS 1 2) d835 = true := rfl
private def d833_l2 : List DesubTree := d835 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 1) 1 T 2 d833_l2 = true := checkDesubChildren_cons_of d835_ok d833_l3_ok
private def d836 : DesubTree := (DG 1 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 1).setS 1 1) d836 = true := rfl
private def d833_l1 : List DesubTree := d836 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 1) 1 T 1 d833_l1 = true := checkDesubChildren_cons_of d836_ok d833_l2_ok
private def d837 : DesubTree := (DG 1 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 1).setS 1 0) d837 = true := rfl
private def d833_l0 : List DesubTree := d837 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 1) 1 T 0 d833_l0 = true := checkDesubChildren_cons_of d837_ok d833_l1_ok
private def d833 : DesubTree := BS 1 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 1) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d815_l1 : List DesubTree := d833 :: d815_l2
private theorem d815_l1_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 1 d815_l1 = true := checkDesubChildren_cons_of d833_ok d815_l2_ok
private def d838_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d838_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 0) 1 T 1 d838_tl = true := rfl
private def d839_tl : List DesubTree := [(BS 0 [(BP 1 [(BS 2 [(DN (SW 617 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d839_tl_ok : checkDesubChildren certSigmaS1Tbl st_535 ((A0.setP 0 0).setS 1 0) 2 F 0 d839_tl = true := rfl
private def d839 : DesubTree := BP 2 d839_tl
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_535 ((A0.setP 0 0).setS 1 0) d839 = true := checkDesubTree_branchP_of rfl d839_tl_ok
private def d838_l0 : List DesubTree := d839 :: d838_tl
private theorem d838_l0_ok : checkDesubChildren certSigmaS1Tbl st_535 (A0.setP 0 0) 1 T 0 d838_l0 = true := checkDesubChildren_cons_of d839_ok d838_tl_ok
private def d838 : DesubTree := BS 1 d838_l0
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_535 (A0.setP 0 0) d838 = true := checkDesubTree_branchS_of rfl d838_l0_ok
private def d815_l0 : List DesubTree := d838 :: d815_l1
private theorem d815_l0_ok : checkDesubChildren certSigmaS1Tbl st_535 A0 0 F 0 d815_l0 = true := checkDesubChildren_cons_of d838_ok d815_l1_ok
private def d815 : DesubTree := BP 0 d815_l0
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_535 A0 d815 = true := checkDesubTree_branchP_of rfl d815_l0_ok
private theorem st_535_ok : ∃ st mv, certSigmaS1Tbl.get 535 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_535) (mv := MD d815) rfl (checkSigmaMove_desub_of rfl d815_ok)

private def st_536 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 7)
private def d840_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d840_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 8 d840_tl = true := rfl
private def d841 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 7) d841 = true := rfl
private def d840_l7 : List DesubTree := d841 :: d840_tl
private theorem d840_l7_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 7 d840_l7 = true := checkDesubChildren_cons_of d841_ok d840_tl_ok
private def d842 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 6) d842 = true := rfl
private def d840_l6 : List DesubTree := d842 :: d840_l7
private theorem d840_l6_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 6 d840_l6 = true := checkDesubChildren_cons_of d842_ok d840_l7_ok
private def d843 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 5) d843 = true := rfl
private def d840_l5 : List DesubTree := d843 :: d840_l6
private theorem d840_l5_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 5 d840_l5 = true := checkDesubChildren_cons_of d843_ok d840_l6_ok
private def d844 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 4) d844 = true := rfl
private def d840_l4 : List DesubTree := d844 :: d840_l5
private theorem d840_l4_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 4 d840_l4 = true := checkDesubChildren_cons_of d844_ok d840_l5_ok
private def d845_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d845_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 5 d845_tl = true := rfl
private def d846 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 3).setS 1 4) d846 = true := rfl
private def d845_l4 : List DesubTree := d846 :: d845_tl
private theorem d845_l4_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 4 d845_l4 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d847 : DesubTree := (DG 1 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 3).setS 1 3) d847 = true := rfl
private def d845_l3 : List DesubTree := d847 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 3 d845_l3 = true := checkDesubChildren_cons_of d847_ok d845_l4_ok
private def d848 : DesubTree := (DG 1 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 3).setS 1 2) d848 = true := rfl
private def d845_l2 : List DesubTree := d848 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 2 d845_l2 = true := checkDesubChildren_cons_of d848_ok d845_l3_ok
private def d849 : DesubTree := (DG 1 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 3).setS 1 1) d849 = true := rfl
private def d845_l1 : List DesubTree := d849 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 1 d845_l1 = true := checkDesubChildren_cons_of d849_ok d845_l2_ok
private def d850 : DesubTree := (DG 1 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 3).setS 1 0) d850 = true := rfl
private def d845_l0 : List DesubTree := d850 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 3) 1 T 0 d845_l0 = true := checkDesubChildren_cons_of d850_ok d845_l1_ok
private def d845 : DesubTree := BS 1 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 3) d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private def d840_l3 : List DesubTree := d845 :: d840_l4
private theorem d840_l3_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 3 d840_l3 = true := checkDesubChildren_cons_of d845_ok d840_l4_ok
private def d851_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d851_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 6 d851_tl = true := rfl
private def d852 : DesubTree := (DG 1 0)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 5) d852 = true := rfl
private def d851_l5 : List DesubTree := d852 :: d851_tl
private theorem d851_l5_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 5 d851_l5 = true := checkDesubChildren_cons_of d852_ok d851_tl_ok
private def d853 : DesubTree := (DG 1 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 4) d853 = true := rfl
private def d851_l4 : List DesubTree := d853 :: d851_l5
private theorem d851_l4_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 4 d851_l4 = true := checkDesubChildren_cons_of d853_ok d851_l5_ok
private def d854 : DesubTree := (DG 1 0)
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 3) d854 = true := rfl
private def d851_l3 : List DesubTree := d854 :: d851_l4
private theorem d851_l3_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 3 d851_l3 = true := checkDesubChildren_cons_of d854_ok d851_l4_ok
private def d855 : DesubTree := (DG 1 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 2) d855 = true := rfl
private def d851_l2 : List DesubTree := d855 :: d851_l3
private theorem d851_l2_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 2 d851_l2 = true := checkDesubChildren_cons_of d855_ok d851_l3_ok
private def d856 : DesubTree := (DG 1 0)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 1) d856 = true := rfl
private def d851_l1 : List DesubTree := d856 :: d851_l2
private theorem d851_l1_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 1 d851_l1 = true := checkDesubChildren_cons_of d856_ok d851_l2_ok
private def d857 : DesubTree := (DG 1 0)
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 2).setS 1 0) d857 = true := rfl
private def d851_l0 : List DesubTree := d857 :: d851_l1
private theorem d851_l0_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 2) 1 T 0 d851_l0 = true := checkDesubChildren_cons_of d857_ok d851_l1_ok
private def d851 : DesubTree := BS 1 d851_l0
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 2) d851 = true := checkDesubTree_branchS_of rfl d851_l0_ok
private def d840_l2 : List DesubTree := d851 :: d840_l3
private theorem d840_l2_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 2 d840_l2 = true := checkDesubChildren_cons_of d851_ok d840_l3_ok
private def d858_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d858_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 1) 1 T 4 d858_tl = true := rfl
private def d859 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 1).setS 1 3) d859 = true := rfl
private def d858_l3 : List DesubTree := d859 :: d858_tl
private theorem d858_l3_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 1) 1 T 3 d858_l3 = true := checkDesubChildren_cons_of d859_ok d858_tl_ok
private def d860 : DesubTree := (DG 1 0)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 1).setS 1 2) d860 = true := rfl
private def d858_l2 : List DesubTree := d860 :: d858_l3
private theorem d858_l2_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 1) 1 T 2 d858_l2 = true := checkDesubChildren_cons_of d860_ok d858_l3_ok
private def d861 : DesubTree := (DG 1 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 1).setS 1 1) d861 = true := rfl
private def d858_l1 : List DesubTree := d861 :: d858_l2
private theorem d858_l1_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 1) 1 T 1 d858_l1 = true := checkDesubChildren_cons_of d861_ok d858_l2_ok
private def d862 : DesubTree := (DG 1 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 1).setS 1 0) d862 = true := rfl
private def d858_l0 : List DesubTree := d862 :: d858_l1
private theorem d858_l0_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 1) 1 T 0 d858_l0 = true := checkDesubChildren_cons_of d862_ok d858_l1_ok
private def d858 : DesubTree := BS 1 d858_l0
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 1) d858 = true := checkDesubTree_branchS_of rfl d858_l0_ok
private def d840_l1 : List DesubTree := d858 :: d840_l2
private theorem d840_l1_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 1 d840_l1 = true := checkDesubChildren_cons_of d858_ok d840_l2_ok
private def d863_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d863_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 0) 1 T 1 d863_tl = true := rfl
private def d864_tl : List DesubTree := [(BS 0 [(BP 1 [(BS 2 [(DN (SW 618 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d864_tl_ok : checkDesubChildren certSigmaS1Tbl st_536 ((A0.setP 0 0).setS 1 0) 2 F 0 d864_tl = true := rfl
private def d864 : DesubTree := BP 2 d864_tl
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_536 ((A0.setP 0 0).setS 1 0) d864 = true := checkDesubTree_branchP_of rfl d864_tl_ok
private def d863_l0 : List DesubTree := d864 :: d863_tl
private theorem d863_l0_ok : checkDesubChildren certSigmaS1Tbl st_536 (A0.setP 0 0) 1 T 0 d863_l0 = true := checkDesubChildren_cons_of d864_ok d863_tl_ok
private def d863 : DesubTree := BS 1 d863_l0
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_536 (A0.setP 0 0) d863 = true := checkDesubTree_branchS_of rfl d863_l0_ok
private def d840_l0 : List DesubTree := d863 :: d840_l1
private theorem d840_l0_ok : checkDesubChildren certSigmaS1Tbl st_536 A0 0 F 0 d840_l0 = true := checkDesubChildren_cons_of d863_ok d840_l1_ok
private def d840 : DesubTree := BP 0 d840_l0
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_536 A0 d840 = true := checkDesubTree_branchP_of rfl d840_l0_ok
private theorem st_536_ok : ∃ st mv, certSigmaS1Tbl.get 536 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_536) (mv := MD d840) rfl (checkSigmaMove_desub_of rfl d840_ok)

private def st_537 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 7)
private def d865_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d865_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 8 d865_tl = true := rfl
private def d866 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 7) d866 = true := rfl
private def d865_l7 : List DesubTree := d866 :: d865_tl
private theorem d865_l7_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 7 d865_l7 = true := checkDesubChildren_cons_of d866_ok d865_tl_ok
private def d867 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 6) d867 = true := rfl
private def d865_l6 : List DesubTree := d867 :: d865_l7
private theorem d865_l6_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 6 d865_l6 = true := checkDesubChildren_cons_of d867_ok d865_l7_ok
private def d868 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 5) d868 = true := rfl
private def d865_l5 : List DesubTree := d868 :: d865_l6
private theorem d865_l5_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 5 d865_l5 = true := checkDesubChildren_cons_of d868_ok d865_l6_ok
private def d869 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 4) d869 = true := rfl
private def d865_l4 : List DesubTree := d869 :: d865_l5
private theorem d865_l4_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 4 d865_l4 = true := checkDesubChildren_cons_of d869_ok d865_l5_ok
private def d870_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 5 d870_tl = true := rfl
private def d871 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 3).setS 1 4) d871 = true := rfl
private def d870_l4 : List DesubTree := d871 :: d870_tl
private theorem d870_l4_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 4 d870_l4 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d872 : DesubTree := (DG 1 0)
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 3).setS 1 3) d872 = true := rfl
private def d870_l3 : List DesubTree := d872 :: d870_l4
private theorem d870_l3_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 3 d870_l3 = true := checkDesubChildren_cons_of d872_ok d870_l4_ok
private def d873 : DesubTree := (DG 1 0)
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 3).setS 1 2) d873 = true := rfl
private def d870_l2 : List DesubTree := d873 :: d870_l3
private theorem d870_l2_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 2 d870_l2 = true := checkDesubChildren_cons_of d873_ok d870_l3_ok
private def d874 : DesubTree := (DG 1 0)
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 3).setS 1 1) d874 = true := rfl
private def d870_l1 : List DesubTree := d874 :: d870_l2
private theorem d870_l1_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 1 d870_l1 = true := checkDesubChildren_cons_of d874_ok d870_l2_ok
private def d875 : DesubTree := (DG 1 0)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 3).setS 1 0) d875 = true := rfl
private def d870_l0 : List DesubTree := d875 :: d870_l1
private theorem d870_l0_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 3) 1 T 0 d870_l0 = true := checkDesubChildren_cons_of d875_ok d870_l1_ok
private def d870 : DesubTree := BS 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 3) d870 = true := checkDesubTree_branchS_of rfl d870_l0_ok
private def d865_l3 : List DesubTree := d870 :: d865_l4
private theorem d865_l3_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 3 d865_l3 = true := checkDesubChildren_cons_of d870_ok d865_l4_ok
private def d876_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d876_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 6 d876_tl = true := rfl
private def d877 : DesubTree := (DG 1 0)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 5) d877 = true := rfl
private def d876_l5 : List DesubTree := d877 :: d876_tl
private theorem d876_l5_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 5 d876_l5 = true := checkDesubChildren_cons_of d877_ok d876_tl_ok
private def d878 : DesubTree := (DG 1 0)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 4) d878 = true := rfl
private def d876_l4 : List DesubTree := d878 :: d876_l5
private theorem d876_l4_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 4 d876_l4 = true := checkDesubChildren_cons_of d878_ok d876_l5_ok
private def d879 : DesubTree := (DG 1 0)
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 3) d879 = true := rfl
private def d876_l3 : List DesubTree := d879 :: d876_l4
private theorem d876_l3_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 3 d876_l3 = true := checkDesubChildren_cons_of d879_ok d876_l4_ok
private def d880 : DesubTree := (DG 1 0)
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 2) d880 = true := rfl
private def d876_l2 : List DesubTree := d880 :: d876_l3
private theorem d876_l2_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 2 d876_l2 = true := checkDesubChildren_cons_of d880_ok d876_l3_ok
private def d881 : DesubTree := (DG 1 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 1) d881 = true := rfl
private def d876_l1 : List DesubTree := d881 :: d876_l2
private theorem d876_l1_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 1 d876_l1 = true := checkDesubChildren_cons_of d881_ok d876_l2_ok
private def d882 : DesubTree := (DG 1 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 2).setS 1 0) d882 = true := rfl
private def d876_l0 : List DesubTree := d882 :: d876_l1
private theorem d876_l0_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 2) 1 T 0 d876_l0 = true := checkDesubChildren_cons_of d882_ok d876_l1_ok
private def d876 : DesubTree := BS 1 d876_l0
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 2) d876 = true := checkDesubTree_branchS_of rfl d876_l0_ok
private def d865_l2 : List DesubTree := d876 :: d865_l3
private theorem d865_l2_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 2 d865_l2 = true := checkDesubChildren_cons_of d876_ok d865_l3_ok
private def d883_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d883_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 1) 1 T 4 d883_tl = true := rfl
private def d884 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 1).setS 1 3) d884 = true := rfl
private def d883_l3 : List DesubTree := d884 :: d883_tl
private theorem d883_l3_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 1) 1 T 3 d883_l3 = true := checkDesubChildren_cons_of d884_ok d883_tl_ok
private def d885 : DesubTree := (DG 1 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 1).setS 1 2) d885 = true := rfl
private def d883_l2 : List DesubTree := d885 :: d883_l3
private theorem d883_l2_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 1) 1 T 2 d883_l2 = true := checkDesubChildren_cons_of d885_ok d883_l3_ok
private def d886 : DesubTree := (DG 1 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 1).setS 1 1) d886 = true := rfl
private def d883_l1 : List DesubTree := d886 :: d883_l2
private theorem d883_l1_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 1) 1 T 1 d883_l1 = true := checkDesubChildren_cons_of d886_ok d883_l2_ok
private def d887 : DesubTree := (DG 1 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 1).setS 1 0) d887 = true := rfl
private def d883_l0 : List DesubTree := d887 :: d883_l1
private theorem d883_l0_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 1) 1 T 0 d883_l0 = true := checkDesubChildren_cons_of d887_ok d883_l1_ok
private def d883 : DesubTree := BS 1 d883_l0
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 1) d883 = true := checkDesubTree_branchS_of rfl d883_l0_ok
private def d865_l1 : List DesubTree := d883 :: d865_l2
private theorem d865_l1_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 1 d865_l1 = true := checkDesubChildren_cons_of d883_ok d865_l2_ok
private def d888_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d888_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 0) 1 T 1 d888_tl = true := rfl
private def d889_tl : List DesubTree := [(BS 0 [(BP 1 [(BS 2 [(DN (SW 619 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d889_tl_ok : checkDesubChildren certSigmaS1Tbl st_537 ((A0.setP 0 0).setS 1 0) 2 F 0 d889_tl = true := rfl
private def d889 : DesubTree := BP 2 d889_tl
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_537 ((A0.setP 0 0).setS 1 0) d889 = true := checkDesubTree_branchP_of rfl d889_tl_ok
private def d888_l0 : List DesubTree := d889 :: d888_tl
private theorem d888_l0_ok : checkDesubChildren certSigmaS1Tbl st_537 (A0.setP 0 0) 1 T 0 d888_l0 = true := checkDesubChildren_cons_of d889_ok d888_tl_ok
private def d888 : DesubTree := BS 1 d888_l0
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_537 (A0.setP 0 0) d888 = true := checkDesubTree_branchS_of rfl d888_l0_ok
private def d865_l0 : List DesubTree := d888 :: d865_l1
private theorem d865_l0_ok : checkDesubChildren certSigmaS1Tbl st_537 A0 0 F 0 d865_l0 = true := checkDesubChildren_cons_of d888_ok d865_l1_ok
private def d865 : DesubTree := BP 0 d865_l0
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_537 A0 d865 = true := checkDesubTree_branchP_of rfl d865_l0_ok
private theorem st_537_ok : ∃ st mv, certSigmaS1Tbl.get 537 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_537) (mv := MD d865) rfl (checkSigmaMove_desub_of rfl d865_ok)

private def st_538 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F]] [] [])] 7)
private def d890_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d890_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 8 d890_tl = true := rfl
private def d891_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d891_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 7) 1 T 3 d891_tl = true := rfl
private def d892_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d892_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 ((A0.setP 0 7).setS 1 2) 2 F 0 d892_tl = true := rfl
private def d892 : DesubTree := BP 2 d892_tl
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 7).setS 1 2) d892 = true := checkDesubTree_branchP_of rfl d892_tl_ok
private def d891_l2 : List DesubTree := d892 :: d891_tl
private theorem d891_l2_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 7) 1 T 2 d891_l2 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d893 : DesubTree := (DG 1 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 7).setS 1 1) d893 = true := rfl
private def d891_l1 : List DesubTree := d893 :: d891_l2
private theorem d891_l1_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 7) 1 T 1 d891_l1 = true := checkDesubChildren_cons_of d893_ok d891_l2_ok
private def d894 : DesubTree := (DG 1 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 7).setS 1 0) d894 = true := rfl
private def d891_l0 : List DesubTree := d894 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 7) 1 T 0 d891_l0 = true := checkDesubChildren_cons_of d894_ok d891_l1_ok
private def d891 : DesubTree := BS 1 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 7) d891 = true := checkDesubTree_branchS_of rfl d891_l0_ok
private def d890_l7 : List DesubTree := d891 :: d890_tl
private theorem d890_l7_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 7 d890_l7 = true := checkDesubChildren_cons_of d891_ok d890_tl_ok
private def d895 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 6) d895 = true := rfl
private def d890_l6 : List DesubTree := d895 :: d890_l7
private theorem d890_l6_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 6 d890_l6 = true := checkDesubChildren_cons_of d895_ok d890_l7_ok
private def d896 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 5) d896 = true := rfl
private def d890_l5 : List DesubTree := d896 :: d890_l6
private theorem d890_l5_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 5 d890_l5 = true := checkDesubChildren_cons_of d896_ok d890_l6_ok
private def d897 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 4) d897 = true := rfl
private def d890_l4 : List DesubTree := d897 :: d890_l5
private theorem d890_l4_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 4 d890_l4 = true := checkDesubChildren_cons_of d897_ok d890_l5_ok
private def d898_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d898_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 5 d898_tl = true := rfl
private def d899 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 3).setS 1 4) d899 = true := rfl
private def d898_l4 : List DesubTree := d899 :: d898_tl
private theorem d898_l4_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 4 d898_l4 = true := checkDesubChildren_cons_of d899_ok d898_tl_ok
private def d900 : DesubTree := (DG 1 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 3).setS 1 3) d900 = true := rfl
private def d898_l3 : List DesubTree := d900 :: d898_l4
private theorem d898_l3_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 3 d898_l3 = true := checkDesubChildren_cons_of d900_ok d898_l4_ok
private def d901 : DesubTree := (DG 1 0)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 3).setS 1 2) d901 = true := rfl
private def d898_l2 : List DesubTree := d901 :: d898_l3
private theorem d898_l2_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 2 d898_l2 = true := checkDesubChildren_cons_of d901_ok d898_l3_ok
private def d902 : DesubTree := (DG 1 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 3).setS 1 1) d902 = true := rfl
private def d898_l1 : List DesubTree := d902 :: d898_l2
private theorem d898_l1_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 1 d898_l1 = true := checkDesubChildren_cons_of d902_ok d898_l2_ok
private def d903 : DesubTree := (DG 1 0)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 3).setS 1 0) d903 = true := rfl
private def d898_l0 : List DesubTree := d903 :: d898_l1
private theorem d898_l0_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 3) 1 T 0 d898_l0 = true := checkDesubChildren_cons_of d903_ok d898_l1_ok
private def d898 : DesubTree := BS 1 d898_l0
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 3) d898 = true := checkDesubTree_branchS_of rfl d898_l0_ok
private def d890_l3 : List DesubTree := d898 :: d890_l4
private theorem d890_l3_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 3 d890_l3 = true := checkDesubChildren_cons_of d898_ok d890_l4_ok
private def d904_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d904_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 6 d904_tl = true := rfl
private def d905 : DesubTree := (DG 1 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 5) d905 = true := rfl
private def d904_l5 : List DesubTree := d905 :: d904_tl
private theorem d904_l5_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 5 d904_l5 = true := checkDesubChildren_cons_of d905_ok d904_tl_ok
private def d906 : DesubTree := (DG 1 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 4) d906 = true := rfl
private def d904_l4 : List DesubTree := d906 :: d904_l5
private theorem d904_l4_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 4 d904_l4 = true := checkDesubChildren_cons_of d906_ok d904_l5_ok
private def d907 : DesubTree := (DG 1 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 3) d907 = true := rfl
private def d904_l3 : List DesubTree := d907 :: d904_l4
private theorem d904_l3_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 3 d904_l3 = true := checkDesubChildren_cons_of d907_ok d904_l4_ok
private def d908 : DesubTree := (DG 1 0)
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 2) d908 = true := rfl
private def d904_l2 : List DesubTree := d908 :: d904_l3
private theorem d904_l2_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 2 d904_l2 = true := checkDesubChildren_cons_of d908_ok d904_l3_ok
private def d909 : DesubTree := (DG 1 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 1) d909 = true := rfl
private def d904_l1 : List DesubTree := d909 :: d904_l2
private theorem d904_l1_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 1 d904_l1 = true := checkDesubChildren_cons_of d909_ok d904_l2_ok
private def d910 : DesubTree := (DG 1 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 2).setS 1 0) d910 = true := rfl
private def d904_l0 : List DesubTree := d910 :: d904_l1
private theorem d904_l0_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 2) 1 T 0 d904_l0 = true := checkDesubChildren_cons_of d910_ok d904_l1_ok
private def d904 : DesubTree := BS 1 d904_l0
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 2) d904 = true := checkDesubTree_branchS_of rfl d904_l0_ok
private def d890_l2 : List DesubTree := d904 :: d890_l3
private theorem d890_l2_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 2 d890_l2 = true := checkDesubChildren_cons_of d904_ok d890_l3_ok
private def d911_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d911_tl_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 1) 1 T 4 d911_tl = true := rfl
private def d912 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 1).setS 1 3) d912 = true := rfl
private def d911_l3 : List DesubTree := d912 :: d911_tl
private theorem d911_l3_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 1) 1 T 3 d911_l3 = true := checkDesubChildren_cons_of d912_ok d911_tl_ok
private def d913 : DesubTree := (DG 1 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 1).setS 1 2) d913 = true := rfl
private def d911_l2 : List DesubTree := d913 :: d911_l3
private theorem d911_l2_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 1) 1 T 2 d911_l2 = true := checkDesubChildren_cons_of d913_ok d911_l3_ok
private def d914 : DesubTree := (DG 1 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 1).setS 1 1) d914 = true := rfl
private def d911_l1 : List DesubTree := d914 :: d911_l2
private theorem d911_l1_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 1) 1 T 1 d911_l1 = true := checkDesubChildren_cons_of d914_ok d911_l2_ok
private def d915 : DesubTree := (DG 1 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_538 ((A0.setP 0 1).setS 1 0) d915 = true := rfl
private def d911_l0 : List DesubTree := d915 :: d911_l1
private theorem d911_l0_ok : checkDesubChildren certSigmaS1Tbl st_538 (A0.setP 0 1) 1 T 0 d911_l0 = true := checkDesubChildren_cons_of d915_ok d911_l1_ok
private def d911 : DesubTree := BS 1 d911_l0
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 1) d911 = true := checkDesubTree_branchS_of rfl d911_l0_ok
private def d890_l1 : List DesubTree := d911 :: d890_l2
private theorem d890_l1_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 1 d890_l1 = true := checkDesubChildren_cons_of d911_ok d890_l2_ok
private def d916 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_538 (A0.setP 0 0) d916 = true := rfl
private def d890_l0 : List DesubTree := d916 :: d890_l1
private theorem d890_l0_ok : checkDesubChildren certSigmaS1Tbl st_538 A0 0 F 0 d890_l0 = true := checkDesubChildren_cons_of d916_ok d890_l1_ok
private def d890 : DesubTree := BP 0 d890_l0
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_538 A0 d890 = true := checkDesubTree_branchP_of rfl d890_l0_ok
private theorem st_538_ok : ∃ st mv, certSigmaS1Tbl.get 538 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_538) (mv := MD d890) rfl (checkSigmaMove_desub_of rfl d890_ok)

private def st_539 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 7)
private def d917_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d917_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 8 d917_tl = true := rfl
private def d918 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 7) d918 = true := rfl
private def d917_l7 : List DesubTree := d918 :: d917_tl
private theorem d917_l7_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 7 d917_l7 = true := checkDesubChildren_cons_of d918_ok d917_tl_ok
private def d919 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 6) d919 = true := rfl
private def d917_l6 : List DesubTree := d919 :: d917_l7
private theorem d917_l6_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 6 d917_l6 = true := checkDesubChildren_cons_of d919_ok d917_l7_ok
private def d920 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 5) d920 = true := rfl
private def d917_l5 : List DesubTree := d920 :: d917_l6
private theorem d917_l5_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 5 d917_l5 = true := checkDesubChildren_cons_of d920_ok d917_l6_ok
private def d921 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 4) d921 = true := rfl
private def d917_l4 : List DesubTree := d921 :: d917_l5
private theorem d917_l4_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 4 d917_l4 = true := checkDesubChildren_cons_of d921_ok d917_l5_ok
private def d922_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d922_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 5 d922_tl = true := rfl
private def d923 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 3).setS 1 4) d923 = true := rfl
private def d922_l4 : List DesubTree := d923 :: d922_tl
private theorem d922_l4_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 4 d922_l4 = true := checkDesubChildren_cons_of d923_ok d922_tl_ok
private def d924 : DesubTree := (DG 1 0)
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 3).setS 1 3) d924 = true := rfl
private def d922_l3 : List DesubTree := d924 :: d922_l4
private theorem d922_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 3 d922_l3 = true := checkDesubChildren_cons_of d924_ok d922_l4_ok
private def d925 : DesubTree := (DG 1 0)
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 3).setS 1 2) d925 = true := rfl
private def d922_l2 : List DesubTree := d925 :: d922_l3
private theorem d922_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 2 d922_l2 = true := checkDesubChildren_cons_of d925_ok d922_l3_ok
private def d926 : DesubTree := (DG 1 0)
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 3).setS 1 1) d926 = true := rfl
private def d922_l1 : List DesubTree := d926 :: d922_l2
private theorem d922_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 1 d922_l1 = true := checkDesubChildren_cons_of d926_ok d922_l2_ok
private def d927 : DesubTree := (DG 1 0)
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 3).setS 1 0) d927 = true := rfl
private def d922_l0 : List DesubTree := d927 :: d922_l1
private theorem d922_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 3) 1 T 0 d922_l0 = true := checkDesubChildren_cons_of d927_ok d922_l1_ok
private def d922 : DesubTree := BS 1 d922_l0
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 3) d922 = true := checkDesubTree_branchS_of rfl d922_l0_ok
private def d917_l3 : List DesubTree := d922 :: d917_l4
private theorem d917_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 3 d917_l3 = true := checkDesubChildren_cons_of d922_ok d917_l4_ok
private def d928_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d928_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 6 d928_tl = true := rfl
private def d929 : DesubTree := (DG 1 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 5) d929 = true := rfl
private def d928_l5 : List DesubTree := d929 :: d928_tl
private theorem d928_l5_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 5 d928_l5 = true := checkDesubChildren_cons_of d929_ok d928_tl_ok
private def d930 : DesubTree := (DG 1 0)
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 4) d930 = true := rfl
private def d928_l4 : List DesubTree := d930 :: d928_l5
private theorem d928_l4_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 4 d928_l4 = true := checkDesubChildren_cons_of d930_ok d928_l5_ok
private def d931 : DesubTree := (DG 1 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 3) d931 = true := rfl
private def d928_l3 : List DesubTree := d931 :: d928_l4
private theorem d928_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 3 d928_l3 = true := checkDesubChildren_cons_of d931_ok d928_l4_ok
private def d932 : DesubTree := (DG 1 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 2) d932 = true := rfl
private def d928_l2 : List DesubTree := d932 :: d928_l3
private theorem d928_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 2 d928_l2 = true := checkDesubChildren_cons_of d932_ok d928_l3_ok
private def d933 : DesubTree := (DG 1 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 1) d933 = true := rfl
private def d928_l1 : List DesubTree := d933 :: d928_l2
private theorem d928_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 1 d928_l1 = true := checkDesubChildren_cons_of d933_ok d928_l2_ok
private def d934 : DesubTree := (DG 1 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 2).setS 1 0) d934 = true := rfl
private def d928_l0 : List DesubTree := d934 :: d928_l1
private theorem d928_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 2) 1 T 0 d928_l0 = true := checkDesubChildren_cons_of d934_ok d928_l1_ok
private def d928 : DesubTree := BS 1 d928_l0
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 2) d928 = true := checkDesubTree_branchS_of rfl d928_l0_ok
private def d917_l2 : List DesubTree := d928 :: d917_l3
private theorem d917_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 2 d917_l2 = true := checkDesubChildren_cons_of d928_ok d917_l3_ok
private def d935_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d935_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 6 d935_tl = true := rfl
private def d936_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d936_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 5) 2 F 2 d936_tl = true := rfl
private def d937_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d937_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 4 d937_tl = true := rfl
private def d938 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) d938 = true := rfl
private def d937_l3 : List DesubTree := d938 :: d937_tl
private theorem d937_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 3 d937_l3 = true := checkDesubChildren_cons_of d938_ok d937_tl_ok
private def d939 : DesubTree := (DG 0 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 2) d939 = true := rfl
private def d937_l2 : List DesubTree := d939 :: d937_l3
private theorem d937_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 2 d937_l2 = true := checkDesubChildren_cons_of d939_ok d937_l3_ok
private def d940 : DesubTree := (DG 0 0)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 1) d940 = true := rfl
private def d937_l1 : List DesubTree := d940 :: d937_l2
private theorem d937_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 1 d937_l1 = true := checkDesubChildren_cons_of d940_ok d937_l2_ok
private def d941 : DesubTree := (DG 0 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 0) d941 = true := rfl
private def d937_l0 : List DesubTree := d941 :: d937_l1
private theorem d937_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 0 d937_l0 = true := checkDesubChildren_cons_of d941_ok d937_l1_ok
private def d937 : DesubTree := BS 0 d937_l0
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 1) d937 = true := checkDesubTree_branchS_of rfl d937_l0_ok
private def d936_l1 : List DesubTree := d937 :: d936_tl
private theorem d936_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 5) 2 F 1 d936_l1 = true := checkDesubChildren_cons_of d937_ok d936_tl_ok
private def d942 : DesubTree := (DG 5 1)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 5).setP 2 0) d942 = true := rfl
private def d936_l0 : List DesubTree := d942 :: d936_l1
private theorem d936_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 5) 2 F 0 d936_l0 = true := checkDesubChildren_cons_of d942_ok d936_l1_ok
private def d936 : DesubTree := BP 2 d936_l0
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 5) d936 = true := checkDesubTree_branchP_of rfl d936_l0_ok
private def d935_l5 : List DesubTree := d936 :: d935_tl
private theorem d935_l5_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 5 d935_l5 = true := checkDesubChildren_cons_of d936_ok d935_tl_ok
private def d943 : DesubTree := (DG 1 0)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 4) d943 = true := rfl
private def d935_l4 : List DesubTree := d943 :: d935_l5
private theorem d935_l4_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 4 d935_l4 = true := checkDesubChildren_cons_of d943_ok d935_l5_ok
private def d944_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d944_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 3) 2 F 2 d944_tl = true := rfl
private def d945_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d945_tl_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 4 d945_tl = true := rfl
private def d946 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d946_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) d946 = true := rfl
private def d945_l3 : List DesubTree := d946 :: d945_tl
private theorem d945_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 3 d945_l3 = true := checkDesubChildren_cons_of d946_ok d945_tl_ok
private def d947 : DesubTree := (DG 0 0)
private theorem d947_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 2) d947 = true := rfl
private def d945_l2 : List DesubTree := d947 :: d945_l3
private theorem d945_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 2 d945_l2 = true := checkDesubChildren_cons_of d947_ok d945_l3_ok
private def d948 : DesubTree := (DG 0 0)
private theorem d948_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 1) d948 = true := rfl
private def d945_l1 : List DesubTree := d948 :: d945_l2
private theorem d945_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 1 d945_l1 = true := checkDesubChildren_cons_of d948_ok d945_l2_ok
private def d949 : DesubTree := (DG 0 0)
private theorem d949_ok : checkDesubTree certSigmaS1Tbl st_539 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 0) d949 = true := rfl
private def d945_l0 : List DesubTree := d949 :: d945_l1
private theorem d945_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 0 d945_l0 = true := checkDesubChildren_cons_of d949_ok d945_l1_ok
private def d945 : DesubTree := BS 0 d945_l0
private theorem d945_ok : checkDesubTree certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 1) d945 = true := checkDesubTree_branchS_of rfl d945_l0_ok
private def d944_l1 : List DesubTree := d945 :: d944_tl
private theorem d944_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 3) 2 F 1 d944_l1 = true := checkDesubChildren_cons_of d945_ok d944_tl_ok
private def d950 : DesubTree := (DG 5 1)
private theorem d950_ok : checkDesubTree certSigmaS1Tbl st_539 (((A0.setP 0 1).setS 1 3).setP 2 0) d950 = true := rfl
private def d944_l0 : List DesubTree := d950 :: d944_l1
private theorem d944_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 3) 2 F 0 d944_l0 = true := checkDesubChildren_cons_of d950_ok d944_l1_ok
private def d944 : DesubTree := BP 2 d944_l0
private theorem d944_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 3) d944 = true := checkDesubTree_branchP_of rfl d944_l0_ok
private def d935_l3 : List DesubTree := d944 :: d935_l4
private theorem d935_l3_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 3 d935_l3 = true := checkDesubChildren_cons_of d944_ok d935_l4_ok
private def d951 : DesubTree := (DG 1 0)
private theorem d951_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 2) d951 = true := rfl
private def d935_l2 : List DesubTree := d951 :: d935_l3
private theorem d935_l2_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 2 d935_l2 = true := checkDesubChildren_cons_of d951_ok d935_l3_ok
private def d952 : DesubTree := (DG 1 0)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 1) d952 = true := rfl
private def d935_l1 : List DesubTree := d952 :: d935_l2
private theorem d935_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 1 d935_l1 = true := checkDesubChildren_cons_of d952_ok d935_l2_ok
private def d953 : DesubTree := (DG 1 0)
private theorem d953_ok : checkDesubTree certSigmaS1Tbl st_539 ((A0.setP 0 1).setS 1 0) d953 = true := rfl
private def d935_l0 : List DesubTree := d953 :: d935_l1
private theorem d935_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 (A0.setP 0 1) 1 T 0 d935_l0 = true := checkDesubChildren_cons_of d953_ok d935_l1_ok
private def d935 : DesubTree := BS 1 d935_l0
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 1) d935 = true := checkDesubTree_branchS_of rfl d935_l0_ok
private def d917_l1 : List DesubTree := d935 :: d917_l2
private theorem d917_l1_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 1 d917_l1 = true := checkDesubChildren_cons_of d935_ok d917_l2_ok
private def d954 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d954_ok : checkDesubTree certSigmaS1Tbl st_539 (A0.setP 0 0) d954 = true := rfl
private def d917_l0 : List DesubTree := d954 :: d917_l1
private theorem d917_l0_ok : checkDesubChildren certSigmaS1Tbl st_539 A0 0 F 0 d917_l0 = true := checkDesubChildren_cons_of d954_ok d917_l1_ok
private def d917 : DesubTree := BP 0 d917_l0
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_539 A0 d917 = true := checkDesubTree_branchP_of rfl d917_l0_ok
private theorem st_539_ok : ∃ st mv, certSigmaS1Tbl.get 539 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_539) (mv := MD d917) rfl (checkSigmaMove_desub_of rfl d917_ok)

private def st_540 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d955_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d955_tl_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 8 d955_tl = true := rfl
private def d956 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d956_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 7) d956 = true := rfl
private def d955_l7 : List DesubTree := d956 :: d955_tl
private theorem d955_l7_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 7 d955_l7 = true := checkDesubChildren_cons_of d956_ok d955_tl_ok
private def d957 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d957_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 6) d957 = true := rfl
private def d955_l6 : List DesubTree := d957 :: d955_l7
private theorem d955_l6_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 6 d955_l6 = true := checkDesubChildren_cons_of d957_ok d955_l7_ok
private def d958 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d958_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 5) d958 = true := rfl
private def d955_l5 : List DesubTree := d958 :: d955_l6
private theorem d955_l5_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 5 d955_l5 = true := checkDesubChildren_cons_of d958_ok d955_l6_ok
private def d959 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d959_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 4) d959 = true := rfl
private def d955_l4 : List DesubTree := d959 :: d955_l5
private theorem d955_l4_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 4 d955_l4 = true := checkDesubChildren_cons_of d959_ok d955_l5_ok
private def d960_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d960_tl_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 5 d960_tl = true := rfl
private def d961 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d961_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 3).setS 1 4) d961 = true := rfl
private def d960_l4 : List DesubTree := d961 :: d960_tl
private theorem d960_l4_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 4 d960_l4 = true := checkDesubChildren_cons_of d961_ok d960_tl_ok
private def d962 : DesubTree := (DG 1 0)
private theorem d962_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 3).setS 1 3) d962 = true := rfl
private def d960_l3 : List DesubTree := d962 :: d960_l4
private theorem d960_l3_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 3 d960_l3 = true := checkDesubChildren_cons_of d962_ok d960_l4_ok
private def d963 : DesubTree := (DG 1 0)
private theorem d963_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 3).setS 1 2) d963 = true := rfl
private def d960_l2 : List DesubTree := d963 :: d960_l3
private theorem d960_l2_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 2 d960_l2 = true := checkDesubChildren_cons_of d963_ok d960_l3_ok
private def d964 : DesubTree := (DG 1 0)
private theorem d964_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 3).setS 1 1) d964 = true := rfl
private def d960_l1 : List DesubTree := d964 :: d960_l2
private theorem d960_l1_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 1 d960_l1 = true := checkDesubChildren_cons_of d964_ok d960_l2_ok
private def d965 : DesubTree := (DG 1 0)
private theorem d965_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 3).setS 1 0) d965 = true := rfl
private def d960_l0 : List DesubTree := d965 :: d960_l1
private theorem d960_l0_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 3) 1 T 0 d960_l0 = true := checkDesubChildren_cons_of d965_ok d960_l1_ok
private def d960 : DesubTree := BS 1 d960_l0
private theorem d960_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 3) d960 = true := checkDesubTree_branchS_of rfl d960_l0_ok
private def d955_l3 : List DesubTree := d960 :: d955_l4
private theorem d955_l3_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 3 d955_l3 = true := checkDesubChildren_cons_of d960_ok d955_l4_ok
private def d966_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d966_tl_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 6 d966_tl = true := rfl
private def d967 : DesubTree := (DG 1 0)
private theorem d967_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 5) d967 = true := rfl
private def d966_l5 : List DesubTree := d967 :: d966_tl
private theorem d966_l5_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 5 d966_l5 = true := checkDesubChildren_cons_of d967_ok d966_tl_ok
private def d968 : DesubTree := (DG 1 0)
private theorem d968_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 4) d968 = true := rfl
private def d966_l4 : List DesubTree := d968 :: d966_l5
private theorem d966_l4_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 4 d966_l4 = true := checkDesubChildren_cons_of d968_ok d966_l5_ok
private def d969 : DesubTree := (DG 1 0)
private theorem d969_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 3) d969 = true := rfl
private def d966_l3 : List DesubTree := d969 :: d966_l4
private theorem d966_l3_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 3 d966_l3 = true := checkDesubChildren_cons_of d969_ok d966_l4_ok
private def d970 : DesubTree := (DG 1 0)
private theorem d970_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 2) d970 = true := rfl
private def d966_l2 : List DesubTree := d970 :: d966_l3
private theorem d966_l2_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 2 d966_l2 = true := checkDesubChildren_cons_of d970_ok d966_l3_ok
private def d971 : DesubTree := (DG 1 0)
private theorem d971_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 1) d971 = true := rfl
private def d966_l1 : List DesubTree := d971 :: d966_l2
private theorem d966_l1_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 1 d966_l1 = true := checkDesubChildren_cons_of d971_ok d966_l2_ok
private def d972 : DesubTree := (DG 1 0)
private theorem d972_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 2).setS 1 0) d972 = true := rfl
private def d966_l0 : List DesubTree := d972 :: d966_l1
private theorem d966_l0_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 2) 1 T 0 d966_l0 = true := checkDesubChildren_cons_of d972_ok d966_l1_ok
private def d966 : DesubTree := BS 1 d966_l0
private theorem d966_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 2) d966 = true := checkDesubTree_branchS_of rfl d966_l0_ok
private def d955_l2 : List DesubTree := d966 :: d955_l3
private theorem d955_l2_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 2 d955_l2 = true := checkDesubChildren_cons_of d966_ok d955_l3_ok
private def d973_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d973_tl_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 6 d973_tl = true := rfl
private def d974_tl : List DesubTree := [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d974_tl_ok : checkDesubChildren certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 5) 2 F 0 d974_tl = true := rfl
private def d974 : DesubTree := BP 2 d974_tl
private theorem d974_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 5) d974 = true := checkDesubTree_branchP_of rfl d974_tl_ok
private def d973_l5 : List DesubTree := d974 :: d973_tl
private theorem d973_l5_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 5 d973_l5 = true := checkDesubChildren_cons_of d974_ok d973_tl_ok
private def d975 : DesubTree := (DG 1 0)
private theorem d975_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 4) d975 = true := rfl
private def d973_l4 : List DesubTree := d975 :: d973_l5
private theorem d973_l4_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 4 d973_l4 = true := checkDesubChildren_cons_of d975_ok d973_l5_ok
private def d976 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d976_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 3) d976 = true := rfl
private def d973_l3 : List DesubTree := d976 :: d973_l4
private theorem d973_l3_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 3 d973_l3 = true := checkDesubChildren_cons_of d976_ok d973_l4_ok
private def d977 : DesubTree := (DG 1 0)
private theorem d977_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 2) d977 = true := rfl
private def d973_l2 : List DesubTree := d977 :: d973_l3
private theorem d973_l2_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 2 d973_l2 = true := checkDesubChildren_cons_of d977_ok d973_l3_ok
private def d978 : DesubTree := (DG 1 0)
private theorem d978_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 1) d978 = true := rfl
private def d973_l1 : List DesubTree := d978 :: d973_l2
private theorem d973_l1_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 1 d973_l1 = true := checkDesubChildren_cons_of d978_ok d973_l2_ok
private def d979 : DesubTree := (DG 1 0)
private theorem d979_ok : checkDesubTree certSigmaS1Tbl st_540 ((A0.setP 0 1).setS 1 0) d979 = true := rfl
private def d973_l0 : List DesubTree := d979 :: d973_l1
private theorem d973_l0_ok : checkDesubChildren certSigmaS1Tbl st_540 (A0.setP 0 1) 1 T 0 d973_l0 = true := checkDesubChildren_cons_of d979_ok d973_l1_ok
private def d973 : DesubTree := BS 1 d973_l0
private theorem d973_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 1) d973 = true := checkDesubTree_branchS_of rfl d973_l0_ok
private def d955_l1 : List DesubTree := d973 :: d955_l2
private theorem d955_l1_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 1 d955_l1 = true := checkDesubChildren_cons_of d973_ok d955_l2_ok
private def d980 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d980_ok : checkDesubTree certSigmaS1Tbl st_540 (A0.setP 0 0) d980 = true := rfl
private def d955_l0 : List DesubTree := d980 :: d955_l1
private theorem d955_l0_ok : checkDesubChildren certSigmaS1Tbl st_540 A0 0 F 0 d955_l0 = true := checkDesubChildren_cons_of d980_ok d955_l1_ok
private def d955 : DesubTree := BP 0 d955_l0
private theorem d955_ok : checkDesubTree certSigmaS1Tbl st_540 A0 d955 = true := checkDesubTree_branchP_of rfl d955_l0_ok
private theorem st_540_ok : ∃ st mv, certSigmaS1Tbl.get 540 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_540) (mv := MD d955) rfl (checkSigmaMove_desub_of rfl d955_ok)

private def st_541 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] [])] 7)
private def d981_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d981_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 8 d981_tl = true := rfl
private def d982 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d982_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 7) d982 = true := rfl
private def d981_l7 : List DesubTree := d982 :: d981_tl
private theorem d981_l7_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 7 d981_l7 = true := checkDesubChildren_cons_of d982_ok d981_tl_ok
private def d983 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d983_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 6) d983 = true := rfl
private def d981_l6 : List DesubTree := d983 :: d981_l7
private theorem d981_l6_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 6 d981_l6 = true := checkDesubChildren_cons_of d983_ok d981_l7_ok
private def d984 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d984_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 5) d984 = true := rfl
private def d981_l5 : List DesubTree := d984 :: d981_l6
private theorem d981_l5_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 5 d981_l5 = true := checkDesubChildren_cons_of d984_ok d981_l6_ok
private def d985 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d985_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 4) d985 = true := rfl
private def d981_l4 : List DesubTree := d985 :: d981_l5
private theorem d981_l4_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 4 d981_l4 = true := checkDesubChildren_cons_of d985_ok d981_l5_ok
private def d986_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d986_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 8 d986_tl = true := rfl
private def d987_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d987_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) 2 F 4 d987_tl = true := rfl
private def d988_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d988_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 5 d988_tl = true := rfl
private def d989 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d989_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) d989 = true := rfl
private def d988_l4 : List DesubTree := d989 :: d988_tl
private theorem d988_l4_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 4 d988_l4 = true := checkDesubChildren_cons_of d989_ok d988_tl_ok
private def d990 : DesubTree := (DG 0 0)
private theorem d990_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 3) d990 = true := rfl
private def d988_l3 : List DesubTree := d990 :: d988_l4
private theorem d988_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 3 d988_l3 = true := checkDesubChildren_cons_of d990_ok d988_l4_ok
private def d991 : DesubTree := (DG 0 0)
private theorem d991_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 2) d991 = true := rfl
private def d988_l2 : List DesubTree := d991 :: d988_l3
private theorem d988_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 2 d988_l2 = true := checkDesubChildren_cons_of d991_ok d988_l3_ok
private def d992 : DesubTree := (DG 0 0)
private theorem d992_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 1) d992 = true := rfl
private def d988_l1 : List DesubTree := d992 :: d988_l2
private theorem d988_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 1 d988_l1 = true := checkDesubChildren_cons_of d992_ok d988_l2_ok
private def d993 : DesubTree := (DG 0 0)
private theorem d993_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 0) d993 = true := rfl
private def d988_l0 : List DesubTree := d993 :: d988_l1
private theorem d988_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 0 d988_l0 = true := checkDesubChildren_cons_of d993_ok d988_l1_ok
private def d988 : DesubTree := BS 0 d988_l0
private theorem d988_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 3) d988 = true := checkDesubTree_branchS_of rfl d988_l0_ok
private def d987_l3 : List DesubTree := d988 :: d987_tl
private theorem d987_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) 2 F 3 d987_l3 = true := checkDesubChildren_cons_of d988_ok d987_tl_ok
private def d994 : DesubTree := (DG 5 1)
private theorem d994_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 2) d994 = true := rfl
private def d987_l2 : List DesubTree := d994 :: d987_l3
private theorem d987_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) 2 F 2 d987_l2 = true := checkDesubChildren_cons_of d994_ok d987_l3_ok
private def d995 : DesubTree := (DG 5 1)
private theorem d995_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 1) d995 = true := rfl
private def d987_l1 : List DesubTree := d995 :: d987_l2
private theorem d987_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) 2 F 1 d987_l1 = true := checkDesubChildren_cons_of d995_ok d987_l2_ok
private def d996 : DesubTree := (DG 5 1)
private theorem d996_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 7).setP 2 0) d996 = true := rfl
private def d987_l0 : List DesubTree := d996 :: d987_l1
private theorem d987_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) 2 F 0 d987_l0 = true := checkDesubChildren_cons_of d996_ok d987_l1_ok
private def d987 : DesubTree := BP 2 d987_l0
private theorem d987_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 7) d987 = true := checkDesubTree_branchP_of rfl d987_l0_ok
private def d986_l7 : List DesubTree := d987 :: d986_tl
private theorem d986_l7_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 7 d986_l7 = true := checkDesubChildren_cons_of d987_ok d986_tl_ok
private def d997 : DesubTree := (DG 1 0)
private theorem d997_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 6) d997 = true := rfl
private def d986_l6 : List DesubTree := d997 :: d986_l7
private theorem d986_l6_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 6 d986_l6 = true := checkDesubChildren_cons_of d997_ok d986_l7_ok
private def d998 : DesubTree := (DG 1 0)
private theorem d998_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 5) d998 = true := rfl
private def d986_l5 : List DesubTree := d998 :: d986_l6
private theorem d986_l5_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 5 d986_l5 = true := checkDesubChildren_cons_of d998_ok d986_l6_ok
private def d999_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d999_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) 2 F 4 d999_tl = true := rfl
private def d1000_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1000_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 5 d1000_tl = true := rfl
private def d1001 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d1001_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) d1001 = true := rfl
private def d1000_l4 : List DesubTree := d1001 :: d1000_tl
private theorem d1000_l4_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 4 d1000_l4 = true := checkDesubChildren_cons_of d1001_ok d1000_tl_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 3) d1002 = true := rfl
private def d1000_l3 : List DesubTree := d1002 :: d1000_l4
private theorem d1000_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 3 d1000_l3 = true := checkDesubChildren_cons_of d1002_ok d1000_l4_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 2) d1003 = true := rfl
private def d1000_l2 : List DesubTree := d1003 :: d1000_l3
private theorem d1000_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 2 d1000_l2 = true := checkDesubChildren_cons_of d1003_ok d1000_l3_ok
private def d1004 : DesubTree := (DG 0 0)
private theorem d1004_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 1) d1004 = true := rfl
private def d1000_l1 : List DesubTree := d1004 :: d1000_l2
private theorem d1000_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 1 d1000_l1 = true := checkDesubChildren_cons_of d1004_ok d1000_l2_ok
private def d1005 : DesubTree := (DG 0 0)
private theorem d1005_ok : checkDesubTree certSigmaS1Tbl st_541 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 0) d1005 = true := rfl
private def d1000_l0 : List DesubTree := d1005 :: d1000_l1
private theorem d1000_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 0 d1000_l0 = true := checkDesubChildren_cons_of d1005_ok d1000_l1_ok
private def d1000 : DesubTree := BS 0 d1000_l0
private theorem d1000_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 3) d1000 = true := checkDesubTree_branchS_of rfl d1000_l0_ok
private def d999_l3 : List DesubTree := d1000 :: d999_tl
private theorem d999_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) 2 F 3 d999_l3 = true := checkDesubChildren_cons_of d1000_ok d999_tl_ok
private def d1006 : DesubTree := (DG 5 1)
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 2) d1006 = true := rfl
private def d999_l2 : List DesubTree := d1006 :: d999_l3
private theorem d999_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) 2 F 2 d999_l2 = true := checkDesubChildren_cons_of d1006_ok d999_l3_ok
private def d1007 : DesubTree := (DG 5 1)
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 1) d1007 = true := rfl
private def d999_l1 : List DesubTree := d1007 :: d999_l2
private theorem d999_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) 2 F 1 d999_l1 = true := checkDesubChildren_cons_of d1007_ok d999_l2_ok
private def d1008 : DesubTree := (DG 5 1)
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl st_541 (((A0.setP 0 3).setS 1 4).setP 2 0) d1008 = true := rfl
private def d999_l0 : List DesubTree := d1008 :: d999_l1
private theorem d999_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) 2 F 0 d999_l0 = true := checkDesubChildren_cons_of d1008_ok d999_l1_ok
private def d999 : DesubTree := BP 2 d999_l0
private theorem d999_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 4) d999 = true := checkDesubTree_branchP_of rfl d999_l0_ok
private def d986_l4 : List DesubTree := d999 :: d986_l5
private theorem d986_l4_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 4 d986_l4 = true := checkDesubChildren_cons_of d999_ok d986_l5_ok
private def d1009 : DesubTree := (DG 1 0)
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 3) d1009 = true := rfl
private def d986_l3 : List DesubTree := d1009 :: d986_l4
private theorem d986_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 3 d986_l3 = true := checkDesubChildren_cons_of d1009_ok d986_l4_ok
private def d1010 : DesubTree := (DG 1 0)
private theorem d1010_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 2) d1010 = true := rfl
private def d986_l2 : List DesubTree := d1010 :: d986_l3
private theorem d986_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 2 d986_l2 = true := checkDesubChildren_cons_of d1010_ok d986_l3_ok
private def d1011 : DesubTree := (DG 1 0)
private theorem d1011_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 1) d1011 = true := rfl
private def d986_l1 : List DesubTree := d1011 :: d986_l2
private theorem d986_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 1 d986_l1 = true := checkDesubChildren_cons_of d1011_ok d986_l2_ok
private def d1012 : DesubTree := (DG 1 0)
private theorem d1012_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 3).setS 1 0) d1012 = true := rfl
private def d986_l0 : List DesubTree := d1012 :: d986_l1
private theorem d986_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 3) 1 T 0 d986_l0 = true := checkDesubChildren_cons_of d1012_ok d986_l1_ok
private def d986 : DesubTree := BS 1 d986_l0
private theorem d986_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 3) d986 = true := checkDesubTree_branchS_of rfl d986_l0_ok
private def d981_l3 : List DesubTree := d986 :: d981_l4
private theorem d981_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 3 d981_l3 = true := checkDesubChildren_cons_of d986_ok d981_l4_ok
private def d1013_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 6 d1013_tl = true := rfl
private def d1014 : DesubTree := (DG 1 0)
private theorem d1014_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 5) d1014 = true := rfl
private def d1013_l5 : List DesubTree := d1014 :: d1013_tl
private theorem d1013_l5_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 5 d1013_l5 = true := checkDesubChildren_cons_of d1014_ok d1013_tl_ok
private def d1015 : DesubTree := (DG 1 0)
private theorem d1015_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 4) d1015 = true := rfl
private def d1013_l4 : List DesubTree := d1015 :: d1013_l5
private theorem d1013_l4_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 4 d1013_l4 = true := checkDesubChildren_cons_of d1015_ok d1013_l5_ok
private def d1016 : DesubTree := (DG 1 0)
private theorem d1016_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 3) d1016 = true := rfl
private def d1013_l3 : List DesubTree := d1016 :: d1013_l4
private theorem d1013_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 3 d1013_l3 = true := checkDesubChildren_cons_of d1016_ok d1013_l4_ok
private def d1017 : DesubTree := (DG 1 0)
private theorem d1017_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 2) d1017 = true := rfl
private def d1013_l2 : List DesubTree := d1017 :: d1013_l3
private theorem d1013_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 2 d1013_l2 = true := checkDesubChildren_cons_of d1017_ok d1013_l3_ok
private def d1018 : DesubTree := (DG 1 0)
private theorem d1018_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 1) d1018 = true := rfl
private def d1013_l1 : List DesubTree := d1018 :: d1013_l2
private theorem d1013_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 1 d1013_l1 = true := checkDesubChildren_cons_of d1018_ok d1013_l2_ok
private def d1019 : DesubTree := (DG 1 0)
private theorem d1019_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 2).setS 1 0) d1019 = true := rfl
private def d1013_l0 : List DesubTree := d1019 :: d1013_l1
private theorem d1013_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 2) 1 T 0 d1013_l0 = true := checkDesubChildren_cons_of d1019_ok d1013_l1_ok
private def d1013 : DesubTree := BS 1 d1013_l0
private theorem d1013_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 2) d1013 = true := checkDesubTree_branchS_of rfl d1013_l0_ok
private def d981_l2 : List DesubTree := d1013 :: d981_l3
private theorem d981_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 2 d981_l2 = true := checkDesubChildren_cons_of d1013_ok d981_l3_ok
private def d1020_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1020_tl_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 1) 1 T 4 d1020_tl = true := rfl
private def d1021 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1021_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 1).setS 1 3) d1021 = true := rfl
private def d1020_l3 : List DesubTree := d1021 :: d1020_tl
private theorem d1020_l3_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 1) 1 T 3 d1020_l3 = true := checkDesubChildren_cons_of d1021_ok d1020_tl_ok
private def d1022 : DesubTree := (DG 1 0)
private theorem d1022_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 1).setS 1 2) d1022 = true := rfl
private def d1020_l2 : List DesubTree := d1022 :: d1020_l3
private theorem d1020_l2_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 1) 1 T 2 d1020_l2 = true := checkDesubChildren_cons_of d1022_ok d1020_l3_ok
private def d1023 : DesubTree := (DG 1 0)
private theorem d1023_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 1).setS 1 1) d1023 = true := rfl
private def d1020_l1 : List DesubTree := d1023 :: d1020_l2
private theorem d1020_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 1) 1 T 1 d1020_l1 = true := checkDesubChildren_cons_of d1023_ok d1020_l2_ok
private def d1024 : DesubTree := (DG 1 0)
private theorem d1024_ok : checkDesubTree certSigmaS1Tbl st_541 ((A0.setP 0 1).setS 1 0) d1024 = true := rfl
private def d1020_l0 : List DesubTree := d1024 :: d1020_l1
private theorem d1020_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 (A0.setP 0 1) 1 T 0 d1020_l0 = true := checkDesubChildren_cons_of d1024_ok d1020_l1_ok
private def d1020 : DesubTree := BS 1 d1020_l0
private theorem d1020_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 1) d1020 = true := checkDesubTree_branchS_of rfl d1020_l0_ok
private def d981_l1 : List DesubTree := d1020 :: d981_l2
private theorem d981_l1_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 1 d981_l1 = true := checkDesubChildren_cons_of d1020_ok d981_l2_ok
private def d1025 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1025_ok : checkDesubTree certSigmaS1Tbl st_541 (A0.setP 0 0) d1025 = true := rfl
private def d981_l0 : List DesubTree := d1025 :: d981_l1
private theorem d981_l0_ok : checkDesubChildren certSigmaS1Tbl st_541 A0 0 F 0 d981_l0 = true := checkDesubChildren_cons_of d1025_ok d981_l1_ok
private def d981 : DesubTree := BP 0 d981_l0
private theorem d981_ok : checkDesubTree certSigmaS1Tbl st_541 A0 d981 = true := checkDesubTree_branchP_of rfl d981_l0_ok
private theorem st_541_ok : ∃ st mv, certSigmaS1Tbl.get 541 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_541) (mv := MD d981) rfl (checkSigmaMove_desub_of rfl d981_ok)

private def st_542 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F]] [] [])] 7)
private def d1026_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1026_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 8 d1026_tl = true := rfl
private def d1027 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1027_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 7) d1027 = true := rfl
private def d1026_l7 : List DesubTree := d1027 :: d1026_tl
private theorem d1026_l7_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 7 d1026_l7 = true := checkDesubChildren_cons_of d1027_ok d1026_tl_ok
private def d1028 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1028_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 6) d1028 = true := rfl
private def d1026_l6 : List DesubTree := d1028 :: d1026_l7
private theorem d1026_l6_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 6 d1026_l6 = true := checkDesubChildren_cons_of d1028_ok d1026_l7_ok
private def d1029 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1029_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 5) d1029 = true := rfl
private def d1026_l5 : List DesubTree := d1029 :: d1026_l6
private theorem d1026_l5_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 5 d1026_l5 = true := checkDesubChildren_cons_of d1029_ok d1026_l6_ok
private def d1030 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d1030_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 4) d1030 = true := rfl
private def d1026_l4 : List DesubTree := d1030 :: d1026_l5
private theorem d1026_l4_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 4 d1026_l4 = true := checkDesubChildren_cons_of d1030_ok d1026_l5_ok
private def d1031_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1031_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 5 d1031_tl = true := rfl
private def d1032 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1032_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 3).setS 1 4) d1032 = true := rfl
private def d1031_l4 : List DesubTree := d1032 :: d1031_tl
private theorem d1031_l4_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 4 d1031_l4 = true := checkDesubChildren_cons_of d1032_ok d1031_tl_ok
private def d1033 : DesubTree := (DG 1 0)
private theorem d1033_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 3).setS 1 3) d1033 = true := rfl
private def d1031_l3 : List DesubTree := d1033 :: d1031_l4
private theorem d1031_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 3 d1031_l3 = true := checkDesubChildren_cons_of d1033_ok d1031_l4_ok
private def d1034 : DesubTree := (DG 1 0)
private theorem d1034_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 3).setS 1 2) d1034 = true := rfl
private def d1031_l2 : List DesubTree := d1034 :: d1031_l3
private theorem d1031_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 2 d1031_l2 = true := checkDesubChildren_cons_of d1034_ok d1031_l3_ok
private def d1035 : DesubTree := (DG 1 0)
private theorem d1035_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 3).setS 1 1) d1035 = true := rfl
private def d1031_l1 : List DesubTree := d1035 :: d1031_l2
private theorem d1031_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 1 d1031_l1 = true := checkDesubChildren_cons_of d1035_ok d1031_l2_ok
private def d1036 : DesubTree := (DG 1 0)
private theorem d1036_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 3).setS 1 0) d1036 = true := rfl
private def d1031_l0 : List DesubTree := d1036 :: d1031_l1
private theorem d1031_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 3) 1 T 0 d1031_l0 = true := checkDesubChildren_cons_of d1036_ok d1031_l1_ok
private def d1031 : DesubTree := BS 1 d1031_l0
private theorem d1031_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 3) d1031 = true := checkDesubTree_branchS_of rfl d1031_l0_ok
private def d1026_l3 : List DesubTree := d1031 :: d1026_l4
private theorem d1026_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 3 d1026_l3 = true := checkDesubChildren_cons_of d1031_ok d1026_l4_ok
private def d1037_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d1037_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 6 d1037_tl = true := rfl
private def d1038 : DesubTree := (DG 1 0)
private theorem d1038_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 5) d1038 = true := rfl
private def d1037_l5 : List DesubTree := d1038 :: d1037_tl
private theorem d1037_l5_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 5 d1037_l5 = true := checkDesubChildren_cons_of d1038_ok d1037_tl_ok
private def d1039 : DesubTree := (DG 1 0)
private theorem d1039_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 4) d1039 = true := rfl
private def d1037_l4 : List DesubTree := d1039 :: d1037_l5
private theorem d1037_l4_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 4 d1037_l4 = true := checkDesubChildren_cons_of d1039_ok d1037_l5_ok
private def d1040 : DesubTree := (DG 1 0)
private theorem d1040_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 3) d1040 = true := rfl
private def d1037_l3 : List DesubTree := d1040 :: d1037_l4
private theorem d1037_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 3 d1037_l3 = true := checkDesubChildren_cons_of d1040_ok d1037_l4_ok
private def d1041 : DesubTree := (DG 1 0)
private theorem d1041_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 2) d1041 = true := rfl
private def d1037_l2 : List DesubTree := d1041 :: d1037_l3
private theorem d1037_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 2 d1037_l2 = true := checkDesubChildren_cons_of d1041_ok d1037_l3_ok
private def d1042 : DesubTree := (DG 1 0)
private theorem d1042_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 1) d1042 = true := rfl
private def d1037_l1 : List DesubTree := d1042 :: d1037_l2
private theorem d1037_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 1 d1037_l1 = true := checkDesubChildren_cons_of d1042_ok d1037_l2_ok
private def d1043 : DesubTree := (DG 1 0)
private theorem d1043_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 2).setS 1 0) d1043 = true := rfl
private def d1037_l0 : List DesubTree := d1043 :: d1037_l1
private theorem d1037_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 2) 1 T 0 d1037_l0 = true := checkDesubChildren_cons_of d1043_ok d1037_l1_ok
private def d1037 : DesubTree := BS 1 d1037_l0
private theorem d1037_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 2) d1037 = true := checkDesubTree_branchS_of rfl d1037_l0_ok
private def d1026_l2 : List DesubTree := d1037 :: d1026_l3
private theorem d1026_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 2 d1026_l2 = true := checkDesubChildren_cons_of d1037_ok d1026_l3_ok
private def d1044_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1044_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 6 d1044_tl = true := rfl
private def d1045_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d1045_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 5) 2 F 2 d1045_tl = true := rfl
private def d1046_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1046_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 4 d1046_tl = true := rfl
private def d1047 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d1047_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) d1047 = true := rfl
private def d1046_l3 : List DesubTree := d1047 :: d1046_tl
private theorem d1046_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 3 d1046_l3 = true := checkDesubChildren_cons_of d1047_ok d1046_tl_ok
private def d1048 : DesubTree := (DG 0 0)
private theorem d1048_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 2) d1048 = true := rfl
private def d1046_l2 : List DesubTree := d1048 :: d1046_l3
private theorem d1046_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 2 d1046_l2 = true := checkDesubChildren_cons_of d1048_ok d1046_l3_ok
private def d1049 : DesubTree := (DG 0 0)
private theorem d1049_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 1) d1049 = true := rfl
private def d1046_l1 : List DesubTree := d1049 :: d1046_l2
private theorem d1046_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 1 d1046_l1 = true := checkDesubChildren_cons_of d1049_ok d1046_l2_ok
private def d1050 : DesubTree := (DG 0 0)
private theorem d1050_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 0) d1050 = true := rfl
private def d1046_l0 : List DesubTree := d1050 :: d1046_l1
private theorem d1046_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 0 d1046_l0 = true := checkDesubChildren_cons_of d1050_ok d1046_l1_ok
private def d1046 : DesubTree := BS 0 d1046_l0
private theorem d1046_ok : checkDesubTree certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 1) d1046 = true := checkDesubTree_branchS_of rfl d1046_l0_ok
private def d1045_l1 : List DesubTree := d1046 :: d1045_tl
private theorem d1045_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 5) 2 F 1 d1045_l1 = true := checkDesubChildren_cons_of d1046_ok d1045_tl_ok
private def d1051 : DesubTree := (DG 5 1)
private theorem d1051_ok : checkDesubTree certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 5).setP 2 0) d1051 = true := rfl
private def d1045_l0 : List DesubTree := d1051 :: d1045_l1
private theorem d1045_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 5) 2 F 0 d1045_l0 = true := checkDesubChildren_cons_of d1051_ok d1045_l1_ok
private def d1045 : DesubTree := BP 2 d1045_l0
private theorem d1045_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 5) d1045 = true := checkDesubTree_branchP_of rfl d1045_l0_ok
private def d1044_l5 : List DesubTree := d1045 :: d1044_tl
private theorem d1044_l5_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 5 d1044_l5 = true := checkDesubChildren_cons_of d1045_ok d1044_tl_ok
private def d1052 : DesubTree := (DG 1 0)
private theorem d1052_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 4) d1052 = true := rfl
private def d1044_l4 : List DesubTree := d1052 :: d1044_l5
private theorem d1044_l4_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 4 d1044_l4 = true := checkDesubChildren_cons_of d1052_ok d1044_l5_ok
private def d1053_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d1053_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 3) 2 F 2 d1053_tl = true := rfl
private def d1054_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1054_tl_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 4 d1054_tl = true := rfl
private def d1055 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d1055_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) d1055 = true := rfl
private def d1054_l3 : List DesubTree := d1055 :: d1054_tl
private theorem d1054_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 3 d1054_l3 = true := checkDesubChildren_cons_of d1055_ok d1054_tl_ok
private def d1056 : DesubTree := (DG 0 0)
private theorem d1056_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 2) d1056 = true := rfl
private def d1054_l2 : List DesubTree := d1056 :: d1054_l3
private theorem d1054_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 2 d1054_l2 = true := checkDesubChildren_cons_of d1056_ok d1054_l3_ok
private def d1057 : DesubTree := (DG 0 0)
private theorem d1057_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 1) d1057 = true := rfl
private def d1054_l1 : List DesubTree := d1057 :: d1054_l2
private theorem d1054_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 1 d1054_l1 = true := checkDesubChildren_cons_of d1057_ok d1054_l2_ok
private def d1058 : DesubTree := (DG 0 0)
private theorem d1058_ok : checkDesubTree certSigmaS1Tbl st_542 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 0) d1058 = true := rfl
private def d1054_l0 : List DesubTree := d1058 :: d1054_l1
private theorem d1054_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 0 d1054_l0 = true := checkDesubChildren_cons_of d1058_ok d1054_l1_ok
private def d1054 : DesubTree := BS 0 d1054_l0
private theorem d1054_ok : checkDesubTree certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 1) d1054 = true := checkDesubTree_branchS_of rfl d1054_l0_ok
private def d1053_l1 : List DesubTree := d1054 :: d1053_tl
private theorem d1053_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 3) 2 F 1 d1053_l1 = true := checkDesubChildren_cons_of d1054_ok d1053_tl_ok
private def d1059 : DesubTree := (DG 5 1)
private theorem d1059_ok : checkDesubTree certSigmaS1Tbl st_542 (((A0.setP 0 1).setS 1 3).setP 2 0) d1059 = true := rfl
private def d1053_l0 : List DesubTree := d1059 :: d1053_l1
private theorem d1053_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 3) 2 F 0 d1053_l0 = true := checkDesubChildren_cons_of d1059_ok d1053_l1_ok
private def d1053 : DesubTree := BP 2 d1053_l0
private theorem d1053_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 3) d1053 = true := checkDesubTree_branchP_of rfl d1053_l0_ok
private def d1044_l3 : List DesubTree := d1053 :: d1044_l4
private theorem d1044_l3_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 3 d1044_l3 = true := checkDesubChildren_cons_of d1053_ok d1044_l4_ok
private def d1060 : DesubTree := (DG 1 0)
private theorem d1060_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 2) d1060 = true := rfl
private def d1044_l2 : List DesubTree := d1060 :: d1044_l3
private theorem d1044_l2_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 2 d1044_l2 = true := checkDesubChildren_cons_of d1060_ok d1044_l3_ok
private def d1061 : DesubTree := (DG 1 0)
private theorem d1061_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 1) d1061 = true := rfl
private def d1044_l1 : List DesubTree := d1061 :: d1044_l2
private theorem d1044_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 1 d1044_l1 = true := checkDesubChildren_cons_of d1061_ok d1044_l2_ok
private def d1062 : DesubTree := (DG 1 0)
private theorem d1062_ok : checkDesubTree certSigmaS1Tbl st_542 ((A0.setP 0 1).setS 1 0) d1062 = true := rfl
private def d1044_l0 : List DesubTree := d1062 :: d1044_l1
private theorem d1044_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 (A0.setP 0 1) 1 T 0 d1044_l0 = true := checkDesubChildren_cons_of d1062_ok d1044_l1_ok
private def d1044 : DesubTree := BS 1 d1044_l0
private theorem d1044_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 1) d1044 = true := checkDesubTree_branchS_of rfl d1044_l0_ok
private def d1026_l1 : List DesubTree := d1044 :: d1026_l2
private theorem d1026_l1_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 1 d1026_l1 = true := checkDesubChildren_cons_of d1044_ok d1026_l2_ok
private def d1063 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1063_ok : checkDesubTree certSigmaS1Tbl st_542 (A0.setP 0 0) d1063 = true := rfl
private def d1026_l0 : List DesubTree := d1063 :: d1026_l1
private theorem d1026_l0_ok : checkDesubChildren certSigmaS1Tbl st_542 A0 0 F 0 d1026_l0 = true := checkDesubChildren_cons_of d1063_ok d1026_l1_ok
private def d1026 : DesubTree := BP 0 d1026_l0
private theorem d1026_ok : checkDesubTree certSigmaS1Tbl st_542 A0 d1026 = true := checkDesubTree_branchP_of rfl d1026_l0_ok
private theorem st_542_ok : ∃ st mv, certSigmaS1Tbl.get 542 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_542) (mv := MD d1026) rfl (checkSigmaMove_desub_of rfl d1026_ok)

private def st_543 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 7)
private def d1064_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1064_tl_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 8 d1064_tl = true := rfl
private def d1065 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1065_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 7) d1065 = true := rfl
private def d1064_l7 : List DesubTree := d1065 :: d1064_tl
private theorem d1064_l7_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 7 d1064_l7 = true := checkDesubChildren_cons_of d1065_ok d1064_tl_ok
private def d1066 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1066_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 6) d1066 = true := rfl
private def d1064_l6 : List DesubTree := d1066 :: d1064_l7
private theorem d1064_l6_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 6 d1064_l6 = true := checkDesubChildren_cons_of d1066_ok d1064_l7_ok
private def d1067 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1067_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 5) d1067 = true := rfl
private def d1064_l5 : List DesubTree := d1067 :: d1064_l6
private theorem d1064_l5_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 5 d1064_l5 = true := checkDesubChildren_cons_of d1067_ok d1064_l6_ok
private def d1068 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d1068_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 4) d1068 = true := rfl
private def d1064_l4 : List DesubTree := d1068 :: d1064_l5
private theorem d1064_l4_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 4 d1064_l4 = true := checkDesubChildren_cons_of d1068_ok d1064_l5_ok
private def d1069_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1069_tl_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 8 d1069_tl = true := rfl
private def d1070_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d1070_tl_ok : checkDesubChildren certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 7) 2 F 0 d1070_tl = true := rfl
private def d1070 : DesubTree := BP 2 d1070_tl
private theorem d1070_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 7) d1070 = true := checkDesubTree_branchP_of rfl d1070_tl_ok
private def d1069_l7 : List DesubTree := d1070 :: d1069_tl
private theorem d1069_l7_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 7 d1069_l7 = true := checkDesubChildren_cons_of d1070_ok d1069_tl_ok
private def d1071 : DesubTree := (DG 1 0)
private theorem d1071_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 6) d1071 = true := rfl
private def d1069_l6 : List DesubTree := d1071 :: d1069_l7
private theorem d1069_l6_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 6 d1069_l6 = true := checkDesubChildren_cons_of d1071_ok d1069_l7_ok
private def d1072 : DesubTree := (DG 1 0)
private theorem d1072_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 5) d1072 = true := rfl
private def d1069_l5 : List DesubTree := d1072 :: d1069_l6
private theorem d1069_l5_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 5 d1069_l5 = true := checkDesubChildren_cons_of d1072_ok d1069_l6_ok
private def d1073 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1073_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 4) d1073 = true := rfl
private def d1069_l4 : List DesubTree := d1073 :: d1069_l5
private theorem d1069_l4_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 4 d1069_l4 = true := checkDesubChildren_cons_of d1073_ok d1069_l5_ok
private def d1074 : DesubTree := (DG 1 0)
private theorem d1074_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 3) d1074 = true := rfl
private def d1069_l3 : List DesubTree := d1074 :: d1069_l4
private theorem d1069_l3_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 3 d1069_l3 = true := checkDesubChildren_cons_of d1074_ok d1069_l4_ok
private def d1075 : DesubTree := (DG 1 0)
private theorem d1075_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 2) d1075 = true := rfl
private def d1069_l2 : List DesubTree := d1075 :: d1069_l3
private theorem d1069_l2_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 2 d1069_l2 = true := checkDesubChildren_cons_of d1075_ok d1069_l3_ok
private def d1076 : DesubTree := (DG 1 0)
private theorem d1076_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 1) d1076 = true := rfl
private def d1069_l1 : List DesubTree := d1076 :: d1069_l2
private theorem d1069_l1_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 1 d1069_l1 = true := checkDesubChildren_cons_of d1076_ok d1069_l2_ok
private def d1077 : DesubTree := (DG 1 0)
private theorem d1077_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 3).setS 1 0) d1077 = true := rfl
private def d1069_l0 : List DesubTree := d1077 :: d1069_l1
private theorem d1069_l0_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 3) 1 T 0 d1069_l0 = true := checkDesubChildren_cons_of d1077_ok d1069_l1_ok
private def d1069 : DesubTree := BS 1 d1069_l0
private theorem d1069_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 3) d1069 = true := checkDesubTree_branchS_of rfl d1069_l0_ok
private def d1064_l3 : List DesubTree := d1069 :: d1064_l4
private theorem d1064_l3_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 3 d1064_l3 = true := checkDesubChildren_cons_of d1069_ok d1064_l4_ok
private def d1078_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d1078_tl_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 6 d1078_tl = true := rfl
private def d1079 : DesubTree := (DG 1 0)
private theorem d1079_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 5) d1079 = true := rfl
private def d1078_l5 : List DesubTree := d1079 :: d1078_tl
private theorem d1078_l5_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 5 d1078_l5 = true := checkDesubChildren_cons_of d1079_ok d1078_tl_ok
private def d1080 : DesubTree := (DG 1 0)
private theorem d1080_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 4) d1080 = true := rfl
private def d1078_l4 : List DesubTree := d1080 :: d1078_l5
private theorem d1078_l4_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 4 d1078_l4 = true := checkDesubChildren_cons_of d1080_ok d1078_l5_ok
private def d1081 : DesubTree := (DG 1 0)
private theorem d1081_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 3) d1081 = true := rfl
private def d1078_l3 : List DesubTree := d1081 :: d1078_l4
private theorem d1078_l3_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 3 d1078_l3 = true := checkDesubChildren_cons_of d1081_ok d1078_l4_ok
private def d1082 : DesubTree := (DG 1 0)
private theorem d1082_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 2) d1082 = true := rfl
private def d1078_l2 : List DesubTree := d1082 :: d1078_l3
private theorem d1078_l2_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 2 d1078_l2 = true := checkDesubChildren_cons_of d1082_ok d1078_l3_ok
private def d1083 : DesubTree := (DG 1 0)
private theorem d1083_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 1) d1083 = true := rfl
private def d1078_l1 : List DesubTree := d1083 :: d1078_l2
private theorem d1078_l1_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 1 d1078_l1 = true := checkDesubChildren_cons_of d1083_ok d1078_l2_ok
private def d1084 : DesubTree := (DG 1 0)
private theorem d1084_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 2).setS 1 0) d1084 = true := rfl
private def d1078_l0 : List DesubTree := d1084 :: d1078_l1
private theorem d1078_l0_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 2) 1 T 0 d1078_l0 = true := checkDesubChildren_cons_of d1084_ok d1078_l1_ok
private def d1078 : DesubTree := BS 1 d1078_l0
private theorem d1078_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 2) d1078 = true := checkDesubTree_branchS_of rfl d1078_l0_ok
private def d1064_l2 : List DesubTree := d1078 :: d1064_l3
private theorem d1064_l2_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 2 d1064_l2 = true := checkDesubChildren_cons_of d1078_ok d1064_l3_ok
private def d1085_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1085_tl_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 1) 1 T 4 d1085_tl = true := rfl
private def d1086 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1086_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 1).setS 1 3) d1086 = true := rfl
private def d1085_l3 : List DesubTree := d1086 :: d1085_tl
private theorem d1085_l3_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 1) 1 T 3 d1085_l3 = true := checkDesubChildren_cons_of d1086_ok d1085_tl_ok
private def d1087 : DesubTree := (DG 1 0)
private theorem d1087_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 1).setS 1 2) d1087 = true := rfl
private def d1085_l2 : List DesubTree := d1087 :: d1085_l3
private theorem d1085_l2_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 1) 1 T 2 d1085_l2 = true := checkDesubChildren_cons_of d1087_ok d1085_l3_ok
private def d1088 : DesubTree := (DG 1 0)
private theorem d1088_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 1).setS 1 1) d1088 = true := rfl
private def d1085_l1 : List DesubTree := d1088 :: d1085_l2
private theorem d1085_l1_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 1) 1 T 1 d1085_l1 = true := checkDesubChildren_cons_of d1088_ok d1085_l2_ok
private def d1089 : DesubTree := (DG 1 0)
private theorem d1089_ok : checkDesubTree certSigmaS1Tbl st_543 ((A0.setP 0 1).setS 1 0) d1089 = true := rfl
private def d1085_l0 : List DesubTree := d1089 :: d1085_l1
private theorem d1085_l0_ok : checkDesubChildren certSigmaS1Tbl st_543 (A0.setP 0 1) 1 T 0 d1085_l0 = true := checkDesubChildren_cons_of d1089_ok d1085_l1_ok
private def d1085 : DesubTree := BS 1 d1085_l0
private theorem d1085_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 1) d1085 = true := checkDesubTree_branchS_of rfl d1085_l0_ok
private def d1064_l1 : List DesubTree := d1085 :: d1064_l2
private theorem d1064_l1_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 1 d1064_l1 = true := checkDesubChildren_cons_of d1085_ok d1064_l2_ok
private def d1090 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1090_ok : checkDesubTree certSigmaS1Tbl st_543 (A0.setP 0 0) d1090 = true := rfl
private def d1064_l0 : List DesubTree := d1090 :: d1064_l1
private theorem d1064_l0_ok : checkDesubChildren certSigmaS1Tbl st_543 A0 0 F 0 d1064_l0 = true := checkDesubChildren_cons_of d1090_ok d1064_l1_ok
private def d1064 : DesubTree := BP 0 d1064_l0
private theorem d1064_ok : checkDesubTree certSigmaS1Tbl st_543 A0 d1064 = true := checkDesubTree_branchP_of rfl d1064_l0_ok
private theorem st_543_ok : ∃ st mv, certSigmaS1Tbl.get 543 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_543) (mv := MD d1064) rfl (checkSigmaMove_desub_of rfl d1064_ok)

theorem sigmaS1P6_ok :
    ∀ i, 504 ≤ i → i < 544 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 524
  · 
    by_cases h1 : i < 514
    · 
      by_cases h2 : i < 509
      · 
        by_cases h3 : i < 506
        · 
          by_cases h4 : i < 505
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 505; omega)
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 506; omega)
        · 
          by_cases h5 : i < 507
          · exact (by omega : 506 = i) ▸ st_506_ok
          · 
            by_cases h6 : i < 508
            · exact (by omega : 507 = i) ▸ st_507_ok
            · exact (by omega : 508 = i) ▸ st_508_ok
      · 
        by_cases h7 : i < 511
        · 
          by_cases h8 : i < 510
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 510; omega)
          · exact (by omega : 510 = i) ▸ st_510_ok
        · 
          by_cases h9 : i < 512
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 512; omega)
          · 
            by_cases h10 : i < 513
            · exact (by omega : 512 = i) ▸ st_512_ok
            · exact (by omega : 513 = i) ▸ st_513_ok
    · 
      by_cases h11 : i < 519
      · 
        by_cases h12 : i < 516
        · 
          by_cases h13 : i < 515
          · exact (by omega : 514 = i) ▸ st_514_ok
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 516; omega)
        · 
          by_cases h14 : i < 517
          · exact (by omega : 516 = i) ▸ st_516_ok
          · 
            by_cases h15 : i < 518
            · exact (by omega : 517 = i) ▸ st_517_ok
            · exact (by omega : 518 = i) ▸ st_518_ok
      · 
        by_cases h16 : i < 521
        · 
          by_cases h17 : i < 520
          · exact (by omega : 519 = i) ▸ st_519_ok
          · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 521; omega)
        · 
          by_cases h18 : i < 522
          · exact (by omega : 521 = i) ▸ st_521_ok
          · 
            by_cases h19 : i < 523
            · exact (by omega : 522 = i) ▸ st_522_ok
            · exact (by omega : 523 = i) ▸ st_523_ok
  · 
    by_cases h20 : i < 534
    · 
      by_cases h21 : i < 529
      · 
        by_cases h22 : i < 526
        · 
          by_cases h23 : i < 525
          · exact (by omega : 524 = i) ▸ st_524_ok
          · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 526; omega)
        · 
          by_cases h24 : i < 527
          · exact (by omega : 526 = i) ▸ st_526_ok
          · 
            by_cases h25 : i < 528
            · exact (by omega : 527 = i) ▸ st_527_ok
            · exact (by omega : 528 = i) ▸ st_528_ok
      · 
        by_cases h26 : i < 531
        · 
          by_cases h27 : i < 530
          · exact (by omega : 529 = i) ▸ st_529_ok
          · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 531; omega)
        · 
          by_cases h28 : i < 532
          · exact (by omega : 531 = i) ▸ st_531_ok
          · 
            by_cases h29 : i < 533
            · exact (by omega : 532 = i) ▸ st_532_ok
            · exact (by omega : 533 = i) ▸ st_533_ok
    · 
      by_cases h30 : i < 539
      · 
        by_cases h31 : i < 536
        · 
          by_cases h32 : i < 535
          · exact (by omega : 534 = i) ▸ st_534_ok
          · exact (by omega : 535 = i) ▸ st_535_ok
        · 
          by_cases h33 : i < 537
          · exact (by omega : 536 = i) ▸ st_536_ok
          · 
            by_cases h34 : i < 538
            · exact (by omega : 537 = i) ▸ st_537_ok
            · exact (by omega : 538 = i) ▸ st_538_ok
      · 
        by_cases h35 : i < 541
        · 
          by_cases h36 : i < 540
          · exact (by omega : 539 = i) ▸ st_539_ok
          · exact (by omega : 540 = i) ▸ st_540_ok
        · 
          by_cases h37 : i < 542
          · exact (by omega : 541 = i) ▸ st_541_ok
          · 
            by_cases h38 : i < 543
            · exact (by omega : 542 = i) ▸ st_542_ok
            · exact (by omega : 543 = i) ▸ st_543_ok

end SigmaS1P6

end XYXAvoid
