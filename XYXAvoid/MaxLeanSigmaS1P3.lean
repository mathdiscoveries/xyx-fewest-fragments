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
# Pure-Kernel `W_sigma` Verification Part 3 for `S1` (states 369..487)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P3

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

private def st_369 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T])] 1)
private def h2 : HereWit := (DF 4)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_369 1 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 4 0)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_369 1 F [F,F] t3 = true := rfl
private def h5 : HereWit := (DF 4)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_369 1 [T,F] h5 = true := rfl
private def t6 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_369 1 F [F,T,F] t6 = true := rfl
private def t7 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 356 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (HS (SW 370 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_369 1 F [T,T,F] t7 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_369 1 F [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_369 1 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def t8 : ShortTree := (PR 4 0)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_369 1 F [T] t8 = true := rfl
private def t0 : ShortTree := SN none t1 t8
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_369 1 F [] t0 = true := checkShortTree_node_of rfl t1_ok t8_ok
private theorem st_369_ok : ∃ st mv, certSigmaS1Tbl.get 369 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_369) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 370 sl0 = true := rfl

private def st_371 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F])] 1)
private def t10 : ShortTree := (PL 4 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_371 1 T [F] t10 = true := rfl
private def h12 : HereWit := (DF 4)
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_371 1 [T] h12 = true := rfl
private def t13 : ShortTree := (PL 4 0)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,F] t13 = true := rfl
private def h15 : HereWit := (DF 4)
private theorem h15_ok : checkHereWit certSigmaS1Tbl st_371 1 [T,T] h15 = true := rfl
private def h17 : HereWit := (DF 4)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_371 1 [T,T,F] h17 = true := rfl
private def h19 : HereWit := (DF 4)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_371 1 [T,T,F,F] h19 = true := rfl
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,F,F,F] t20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 372 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,F,F,T] t21 = true := rfl
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t22 : ShortTree := PF
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,F,T] t22 = true := rfl
private def t16 : ShortTree := SN (some h17) t18 t22
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t22_ok
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T,T] t23 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t23
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T,T] t14 = true := checkShortTree_node_of h15_ok t16_ok t23_ok
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_371 1 T [T] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t9 : ShortTree := SN none t10 t11
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_371 1 T [] t9 = true := checkShortTree_node_of rfl t10_ok t11_ok
private theorem st_371_ok : ∃ st mv, certSigmaS1Tbl.get 371 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_371) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t9) rfl (checkSigmaMove_freeze_of rfl rfl t9_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 372 sl1 = true := rfl

private def st_373 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t25 : ShortTree := (PL 4 0)
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_373 1 T [F] t25 = true := rfl
private def h27 : HereWit := (DF 4)
private theorem h27_ok : checkHereWit certSigmaS1Tbl st_373 1 [T] h27 = true := rfl
private def h29 : HereWit := (DF 4)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_373 1 [T,F] h29 = true := rfl
private def h31 : HereWit := (DF 4)
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_373 1 [T,F,F] h31 = true := rfl
private def t32 : ShortTree := PF
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,F,F] t32 = true := rfl
private def h34 : HereWit := (DF 4)
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_373 1 [T,F,F,T] h34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 374 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,F,T,F] t35 = true := rfl
private def t36 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,F,T,T] t36 = true := rfl
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,F,T] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,F] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t37 : ShortTree := (PL 4 0)
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F,T] t37 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t37
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t37_ok
private def t38 : ShortTree := (PL 4 0)
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T,T] t38 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t38
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_373 1 T [T] t26 = true := checkShortTree_node_of h27_ok t28_ok t38_ok
private def t24 : ShortTree := SN none t25 t26
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_373 1 T [] t24 = true := checkShortTree_node_of rfl t25_ok t26_ok
private theorem st_373_ok : ∃ st mv, certSigmaS1Tbl.get 373 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_373) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t24) rfl (checkSigmaMove_freeze_of rfl rfl t24_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 374 sl2 = true := rfl

private def st_375 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h41 : HereWit := (DF 4)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_375 1 [F] h41 = true := rfl
private def h43 : HereWit := (DF 4)
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_375 1 [F,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,F,F] t44 = true := rfl
private def h46 : HereWit := (DF 4)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_375 1 [F,F,T] h46 = true := rfl
private def t47 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 245 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,F,T,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,F,T,T] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t49 : ShortTree := (PL 4 0)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F,T] t49 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t49
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_375 1 T [F] t40 = true := checkShortTree_node_of h41_ok t42_ok t49_ok
private def t50 : ShortTree := (PL 4 0)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_375 1 T [T] t50 = true := rfl
private def t39 : ShortTree := SN none t40 t50
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_375 1 T [] t39 = true := checkShortTree_node_of rfl t40_ok t50_ok
private theorem st_375_ok : ∃ st mv, certSigmaS1Tbl.get 375 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_375) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t39) rfl (checkSigmaMove_freeze_of rfl rfl t39_ok)

private def st_376 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T,T])] 1)
private def t51 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_376 1 T [] t51 = true := rfl
private theorem st_376_ok : ∃ st mv, certSigmaS1Tbl.get 376 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_376) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t51) rfl (checkSigmaMove_freeze_of rfl rfl t51_ok)

private def st_377 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t52 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_377 1 T [] t52 = true := rfl
private theorem st_377_ok : ∃ st mv, certSigmaS1Tbl.get 377 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_377) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t52) rfl (checkSigmaMove_freeze_of rfl rfl t52_ok)

private def st_378 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F])] 1)
private def t53 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_378 1 T [] t53 = true := rfl
private theorem st_378_ok : ∃ st mv, certSigmaS1Tbl.get 378 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_378) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t53) rfl (checkSigmaMove_freeze_of rfl rfl t53_ok)

private def st_379 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T])] 1)
private def t54 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 380 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_379 1 T [] t54 = true := rfl
private theorem st_379_ok : ∃ st mv, certSigmaS1Tbl.get 379 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_379) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 380 sl3 = true := rfl

private def st_381 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T])] 1)
private def t55 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 282 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0)))
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_381 1 F [] t55 = true := rfl
private theorem st_381_ok : ∃ st mv, certSigmaS1Tbl.get 381 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_381) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t55) rfl (checkSigmaMove_freeze_of rfl rfl t55_ok)

private def st_382 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F])] 1)
private def t56 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 370 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0)))
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_382 1 F [] t56 = true := rfl
private theorem st_382_ok : ∃ st mv, certSigmaS1Tbl.get 382 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_382) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t56) rfl (checkSigmaMove_freeze_of rfl rfl t56_ok)

private def st_383 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t57 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 384 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0)))
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_383 1 F [] t57 = true := rfl
private theorem st_383_ok : ∃ st mv, certSigmaS1Tbl.get 383 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_383) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t57) rfl (checkSigmaMove_freeze_of rfl rfl t57_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 384 sl4 = true := rfl

private def st_385 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t58 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 386 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0)))
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_385 1 F [] t58 = true := rfl
private theorem st_385_ok : ∃ st mv, certSigmaS1Tbl.get 385 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_385) (mv := MF 1 F (LS (SW 519 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t58) rfl (checkSigmaMove_freeze_of rfl rfl t58_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 520 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 386 sl5 = true := rfl

private def st_387 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T])] 1)
private def h61 : HereWit := (DF 4)
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_387 1 [F] h61 = true := rfl
private def h63 : HereWit := (DF 4)
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_387 1 [F,F] h63 = true := rfl
private def t64 : ShortTree := PF
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,F] t64 = true := rfl
private def h66 : HereWit := (DF 4)
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_387 1 [F,F,T] h66 = true := rfl
private def h68 : HereWit := (DF 4)
private theorem h68_ok : checkHereWit certSigmaS1Tbl st_387 1 [F,F,T,F] h68 = true := rfl
private def t69 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 218 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 230 0 2 0 0 [4,0,2,1,3,5,6])))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,T,F,F] t69 = true := rfl
private def t70 : ShortTree := (PL 4 0)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,T,F,T] t70 = true := rfl
private def t67 : ShortTree := SN (some h68) t69 t70
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,T,F] t67 = true := checkShortTree_node_of h68_ok t69_ok t70_ok
private def t71 : ShortTree := (PL 4 0)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,T,T] t71 = true := rfl
private def t65 : ShortTree := SN (some h66) t67 t71
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F,T] t65 = true := checkShortTree_node_of h66_ok t67_ok t71_ok
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t72 : ShortTree := (PL 4 0)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F,T] t72 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t72
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_387 1 T [F] t60 = true := checkShortTree_node_of h61_ok t62_ok t72_ok
private def t73 : ShortTree := (PL 4 0)
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_387 1 T [T] t73 = true := rfl
private def t59 : ShortTree := SN none t60 t73
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_387 1 T [] t59 = true := checkShortTree_node_of rfl t60_ok t73_ok
private theorem st_387_ok : ∃ st mv, certSigmaS1Tbl.get 387 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_387) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t59) rfl (checkSigmaMove_freeze_of rfl rfl t59_ok)

private def st_388 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F])] 1)
private def h76 : HereWit := (DF 4)
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_388 1 [F] h76 = true := rfl
private def t77 : ShortTree := (PL 4 0)
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,F] t77 = true := rfl
private def h79 : HereWit := (DF 4)
private theorem h79_ok : checkHereWit certSigmaS1Tbl st_388 1 [F,T] h79 = true := rfl
private def h81 : HereWit := (DF 4)
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_388 1 [F,T,F] h81 = true := rfl
private def h83 : HereWit := (DF 4)
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_388 1 [F,T,F,F] h83 = true := rfl
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,F,F] t84 = true := rfl
private def h86 : HereWit := (HS (SW 306 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_388 1 [F,T,F,F,T] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 316 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,F,T,F] t87 = true := rfl
private def t88 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,F,T,T] t88 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t89 : ShortTree := (PL 4 0)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F,T] t89 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t89
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t89_ok
private def t90 : ShortTree := (PL 4 0)
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T,T] t90 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t90
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F,T] t78 = true := checkShortTree_node_of h79_ok t80_ok t90_ok
private def t75 : ShortTree := SN (some h76) t77 t78
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_388 1 T [F] t75 = true := checkShortTree_node_of h76_ok t77_ok t78_ok
private def t91 : ShortTree := (PL 4 0)
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_388 1 T [T] t91 = true := rfl
private def t74 : ShortTree := SN none t75 t91
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_388 1 T [] t74 = true := checkShortTree_node_of rfl t75_ok t91_ok
private theorem st_388_ok : ∃ st mv, certSigmaS1Tbl.get 388 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_388) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t74) rfl (checkSigmaMove_freeze_of rfl rfl t74_ok)

private def st_389 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F])] 1)
private def t93 : ShortTree := (PR 4 0)
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_389 1 F [F] t93 = true := rfl
private def h95 : HereWit := (DF 4)
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_389 1 [T] h95 = true := rfl
private def h97 : HereWit := (DF 4)
private theorem h97_ok : checkHereWit certSigmaS1Tbl st_389 1 [F,T] h97 = true := rfl
private def h99 : HereWit := (DF 4)
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_389 1 [F,F,T] h99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_389 1 F [F,F,F,T] t100 = true := rfl
private def h102 : HereWit := (HS (SW 390 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_389 1 [T,F,F,T] h102 = true := rfl
private def t103 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_389 1 F [F,T,F,F,T] t103 = true := rfl
private def t104 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 391 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_389 1 F [T,T,F,F,T] t104 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_389 1 F [T,F,F,T] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_389 1 F [F,F,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t105 : ShortTree := (PR 4 0)
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_389 1 F [T,F,T] t105 = true := rfl
private def t96 : ShortTree := SN (some h97) t98 t105
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_389 1 F [F,T] t96 = true := checkShortTree_node_of h97_ok t98_ok t105_ok
private def t106 : ShortTree := (PR 4 0)
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_389 1 F [T,T] t106 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t106
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_389 1 F [T] t94 = true := checkShortTree_node_of h95_ok t96_ok t106_ok
private def t92 : ShortTree := SN none t93 t94
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_389 1 F [] t92 = true := checkShortTree_node_of rfl t93_ok t94_ok
private theorem st_389_ok : ∃ st mv, certSigmaS1Tbl.get 389 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_389) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t92) rfl (checkSigmaMove_freeze_of rfl rfl t92_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 390 sl6 = true := rfl

private def st_392 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T])] 1)
private def t108 : ShortTree := (PR 4 0)
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_392 1 F [F] t108 = true := rfl
private def h110 : HereWit := (DF 4)
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_392 1 [T] h110 = true := rfl
private def h112 : HereWit := (DF 4)
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_392 1 [F,T] h112 = true := rfl
private def h114 : HereWit := (HS (SW 204 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_392 1 [F,F,T] h114 = true := rfl
private def t115 : ShortTree := PF
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_392 1 F [F,F,F,T] t115 = true := rfl
private def h117 : HereWit := (DF 4)
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_392 1 [T,F,F,T] h117 = true := rfl
private def t118 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_392 1 F [F,T,F,F,T] t118 = true := rfl
private def t119 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 252 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_392 1 F [T,T,F,F,T] t119 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_392 1 F [T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_392 1 F [F,F,T] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t120 : ShortTree := (PR 4 0)
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_392 1 F [T,F,T] t120 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t120
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_392 1 F [F,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t120_ok
private def t121 : ShortTree := (PR 4 0)
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_392 1 F [T,T] t121 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t121
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_392 1 F [T] t109 = true := checkShortTree_node_of h110_ok t111_ok t121_ok
private def t107 : ShortTree := SN none t108 t109
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_392 1 F [] t107 = true := checkShortTree_node_of rfl t108_ok t109_ok
private theorem st_392_ok : ∃ st mv, certSigmaS1Tbl.get 392 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_392) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t107) rfl (checkSigmaMove_freeze_of rfl rfl t107_ok)

private def st_393 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 1)
private def t123 : ShortTree := (PR 4 0)
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_393 1 F [F] t123 = true := rfl
private def h125 : HereWit := (DF 4)
private theorem h125_ok : checkHereWit certSigmaS1Tbl st_393 1 [T] h125 = true := rfl
private def h127 : HereWit := (HS (SW 292 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h127_ok : checkHereWit certSigmaS1Tbl st_393 1 [F,T] h127 = true := rfl
private def h129 : HereWit := (DF 4)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_393 1 [F,F,T] h129 = true := rfl
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_393 1 F [F,F,F,T] t130 = true := rfl
private def h132 : HereWit := (DF 4)
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_393 1 [T,F,F,T] h132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_393 1 F [F,T,F,F,T] t133 = true := rfl
private def t134 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 339 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_393 1 F [T,T,F,F,T] t134 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_393 1 F [T,F,F,T] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_393 1 F [F,F,T] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t135 : ShortTree := (PR 4 0)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_393 1 F [T,F,T] t135 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t135
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_393 1 F [F,T] t126 = true := checkShortTree_node_of h127_ok t128_ok t135_ok
private def t136 : ShortTree := (PR 4 0)
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_393 1 F [T,T] t136 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t136
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_393 1 F [T] t124 = true := checkShortTree_node_of h125_ok t126_ok t136_ok
private def t122 : ShortTree := SN none t123 t124
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_393 1 F [] t122 = true := checkShortTree_node_of rfl t123_ok t124_ok
private theorem st_393_ok : ∃ st mv, certSigmaS1Tbl.get 393 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_393) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t122) rfl (checkSigmaMove_freeze_of rfl rfl t122_ok)

private def st_394 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def t138 : ShortTree := (PR 4 0)
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_394 1 F [F] t138 = true := rfl
private def h140 : HereWit := (HS (SW 395 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h140_ok : checkHereWit certSigmaS1Tbl st_394 1 [T] h140 = true := rfl
private def h142 : HereWit := (DF 4)
private theorem h142_ok : checkHereWit certSigmaS1Tbl st_394 1 [F,T] h142 = true := rfl
private def h144 : HereWit := (DF 4)
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_394 1 [F,F,T] h144 = true := rfl
private def t145 : ShortTree := PF
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_394 1 F [F,F,F,T] t145 = true := rfl
private def h147 : HereWit := (DF 4)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_394 1 [T,F,F,T] h147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_394 1 F [F,T,F,F,T] t148 = true := rfl
private def t149 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 396 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_394 1 F [T,T,F,F,T] t149 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_394 1 F [T,F,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_394 1 F [F,F,T] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t150 : ShortTree := (PR 4 0)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_394 1 F [T,F,T] t150 = true := rfl
private def t141 : ShortTree := SN (some h142) t143 t150
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_394 1 F [F,T] t141 = true := checkShortTree_node_of h142_ok t143_ok t150_ok
private def t151 : ShortTree := (PR 4 0)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_394 1 F [T,T] t151 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t151
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_394 1 F [T] t139 = true := checkShortTree_node_of h140_ok t141_ok t151_ok
private def t137 : ShortTree := SN none t138 t139
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_394 1 F [] t137 = true := checkShortTree_node_of rfl t138_ok t139_ok
private theorem st_394_ok : ∃ st mv, certSigmaS1Tbl.get 394 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_394) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 395 sl7 = true := rfl

private def st_397 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T] [T])] 1)
private def lst_397 : SState := ⟨st_397.frags, setBit4 st_397.lmask 1⟩
private def d152_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 7 d152_tl = true := rfl
private def d153_tl : List DesubTree := [(DG 2 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)])]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl lst_397 (A0.setS 0 6) 1 F 4 d153_tl = true := rfl
private def d154 : DesubTree := (DG 2 1)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl lst_397 ((A0.setS 0 6).setP 1 3) d154 = true := rfl
private def d153_l3 : List DesubTree := d154 :: d153_tl
private theorem d153_l3_ok : checkDesubChildren certSigmaS1Tbl lst_397 (A0.setS 0 6) 1 F 3 d153_l3 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d155 : DesubTree := (DG 2 1)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl lst_397 ((A0.setS 0 6).setP 1 2) d155 = true := rfl
private def d153_l2 : List DesubTree := d155 :: d153_l3
private theorem d153_l2_ok : checkDesubChildren certSigmaS1Tbl lst_397 (A0.setS 0 6) 1 F 2 d153_l2 = true := checkDesubChildren_cons_of d155_ok d153_l3_ok
private def d156 : DesubTree := (DG 2 1)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl lst_397 ((A0.setS 0 6).setP 1 1) d156 = true := rfl
private def d153_l1 : List DesubTree := d156 :: d153_l2
private theorem d153_l1_ok : checkDesubChildren certSigmaS1Tbl lst_397 (A0.setS 0 6) 1 F 1 d153_l1 = true := checkDesubChildren_cons_of d156_ok d153_l2_ok
private def d157 : DesubTree := (DG 2 1)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl lst_397 ((A0.setS 0 6).setP 1 0) d157 = true := rfl
private def d153_l0 : List DesubTree := d157 :: d153_l1
private theorem d153_l0_ok : checkDesubChildren certSigmaS1Tbl lst_397 (A0.setS 0 6) 1 F 0 d153_l0 = true := checkDesubChildren_cons_of d157_ok d153_l1_ok
private def d153 : DesubTree := BP 1 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 6) d153 = true := checkDesubTree_branchP_of rfl d153_l0_ok
private def d152_l6 : List DesubTree := d153 :: d152_tl
private theorem d152_l6_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 6 d152_l6 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 5) d158 = true := rfl
private def d152_l5 : List DesubTree := d158 :: d152_l6
private theorem d152_l5_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 5 d152_l5 = true := checkDesubChildren_cons_of d158_ok d152_l6_ok
private def d159 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d159_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 4) d159 = true := rfl
private def d152_l4 : List DesubTree := d159 :: d152_l5
private theorem d152_l4_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 4 d152_l4 = true := checkDesubChildren_cons_of d159_ok d152_l5_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 3) d160 = true := rfl
private def d152_l3 : List DesubTree := d160 :: d152_l4
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 3 d152_l3 = true := checkDesubChildren_cons_of d160_ok d152_l4_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 2) d161 = true := rfl
private def d152_l2 : List DesubTree := d161 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 2 d152_l2 = true := checkDesubChildren_cons_of d161_ok d152_l3_ok
private def d162 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)])
private theorem d162_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 1) d162 = true := rfl
private def d152_l1 : List DesubTree := d162 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 1 d152_l1 = true := checkDesubChildren_cons_of d162_ok d152_l2_ok
private def d163 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d163_ok : checkDesubTree certSigmaS1Tbl lst_397 (A0.setS 0 0) d163 = true := rfl
private def d152_l0 : List DesubTree := d163 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl lst_397 A0 0 T 0 d152_l0 = true := checkDesubChildren_cons_of d163_ok d152_l1_ok
private def d152 : DesubTree := BS 0 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl lst_397 A0 d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private def h166 : HereWit := (HS (SW 185 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h166_ok : checkHereWit certSigmaS1Tbl st_397 1 [F] h166 = true := rfl
private def h168 : HereWit := (HS (SW 194 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h168_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,F] h168 = true := rfl
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,F] t169 = true := rfl
private def h171 : HereWit := (HS (SW 202 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,F,T] h171 = true := rfl
private def h173 : HereWit := (DF 6)
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,F,T,F] h173 = true := rfl
private def t174 : ShortTree := (SN (some (DF 6)) PF (SN (some (HS (SW 217 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 6))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF)) PF) PF)))
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,T,F,F] t174 = true := rfl
private def t175 : ShortTree := (SN (some (HS (SW 238 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 265 0 2 0 0 [4,0,2,1,3,5,6]))) PF) PF))) PF) PF))
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,T,F,T] t175 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def t176 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 271 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SL (DF 6))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,T,T] t176 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t176
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t176_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def h178 : HereWit := (DF 6)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,T] h178 = true := rfl
private def t179 : ShortTree := (PL 4 0)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,F] t179 = true := rfl
private def h181 : HereWit := (DF 4)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,T,T] h181 = true := rfl
private def h183 : HereWit := (DF 4)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_397 1 [F,T,T,F] h183 = true := rfl
private def t184 : ShortTree := (SN (some (HS (SW 358 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 6))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 395 0 2 0 0 [4,0,2,1,3,5,6]))) PF) PF)) PF) PF)))
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,T,F,F] t184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,T,F,T] t185 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,T,F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,T,T] t186 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t186
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t186_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t165 : ShortTree := SN (some h166) t167 t177
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_397 1 T [F] t165 = true := checkShortTree_node_of h166_ok t167_ok t177_ok
private def h188 : HereWit := (DF 4)
private theorem h188_ok : checkHereWit certSigmaS1Tbl st_397 1 [T] h188 = true := rfl
private def h190 : HereWit := (DF 4)
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_397 1 [T,F] h190 = true := rfl
private def h192 : HereWit := (HS (SW 398 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h192_ok : checkHereWit certSigmaS1Tbl st_397 1 [T,F,F] h192 = true := rfl
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,F] t193 = true := rfl
private def h195 : HereWit := (DF 6)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_397 1 [T,F,F,T] h195 = true := rfl
private def h197 : HereWit := (HS (SW 399 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_397 1 [T,F,F,T,F] h197 = true := rfl
private def t198 : ShortTree := (SN (some (HS (SW 400 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)))
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,T,F,F] t198 = true := rfl
private def t199 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,T,F,T] t199 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,T,F] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t200 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (DF 6)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,T,T] t200 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t200
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F,T] t194 = true := checkShortTree_node_of h195_ok t196_ok t200_ok
private def t191 : ShortTree := SN (some h192) t193 t194
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,F] t191 = true := checkShortTree_node_of h192_ok t193_ok t194_ok
private def t201 : ShortTree := (PL 4 0)
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F,T] t201 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t201
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,F] t189 = true := checkShortTree_node_of h190_ok t191_ok t201_ok
private def t202 : ShortTree := (PL 4 0)
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T,T] t202 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t202
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_397 1 T [T] t187 = true := checkShortTree_node_of h188_ok t189_ok t202_ok
private def t164 : ShortTree := SN none t165 t187
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_397 1 T [] t164 = true := checkShortTree_node_of rfl t165_ok t187_ok
private theorem st_397_ok : ∃ st mv, certSigmaS1Tbl.get 397 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_397) (mv := MF 1 T (LD d152) t164) rfl (checkSigmaMove_freeze_of rfl d152_ok t164_ok)

private def st_398 : SState := (SS [(SF [0] [] [T] [T]),(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1] [] [T,F,F] [T,F,F])] 0)
private def t204 : ShortTree := (PL 1 0)
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_398 0 T [F] t204 = true := rfl
private def h206 : HereWit := (DF 0)
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_398 0 [T] h206 = true := rfl
private def h208 : HereWit := (DF 0)
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_398 0 [T,F] h208 = true := rfl
private def h210 : HereWit := (DF 1)
private theorem h210_ok : checkHereWit certSigmaS1Tbl st_398 0 [T,F,F] h210 = true := rfl
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,F,F] t211 = true := rfl
private def h213 : HereWit := (DF 2)
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_398 0 [T,F,F,T] h213 = true := rfl
private def t214 : ShortTree := (SN (some (DF 1)) (PL 1 0) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,F,T,F] t214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (PL 1 0))) PF) PF)) PF) PF)
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,F,T,T] t215 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t215
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,F,T] t212 = true := checkShortTree_node_of h213_ok t214_ok t215_ok
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,F] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def t216 : ShortTree := (PL 0 0)
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F,T] t216 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t216
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t216_ok
private def t217 : ShortTree := (PL 0 0)
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T,T] t217 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t217
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_398 0 T [T] t205 = true := checkShortTree_node_of h206_ok t207_ok t217_ok
private def t203 : ShortTree := SN none t204 t205
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_398 0 T [] t203 = true := checkShortTree_node_of rfl t204_ok t205_ok
private theorem st_398_ok : ∃ st mv, certSigmaS1Tbl.get 398 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_398) (mv := MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 1),(DG 2 0),(DR 1),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) t203) rfl (checkSigmaMove_freeze_of rfl rfl t203_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 399 sl8 = true := rfl

private def st_401 : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F] [T,F])] 1)
private def lst_401 : SState := ⟨st_401.frags, setBit4 st_401.lmask 1⟩
private def d218_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS1Tbl lst_401 A0 0 T 2 d218_tl = true := rfl
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl lst_401 (A0.setS 0 1) d219 = true := rfl
private def d218_l1 : List DesubTree := d219 :: d218_tl
private theorem d218_l1_ok : checkDesubChildren certSigmaS1Tbl lst_401 A0 0 T 1 d218_l1 = true := checkDesubChildren_cons_of d219_ok d218_tl_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl lst_401 (A0.setS 0 0) d220 = true := rfl
private def d218_l0 : List DesubTree := d220 :: d218_l1
private theorem d218_l0_ok : checkDesubChildren certSigmaS1Tbl lst_401 A0 0 T 0 d218_l0 = true := checkDesubChildren_cons_of d220_ok d218_l1_ok
private def d218 : DesubTree := BS 0 d218_l0
private theorem d218_ok : checkDesubTree certSigmaS1Tbl lst_401 A0 d218 = true := checkDesubTree_branchS_of rfl d218_l0_ok
private def h223 : HereWit := (HS (SW 178 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_401 1 [F] h223 = true := rfl
private def t224 : ShortTree := (PL 4 0)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,F] t224 = true := rfl
private def h226 : HereWit := (HS (SW 290 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_401 1 [F,T] h226 = true := rfl
private def h228 : HereWit := (DF 4)
private theorem h228_ok : checkHereWit certSigmaS1Tbl st_401 1 [F,T,F] h228 = true := rfl
private def h230 : HereWit := (DF 6)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_401 1 [F,T,F,F] h230 = true := rfl
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,F,F] t231 = true := rfl
private def h233 : HereWit := (HS (SW 305 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_401 1 [F,T,F,F,T] h233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,F,T,F] t234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,F,T,T] t235 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,F,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t236 : ShortTree := (SN (some (HS (SW 328 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 351 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) PF) PF))
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F,T] t236 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t236
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t236_ok
private def t237 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 359 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T,T] t237 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t237
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F,T] t225 = true := checkShortTree_node_of h226_ok t227_ok t237_ok
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_401 1 T [F] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def h239 : HereWit := (DF 6)
private theorem h239_ok : checkHereWit certSigmaS1Tbl st_401 1 [T] h239 = true := rfl
private def t240 : ShortTree := (PL 4 0)
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,F] t240 = true := rfl
private def h242 : HereWit := (DF 4)
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_401 1 [T,T] h242 = true := rfl
private def h244 : HereWit := (DF 4)
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_401 1 [T,T,F] h244 = true := rfl
private def h246 : HereWit := (HS (SW 402 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h246_ok : checkHereWit certSigmaS1Tbl st_401 1 [T,T,F,F] h246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,F,F,F] t247 = true := rfl
private def t248 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 403 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,F,F,T] t248 = true := rfl
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,F,F] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,F,T] t249 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t249
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t249_ok
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T,T] t250 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t250
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t250_ok
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_401 1 T [T] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t221 : ShortTree := SN none t222 t238
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_401 1 T [] t221 = true := checkShortTree_node_of rfl t222_ok t238_ok
private theorem st_401_ok : ∃ st mv, certSigmaS1Tbl.get 401 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_401) (mv := MF 1 T (LD d218) t221) rfl (checkSigmaMove_freeze_of rfl d218_ok t221_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 402 sl9 = true := rfl

private def st_404 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F] [T,F,F])] 1)
private def lst_404 : SState := ⟨st_404.frags, setBit4 st_404.lmask 1⟩
private def d251_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d251_tl_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 7 d251_tl = true := rfl
private def d252_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])]
private theorem d252_tl_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 6 d252_tl = true := rfl
private def d253 : DesubTree := (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])
private theorem d253_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 5) d253 = true := rfl
private def d252_l5 : List DesubTree := d253 :: d252_tl
private theorem d252_l5_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 5 d252_l5 = true := checkDesubChildren_cons_of d253_ok d252_tl_ok
private def d254 : DesubTree := (DG 2 1)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 4) d254 = true := rfl
private def d252_l4 : List DesubTree := d254 :: d252_l5
private theorem d252_l4_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 4 d252_l4 = true := checkDesubChildren_cons_of d254_ok d252_l5_ok
private def d255 : DesubTree := (DG 2 1)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 3) d255 = true := rfl
private def d252_l3 : List DesubTree := d255 :: d252_l4
private theorem d252_l3_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 3 d252_l3 = true := checkDesubChildren_cons_of d255_ok d252_l4_ok
private def d256 : DesubTree := (DG 2 1)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 2) d256 = true := rfl
private def d252_l2 : List DesubTree := d256 :: d252_l3
private theorem d252_l2_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 2 d252_l2 = true := checkDesubChildren_cons_of d256_ok d252_l3_ok
private def d257 : DesubTree := (DG 2 1)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 1) d257 = true := rfl
private def d252_l1 : List DesubTree := d257 :: d252_l2
private theorem d252_l1_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 1 d252_l1 = true := checkDesubChildren_cons_of d257_ok d252_l2_ok
private def d258 : DesubTree := (DG 2 1)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl lst_404 ((A0.setS 0 6).setP 1 0) d258 = true := rfl
private def d252_l0 : List DesubTree := d258 :: d252_l1
private theorem d252_l0_ok : checkDesubChildren certSigmaS1Tbl lst_404 (A0.setS 0 6) 1 F 0 d252_l0 = true := checkDesubChildren_cons_of d258_ok d252_l1_ok
private def d252 : DesubTree := BP 1 d252_l0
private theorem d252_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 6) d252 = true := checkDesubTree_branchP_of rfl d252_l0_ok
private def d251_l6 : List DesubTree := d252 :: d251_tl
private theorem d251_l6_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 6 d251_l6 = true := checkDesubChildren_cons_of d252_ok d251_tl_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 5) d259 = true := rfl
private def d251_l5 : List DesubTree := d259 :: d251_l6
private theorem d251_l5_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 5 d251_l5 = true := checkDesubChildren_cons_of d259_ok d251_l6_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 4) d260 = true := rfl
private def d251_l4 : List DesubTree := d260 :: d251_l5
private theorem d251_l4_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 4 d251_l4 = true := checkDesubChildren_cons_of d260_ok d251_l5_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 3) d261 = true := rfl
private def d251_l3 : List DesubTree := d261 :: d251_l4
private theorem d251_l3_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 3 d251_l3 = true := checkDesubChildren_cons_of d261_ok d251_l4_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 2) d262 = true := rfl
private def d251_l2 : List DesubTree := d262 :: d251_l3
private theorem d251_l2_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 2 d251_l2 = true := checkDesubChildren_cons_of d262_ok d251_l3_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 1) d263 = true := rfl
private def d251_l1 : List DesubTree := d263 :: d251_l2
private theorem d251_l1_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 1 d251_l1 = true := checkDesubChildren_cons_of d263_ok d251_l2_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl lst_404 (A0.setS 0 0) d264 = true := rfl
private def d251_l0 : List DesubTree := d264 :: d251_l1
private theorem d251_l0_ok : checkDesubChildren certSigmaS1Tbl lst_404 A0 0 T 0 d251_l0 = true := checkDesubChildren_cons_of d264_ok d251_l1_ok
private def d251 : DesubTree := BS 0 d251_l0
private theorem d251_ok : checkDesubTree certSigmaS1Tbl lst_404 A0 d251 = true := checkDesubTree_branchS_of rfl d251_l0_ok
private def t266 : ShortTree := (PL 4 0)
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_404 1 T [F] t266 = true := rfl
private def h268 : HereWit := (HS (SW 398 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_404 1 [T] h268 = true := rfl
private def h270 : HereWit := (DF 4)
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_404 1 [T,F] h270 = true := rfl
private def h272 : HereWit := (DF 4)
private theorem h272_ok : checkHereWit certSigmaS1Tbl st_404 1 [T,F,F] h272 = true := rfl
private def t273 : ShortTree := PF
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,F,F] t273 = true := rfl
private def h275 : HereWit := (HS (SW 405 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h275_ok : checkHereWit certSigmaS1Tbl st_404 1 [T,F,F,T] h275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 406 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SL (DF 6))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,F,T,F] t276 = true := rfl
private def t277 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,F,T,T] t277 = true := rfl
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,F,T] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t271 : ShortTree := SN (some h272) t273 t274
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,F] t271 = true := checkShortTree_node_of h272_ok t273_ok t274_ok
private def h279 : HereWit := (HS (SW 407 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_404 1 [T,F,T] h279 = true := rfl
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,T,F] t280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 408 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF))) PF) PF)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,T,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F,T] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t269 : ShortTree := SN (some h270) t271 t278
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,F] t269 = true := checkShortTree_node_of h270_ok t271_ok t278_ok
private def t282 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 409 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T,T] t282 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t282
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_404 1 T [T] t267 = true := checkShortTree_node_of h268_ok t269_ok t282_ok
private def t265 : ShortTree := SN none t266 t267
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_404 1 T [] t265 = true := checkShortTree_node_of rfl t266_ok t267_ok
private theorem st_404_ok : ∃ st mv, certSigmaS1Tbl.get 404 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_404) (mv := MF 1 T (LD d251) t265) rfl (checkSigmaMove_freeze_of rfl d251_ok t265_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 405 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 407 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 409 sl12 = true := rfl

private def st_410 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T] [T,F,F,T])] 1)
private def lst_410 : SState := ⟨st_410.frags, setBit4 st_410.lmask 1⟩
private def d283_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d283_tl_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 5 d283_tl = true := rfl
private def d284 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d284_ok : checkDesubTree certSigmaS1Tbl lst_410 (A0.setS 0 4) d284 = true := rfl
private def d283_l4 : List DesubTree := d284 :: d283_tl
private theorem d283_l4_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 4 d283_l4 = true := checkDesubChildren_cons_of d284_ok d283_tl_ok
private def d285 : DesubTree := (DL 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl lst_410 (A0.setS 0 3) d285 = true := rfl
private def d283_l3 : List DesubTree := d285 :: d283_l4
private theorem d283_l3_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 3 d283_l3 = true := checkDesubChildren_cons_of d285_ok d283_l4_ok
private def d286 : DesubTree := (DL 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl lst_410 (A0.setS 0 2) d286 = true := rfl
private def d283_l2 : List DesubTree := d286 :: d283_l3
private theorem d283_l2_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 2 d283_l2 = true := checkDesubChildren_cons_of d286_ok d283_l3_ok
private def d287 : DesubTree := (DL 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl lst_410 (A0.setS 0 1) d287 = true := rfl
private def d283_l1 : List DesubTree := d287 :: d283_l2
private theorem d283_l1_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 1 d283_l1 = true := checkDesubChildren_cons_of d287_ok d283_l2_ok
private def d288 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl lst_410 (A0.setS 0 0) d288 = true := rfl
private def d283_l0 : List DesubTree := d288 :: d283_l1
private theorem d283_l0_ok : checkDesubChildren certSigmaS1Tbl lst_410 A0 0 T 0 d283_l0 = true := checkDesubChildren_cons_of d288_ok d283_l1_ok
private def d283 : DesubTree := BS 0 d283_l0
private theorem d283_ok : checkDesubTree certSigmaS1Tbl lst_410 A0 d283 = true := checkDesubTree_branchS_of rfl d283_l0_ok
private def h291 : HereWit := (DF 4)
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_410 1 [F] h291 = true := rfl
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_410 1 [F,F] h293 = true := rfl
private def t294 : ShortTree := PF
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,F,F] t294 = true := rfl
private def h296 : HereWit := (HS (SW 405 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_410 1 [T,F,F] h296 = true := rfl
private def t297 : ShortTree := (PR 4 0)
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,T,F,F] t297 = true := rfl
private def t298 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 390 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF)) PF))) (PR 4 0)) PF)
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,T,F,F] t298 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,F,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t299 : ShortTree := (PR 4 0)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,F] t299 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t299
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F] t290 = true := checkShortTree_node_of h291_ok t292_ok t299_ok
private def h301 : HereWit := (DF 4)
private theorem h301_ok : checkHereWit certSigmaS1Tbl st_410 1 [T] h301 = true := rfl
private def h303 : HereWit := (HS (SW 294 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_410 1 [F,T] h303 = true := rfl
private def h305 : HereWit := (HS (SW 203 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h305_ok : checkHereWit certSigmaS1Tbl st_410 1 [F,F,T] h305 = true := rfl
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,F,F,T] t306 = true := rfl
private def h308 : HereWit := (DF 4)
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_410 1 [T,F,F,T] h308 = true := rfl
private def t309 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,T,F,F,T] t309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 251 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF)) PF)
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,T,F,F,T] t310 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t310
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,F,F,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t310_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,F,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t311 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF)) PF))) PF) PF)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,F,T] t311 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t311
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_410 1 F [F,T] t302 = true := checkShortTree_node_of h303_ok t304_ok t311_ok
private def t312 : ShortTree := (PR 4 0)
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T,T] t312 = true := rfl
private def t300 : ShortTree := SN (some h301) t302 t312
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_410 1 F [T] t300 = true := checkShortTree_node_of h301_ok t302_ok t312_ok
private def t289 : ShortTree := SN none t290 t300
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_410 1 F [] t289 = true := checkShortTree_node_of rfl t290_ok t300_ok
private theorem st_410_ok : ∃ st mv, certSigmaS1Tbl.get 410 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_410) (mv := MF 1 F (LD d283) t289) rfl (checkSigmaMove_freeze_of rfl d283_ok t289_ok)

private def st_411 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T,F])] 1)
private def h315 : HereWit := (DF 4)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_411 1 [F] h315 = true := rfl
private def t316 : ShortTree := (PL 4 0)
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_411 1 T [F,F] t316 = true := rfl
private def h318 : HereWit := (HS (SW 291 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h318_ok : checkHereWit certSigmaS1Tbl st_411 1 [F,T] h318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 338 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_411 1 T [F,T,F] t319 = true := rfl
private def t320 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_411 1 T [F,T,T] t320 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_411 1 T [F,T] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_411 1 T [F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def h322 : HereWit := (HS (SW 399 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h322_ok : checkHereWit certSigmaS1Tbl st_411 1 [T] h322 = true := rfl
private def t323 : ShortTree := (PL 4 0)
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,F] t323 = true := rfl
private def h325 : HereWit := (DF 4)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_411 1 [T,T] h325 = true := rfl
private def h327 : HereWit := (DF 4)
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_411 1 [T,T,F] h327 = true := rfl
private def h329 : HereWit := (DF 4)
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_411 1 [T,T,F,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,F,F,F] t330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 412 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,F,F,T] t331 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,F,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,F,T] t332 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t332
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t332_ok
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T,T] t333 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t333
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T,T] t324 = true := checkShortTree_node_of h325_ok t326_ok t333_ok
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_411 1 T [T] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t313 : ShortTree := SN none t314 t321
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_411 1 T [] t313 = true := checkShortTree_node_of rfl t314_ok t321_ok
private theorem st_411_ok : ∃ st mv, certSigmaS1Tbl.get 411 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_411) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t313) rfl (checkSigmaMove_freeze_of rfl rfl t313_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 1)) (PL 0 0) (PL 1 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 412 sl13 = true := rfl

private def st_413 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F,F])] 1)
private def t335 : ShortTree := (PR 4 0)
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_413 1 F [F] t335 = true := rfl
private def h337 : HereWit := (HS (SW 400 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h337_ok : checkHereWit certSigmaS1Tbl st_413 1 [T] h337 = true := rfl
private def h339 : HereWit := (DF 4)
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_413 1 [F,T] h339 = true := rfl
private def h341 : HereWit := (DF 4)
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_413 1 [F,F,T] h341 = true := rfl
private def t342 : ShortTree := PF
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_413 1 F [F,F,F,T] t342 = true := rfl
private def h344 : HereWit := (DF 4)
private theorem h344_ok : checkHereWit certSigmaS1Tbl st_413 1 [T,F,F,T] h344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_413 1 F [F,T,F,F,T] t345 = true := rfl
private def t346 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 414 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_413 1 F [T,T,F,F,T] t346 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_413 1 F [T,F,F,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_413 1 F [F,F,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t347 : ShortTree := (PR 4 0)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_413 1 F [T,F,T] t347 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t347
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_413 1 F [F,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t347_ok
private def t348 : ShortTree := (PR 4 0)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_413 1 F [T,T] t348 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t348
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_413 1 F [T] t336 = true := checkShortTree_node_of h337_ok t338_ok t348_ok
private def t334 : ShortTree := SN none t335 t336
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_413 1 F [] t334 = true := checkShortTree_node_of rfl t335_ok t336_ok
private theorem st_413_ok : ∃ st mv, certSigmaS1Tbl.get 413 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_413) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t334) rfl (checkSigmaMove_freeze_of rfl rfl t334_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 414 sl14 = true := rfl

private def st_415 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 1)
private def t350 : ShortTree := (PR 4 0)
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_415 1 F [F] t350 = true := rfl
private def h352 : HereWit := (DF 4)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_415 1 [T] h352 = true := rfl
private def h354 : HereWit := (DF 4)
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_415 1 [F,T] h354 = true := rfl
private def h356 : HereWit := (DF 4)
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_415 1 [F,F,T] h356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_415 1 F [F,F,F,T] t357 = true := rfl
private def h359 : HereWit := (DF 4)
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_415 1 [T,F,F,T] h359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_415 1 F [F,T,F,F,T] t360 = true := rfl
private def t361 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 363 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (HS (SW 386 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) PF) PF)) PF)
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_415 1 F [T,T,F,F,T] t361 = true := rfl
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_415 1 F [T,F,F,T] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_415 1 F [F,F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def t362 : ShortTree := (PR 4 0)
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_415 1 F [T,F,T] t362 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t362
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_415 1 F [F,T] t353 = true := checkShortTree_node_of h354_ok t355_ok t362_ok
private def t363 : ShortTree := (PR 4 0)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_415 1 F [T,T] t363 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t363
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_415 1 F [T] t351 = true := checkShortTree_node_of h352_ok t353_ok t363_ok
private def t349 : ShortTree := SN none t350 t351
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_415 1 F [] t349 = true := checkShortTree_node_of rfl t350_ok t351_ok
private theorem st_415_ok : ∃ st mv, certSigmaS1Tbl.get 415 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_415) (mv := MF 1 F (LS (SW 521 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t349) rfl (checkSigmaMove_freeze_of rfl rfl t349_ok)

private def st_416 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F])] 1)
private def t365 : ShortTree := (PL 4 0)
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_416 1 T [F] t365 = true := rfl
private def h367 : HereWit := (DF 4)
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_416 1 [T] h367 = true := rfl
private def t368 : ShortTree := (PL 4 0)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,F] t368 = true := rfl
private def h370 : HereWit := (DF 4)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_416 1 [T,T] h370 = true := rfl
private def h372 : HereWit := (DF 4)
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_416 1 [T,T,F] h372 = true := rfl
private def h374 : HereWit := (DF 4)
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_416 1 [T,T,F,F] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,F,F,F] t375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 417 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,F,F,T] t376 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,F,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,F,T] t377 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t377
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,F] t371 = true := checkShortTree_node_of h372_ok t373_ok t377_ok
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T,T] t378 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t378
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t378_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_416 1 T [T] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t364 : ShortTree := SN none t365 t366
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_416 1 T [] t364 = true := checkShortTree_node_of rfl t365_ok t366_ok
private theorem st_416_ok : ∃ st mv, certSigmaS1Tbl.get 416 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_416) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t364) rfl (checkSigmaMove_freeze_of rfl rfl t364_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 417 sl15 = true := rfl

private def st_418 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T])] 1)
private def t380 : ShortTree := (PL 4 0)
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_418 1 T [F] t380 = true := rfl
private def h382 : HereWit := (DF 4)
private theorem h382_ok : checkHereWit certSigmaS1Tbl st_418 1 [T] h382 = true := rfl
private def h384 : HereWit := (DF 4)
private theorem h384_ok : checkHereWit certSigmaS1Tbl st_418 1 [T,F] h384 = true := rfl
private def h386 : HereWit := (DF 4)
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_418 1 [T,F,F] h386 = true := rfl
private def t387 : ShortTree := PF
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,F,F] t387 = true := rfl
private def h389 : HereWit := (DF 4)
private theorem h389_ok : checkHereWit certSigmaS1Tbl st_418 1 [T,F,F,T] h389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 419 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,F,T,F] t390 = true := rfl
private def t391 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 4 0) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,F,T,T] t391 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,F,T] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t392 : ShortTree := (PL 4 0)
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F,T] t392 = true := rfl
private def t383 : ShortTree := SN (some h384) t385 t392
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,F] t383 = true := checkShortTree_node_of h384_ok t385_ok t392_ok
private def t393 : ShortTree := (PL 4 0)
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T,T] t393 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t393
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_418 1 T [T] t381 = true := checkShortTree_node_of h382_ok t383_ok t393_ok
private def t379 : ShortTree := SN none t380 t381
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_418 1 T [] t379 = true := checkShortTree_node_of rfl t380_ok t381_ok
private theorem st_418_ok : ∃ st mv, certSigmaS1Tbl.get 418 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_418) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t379) rfl (checkSigmaMove_freeze_of rfl rfl t379_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 419 sl16 = true := rfl

private def st_420 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T])] 1)
private def t395 : ShortTree := (PR 4 0)
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_420 1 F [F] t395 = true := rfl
private def h397 : HereWit := (DF 4)
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_420 1 [T] h397 = true := rfl
private def h399 : HereWit := (DF 4)
private theorem h399_ok : checkHereWit certSigmaS1Tbl st_420 1 [F,T] h399 = true := rfl
private def h401 : HereWit := (DF 4)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_420 1 [F,F,T] h401 = true := rfl
private def t402 : ShortTree := PF
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_420 1 F [F,F,F,T] t402 = true := rfl
private def h404 : HereWit := (DF 4)
private theorem h404_ok : checkHereWit certSigmaS1Tbl st_420 1 [T,F,F,T] h404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_420 1 F [F,T,F,F,T] t405 = true := rfl
private def t406 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 253 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_420 1 F [T,T,F,F,T] t406 = true := rfl
private def t403 : ShortTree := SN (some h404) t405 t406
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_420 1 F [T,F,F,T] t403 = true := checkShortTree_node_of h404_ok t405_ok t406_ok
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_420 1 F [F,F,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t407 : ShortTree := (PR 4 0)
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_420 1 F [T,F,T] t407 = true := rfl
private def t398 : ShortTree := SN (some h399) t400 t407
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_420 1 F [F,T] t398 = true := checkShortTree_node_of h399_ok t400_ok t407_ok
private def t408 : ShortTree := (PR 4 0)
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_420 1 F [T,T] t408 = true := rfl
private def t396 : ShortTree := SN (some h397) t398 t408
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_420 1 F [T] t396 = true := checkShortTree_node_of h397_ok t398_ok t408_ok
private def t394 : ShortTree := SN none t395 t396
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_420 1 F [] t394 = true := checkShortTree_node_of rfl t395_ok t396_ok
private theorem st_420_ok : ∃ st mv, certSigmaS1Tbl.get 420 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_420) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t394) rfl (checkSigmaMove_freeze_of rfl rfl t394_ok)

private def st_421 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F])] 1)
private def t410 : ShortTree := (PR 4 0)
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_421 1 F [F] t410 = true := rfl
private def h412 : HereWit := (DF 4)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_421 1 [T] h412 = true := rfl
private def h414 : HereWit := (DF 4)
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_421 1 [F,T] h414 = true := rfl
private def h416 : HereWit := (DF 4)
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_421 1 [F,F,T] h416 = true := rfl
private def t417 : ShortTree := PF
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_421 1 F [F,F,F,T] t417 = true := rfl
private def h419 : HereWit := (DF 4)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_421 1 [T,F,F,T] h419 = true := rfl
private def t420 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_421 1 F [F,T,F,F,T] t420 = true := rfl
private def t421 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 340 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_421 1 F [T,T,F,F,T] t421 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t421
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_421 1 F [T,F,F,T] t418 = true := checkShortTree_node_of h419_ok t420_ok t421_ok
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_421 1 F [F,F,T] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t422 : ShortTree := (PR 4 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_421 1 F [T,F,T] t422 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t422
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_421 1 F [F,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t422_ok
private def t423 : ShortTree := (PR 4 0)
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_421 1 F [T,T] t423 = true := rfl
private def t411 : ShortTree := SN (some h412) t413 t423
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_421 1 F [T] t411 = true := checkShortTree_node_of h412_ok t413_ok t423_ok
private def t409 : ShortTree := SN none t410 t411
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_421 1 F [] t409 = true := checkShortTree_node_of rfl t410_ok t411_ok
private theorem st_421_ok : ∃ st mv, certSigmaS1Tbl.get 421 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_421) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t409) rfl (checkSigmaMove_freeze_of rfl rfl t409_ok)

private def st_422 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def t425 : ShortTree := (PR 4 0)
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_422 1 F [F] t425 = true := rfl
private def h427 : HereWit := (DF 4)
private theorem h427_ok : checkHereWit certSigmaS1Tbl st_422 1 [T] h427 = true := rfl
private def h429 : HereWit := (DF 4)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_422 1 [F,T] h429 = true := rfl
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS1Tbl st_422 1 [F,F,T] h431 = true := rfl
private def t432 : ShortTree := PF
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_422 1 F [F,F,F,T] t432 = true := rfl
private def h434 : HereWit := (DF 4)
private theorem h434_ok : checkHereWit certSigmaS1Tbl st_422 1 [T,F,F,T] h434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_422 1 F [F,T,F,F,T] t435 = true := rfl
private def t436 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 423 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_422 1 F [T,T,F,F,T] t436 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_422 1 F [T,F,F,T] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_422 1 F [F,F,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t437 : ShortTree := (PR 4 0)
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_422 1 F [T,F,T] t437 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t437
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_422 1 F [F,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t437_ok
private def t438 : ShortTree := (PR 4 0)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_422 1 F [T,T] t438 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t438
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_422 1 F [T] t426 = true := checkShortTree_node_of h427_ok t428_ok t438_ok
private def t424 : ShortTree := SN none t425 t426
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_422 1 F [] t424 = true := checkShortTree_node_of rfl t425_ok t426_ok
private theorem st_422_ok : ∃ st mv, certSigmaS1Tbl.get 422 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_422) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t424) rfl (checkSigmaMove_freeze_of rfl rfl t424_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 423 sl17 = true := rfl

private def st_424 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T])] 1)
private def t439 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_424 1 T [] t439 = true := rfl
private theorem st_424_ok : ∃ st mv, certSigmaS1Tbl.get 424 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_424) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t439) rfl (checkSigmaMove_freeze_of rfl rfl t439_ok)

private def st_425 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F] [T,F,F,T,F,F,T,T,F])] 1)
private def t440 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_425 1 T [] t440 = true := rfl
private theorem st_425_ok : ∃ st mv, certSigmaS1Tbl.get 425 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_425) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t440) rfl (checkSigmaMove_freeze_of rfl rfl t440_ok)

private def st_426 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F])] 1)
private def t441 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_426 1 T [] t441 = true := rfl
private theorem st_426_ok : ∃ st mv, certSigmaS1Tbl.get 426 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_426) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_427 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T])] 1)
private def t442 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_427 1 T [] t442 = true := rfl
private theorem st_427_ok : ∃ st mv, certSigmaS1Tbl.get 427 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_427) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def st_428 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,T,F,F,T,F])] 1)
private def t443 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_428 1 T [] t443 = true := rfl
private theorem st_428_ok : ∃ st mv, certSigmaS1Tbl.get 428 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_428) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t443) rfl (checkSigmaMove_freeze_of rfl rfl t443_ok)

private def st_429 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T])] 1)
private def t445 : ShortTree := (PL 4 0)
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_429 1 T [F] t445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS1Tbl st_429 1 [T] h447 = true := rfl
private def h449 : HereWit := (DF 4)
private theorem h449_ok : checkHereWit certSigmaS1Tbl st_429 1 [T,F] h449 = true := rfl
private def h451 : HereWit := (DF 4)
private theorem h451_ok : checkHereWit certSigmaS1Tbl st_429 1 [T,F,F] h451 = true := rfl
private def t452 : ShortTree := PF
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,F,F] t452 = true := rfl
private def h454 : HereWit := (DF 4)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_429 1 [T,F,F,T] h454 = true := rfl
private def t455 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,F,T,F] t455 = true := rfl
private def t456 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 430 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,F,T,T] t456 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,F] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t457 : ShortTree := (PL 4 0)
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F,T] t457 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t457
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,F] t448 = true := checkShortTree_node_of h449_ok t450_ok t457_ok
private def t458 : ShortTree := (PL 4 0)
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T,T] t458 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t458
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_429 1 T [T] t446 = true := checkShortTree_node_of h447_ok t448_ok t458_ok
private def t444 : ShortTree := SN none t445 t446
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_429 1 T [] t444 = true := checkShortTree_node_of rfl t445_ok t446_ok
private theorem st_429_ok : ∃ st mv, certSigmaS1Tbl.get 429 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_429) (mv := MF 1 T (LS (SW 522 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_430 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 0)
private def t460 : ShortTree := (PL 0 0)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_430 0 T [F] t460 = true := rfl
private def h462 : HereWit := (DF 0)
private theorem h462_ok : checkHereWit certSigmaS1Tbl st_430 0 [T] h462 = true := rfl
private def h464 : HereWit := (DF 0)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_430 0 [T,F] h464 = true := rfl
private def h466 : HereWit := (DF 0)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_430 0 [T,F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 0)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_430 0 [T,F,F,T] h469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,F,T,F] t470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 0))) PF) PF)) PF) PF)
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,F,T,T] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t472 : ShortTree := (PL 0 0)
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F,T] t472 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t472
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t472_ok
private def t473 : ShortTree := (PL 0 0)
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T,T] t473 = true := rfl
private def t461 : ShortTree := SN (some h462) t463 t473
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_430 0 T [T] t461 = true := checkShortTree_node_of h462_ok t463_ok t473_ok
private def t459 : ShortTree := SN none t460 t461
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_430 0 T [] t459 = true := checkShortTree_node_of rfl t460_ok t461_ok
private theorem st_430_ok : ∃ st mv, certSigmaS1Tbl.get 430 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_430) (mv := MF 0 T (LS (SW 523 0 1 0 0 [0,1,2,3,4,5,6])) t459) rfl (checkSigmaMove_freeze_of rfl rfl t459_ok)

private def st_431 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T])] 1)
private def h476 : HereWit := (DF 4)
private theorem h476_ok : checkHereWit certSigmaS1Tbl st_431 1 [F] h476 = true := rfl
private def h478 : HereWit := (DF 4)
private theorem h478_ok : checkHereWit certSigmaS1Tbl st_431 1 [F,F] h478 = true := rfl
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,F,F] t479 = true := rfl
private def h481 : HereWit := (DF 4)
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_431 1 [F,F,T] h481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 266 0 2 0 0 [4,0,2,1,3,5,6]))) PF) PF))) PF) PF)))
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,F,T,F] t482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 272 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 286 0 2 0 0 [4,0,2,1,3,5,6])))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,F,T,T] t483 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t484 : ShortTree := (PL 4 0)
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F,T] t484 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t484
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_431 1 T [F] t475 = true := checkShortTree_node_of h476_ok t477_ok t484_ok
private def t485 : ShortTree := (PL 4 0)
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_431 1 T [T] t485 = true := rfl
private def t474 : ShortTree := SN none t475 t485
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_431 1 T [] t474 = true := checkShortTree_node_of rfl t475_ok t485_ok
private theorem st_431_ok : ∃ st mv, certSigmaS1Tbl.get 431 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_431) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_432 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F])] 1)
private def h488 : HereWit := (DF 4)
private theorem h488_ok : checkHereWit certSigmaS1Tbl st_432 1 [F] h488 = true := rfl
private def t489 : ShortTree := (PL 4 0)
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_432 1 T [F,F] t489 = true := rfl
private def h491 : HereWit := (DF 4)
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_432 1 [F,T] h491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 352 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_432 1 T [F,T,F] t492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 360 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 374 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_432 1 T [F,T,T] t493 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_432 1 T [F,T] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_432 1 T [F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t494 : ShortTree := (PL 4 0)
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_432 1 T [T] t494 = true := rfl
private def t486 : ShortTree := SN none t487 t494
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_432 1 T [] t486 = true := checkShortTree_node_of rfl t487_ok t494_ok
private theorem st_432_ok : ∃ st mv, certSigmaS1Tbl.get 432 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_432) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_433 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F])] 1)
private def t496 : ShortTree := (PL 4 0)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_433 1 T [F] t496 = true := rfl
private def h498 : HereWit := (DF 4)
private theorem h498_ok : checkHereWit certSigmaS1Tbl st_433 1 [T] h498 = true := rfl
private def t499 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 434 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF))) PF) PF)))
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_433 1 T [T,F] t499 = true := rfl
private def h501 : HereWit := (DF 4)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_433 1 [T,T] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 435 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 436 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_433 1 T [T,T,F] t502 = true := rfl
private def t503 : ShortTree := PF
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_433 1 T [T,T,T] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_433 1 T [T,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_433 1 T [T] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t495 : ShortTree := SN none t496 t497
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_433 1 T [] t495 = true := checkShortTree_node_of rfl t496_ok t497_ok
private theorem st_433_ok : ∃ st mv, certSigmaS1Tbl.get 433 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_433) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t495) rfl (checkSigmaMove_freeze_of rfl rfl t495_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 434 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 436 sl19 = true := rfl

private def st_437 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 1)
private def t505 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 391 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) PF) PF)))
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_437 1 T [F] t505 = true := rfl
private def h507 : HereWit := (DF 4)
private theorem h507_ok : checkHereWit certSigmaS1Tbl st_437 1 [T] h507 = true := rfl
private def h509 : HereWit := (DF 4)
private theorem h509_ok : checkHereWit certSigmaS1Tbl st_437 1 [T,F] h509 = true := rfl
private def h511 : HereWit := (HS (SW 406 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h511_ok : checkHereWit certSigmaS1Tbl st_437 1 [T,F,F] h511 = true := rfl
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,F,F,F] t512 = true := rfl
private def t513 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 419 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,F,F,T] t513 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t513
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,F,F] t510 = true := checkShortTree_node_of h511_ok t512_ok t513_ok
private def t514 : ShortTree := (PL 4 0)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,F,T] t514 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t514
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,F] t508 = true := checkShortTree_node_of h509_ok t510_ok t514_ok
private def t515 : ShortTree := (PL 4 0)
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T,T] t515 = true := rfl
private def t506 : ShortTree := SN (some h507) t508 t515
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_437 1 T [T] t506 = true := checkShortTree_node_of h507_ok t508_ok t515_ok
private def t504 : ShortTree := SN none t505 t506
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_437 1 T [] t504 = true := checkShortTree_node_of rfl t505_ok t506_ok
private theorem st_437_ok : ∃ st mv, certSigmaS1Tbl.get 437 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_437) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t504) rfl (checkSigmaMove_freeze_of rfl rfl t504_ok)

private def st_438 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F])] 1)
private def t516 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 439 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_438 1 T [] t516 = true := rfl
private theorem st_438_ok : ∃ st mv, certSigmaS1Tbl.get 438 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_438) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t516) rfl (checkSigmaMove_freeze_of rfl rfl t516_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 1 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 439 sl20 = true := rfl

private def st_440 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 1)
private def t517 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 441 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_440 1 T [] t517 = true := rfl
private theorem st_440_ok : ∃ st mv, certSigmaS1Tbl.get 440 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_440) (mv := MF 1 T (LS (SW 524 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t517) rfl (checkSigmaMove_freeze_of rfl rfl t517_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 525 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 441 sl21 = true := rfl

private def st_442 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T])] 1)
private def h520 : HereWit := (DF 4)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_442 1 [F] h520 = true := rfl
private def h522 : HereWit := (HS (SW 199 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h522_ok : checkHereWit certSigmaS1Tbl st_442 1 [F,F] h522 = true := rfl
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,F,F] t523 = true := rfl
private def h525 : HereWit := (DF 4)
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_442 1 [F,F,T] h525 = true := rfl
private def t526 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 222 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0))
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,F,T,F] t526 = true := rfl
private def t527 : ShortTree := (PL 4 0)
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,F,T,T] t527 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,F,T] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t528 : ShortTree := (PL 4 0)
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F,T] t528 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t528
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_442 1 T [F] t519 = true := checkShortTree_node_of h520_ok t521_ok t528_ok
private def t529 : ShortTree := (PL 4 0)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_442 1 T [T] t529 = true := rfl
private def t518 : ShortTree := SN none t519 t529
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_442 1 T [] t518 = true := checkShortTree_node_of rfl t519_ok t529_ok
private theorem st_442_ok : ∃ st mv, certSigmaS1Tbl.get 442 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_442) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_443 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F])] 1)
private def h532 : HereWit := (HS (SW 183 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_443 1 [F] h532 = true := rfl
private def t533 : ShortTree := (PL 4 0)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,F] t533 = true := rfl
private def h535 : HereWit := (DF 4)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_443 1 [F,T] h535 = true := rfl
private def h537 : HereWit := (DF 4)
private theorem h537_ok : checkHereWit certSigmaS1Tbl st_443 1 [F,T,F] h537 = true := rfl
private def h539 : HereWit := (DF 4)
private theorem h539_ok : checkHereWit certSigmaS1Tbl st_443 1 [F,T,F,F] h539 = true := rfl
private def t540 : ShortTree := PF
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,F,F] t540 = true := rfl
private def h542 : HereWit := (DF 4)
private theorem h542_ok : checkHereWit certSigmaS1Tbl st_443 1 [F,T,F,F,T] h542 = true := rfl
private def t543 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 309 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,F,T,F] t543 = true := rfl
private def t544 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,F,T,T] t544 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,F,T] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,F] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t545 : ShortTree := (PL 4 0)
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F,T] t545 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t545
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,F] t536 = true := checkShortTree_node_of h537_ok t538_ok t545_ok
private def t546 : ShortTree := (PL 4 0)
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T,T] t546 = true := rfl
private def t534 : ShortTree := SN (some h535) t536 t546
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t546_ok
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_443 1 T [F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t547 : ShortTree := (PL 4 0)
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_443 1 T [T] t547 = true := rfl
private def t530 : ShortTree := SN none t531 t547
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_443 1 T [] t530 = true := checkShortTree_node_of rfl t531_ok t547_ok
private theorem st_443_ok : ∃ st mv, certSigmaS1Tbl.get 443 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_443) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def st_444 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T,T])] 1)
private def h550 : HereWit := (DF 4)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_444 1 [F] h550 = true := rfl
private def h552 : HereWit := (HS (SW 198 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h552_ok : checkHereWit certSigmaS1Tbl st_444 1 [F,F] h552 = true := rfl
private def t553 : ShortTree := PF
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_444 1 T [F,F,F] t553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_444 1 T [F,F,T] t554 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t554
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_444 1 T [F,F] t551 = true := checkShortTree_node_of h552_ok t553_ok t554_ok
private def t555 : ShortTree := (PL 4 0)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_444 1 T [F,T] t555 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t555
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_444 1 T [F] t549 = true := checkShortTree_node_of h550_ok t551_ok t555_ok
private def t556 : ShortTree := (PL 4 0)
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_444 1 T [T] t556 = true := rfl
private def t548 : ShortTree := SN none t549 t556
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_444 1 T [] t548 = true := checkShortTree_node_of rfl t549_ok t556_ok
private theorem st_444_ok : ∃ st mv, certSigmaS1Tbl.get 444 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_444) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t548) rfl (checkSigmaMove_freeze_of rfl rfl t548_ok)

private def st_445 : SState := (SS [(SF [0] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F] [T,F,F,T,T,F])] 1)
private def h559 : HereWit := (HS (SW 182 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h559_ok : checkHereWit certSigmaS1Tbl st_445 1 [F] h559 = true := rfl
private def t560 : ShortTree := (PL 4 0)
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,F] t560 = true := rfl
private def h562 : HereWit := (DF 4)
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_445 1 [F,T] h562 = true := rfl
private def h564 : HereWit := (DF 4)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_445 1 [F,T,F] h564 = true := rfl
private def h566 : HereWit := (DF 4)
private theorem h566_ok : checkHereWit certSigmaS1Tbl st_445 1 [F,T,F,F] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,F,F,F] t567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,F,F,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,F,F] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t569 : ShortTree := (PL 4 0)
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,F,T] t569 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t569
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,F] t563 = true := checkShortTree_node_of h564_ok t565_ok t569_ok
private def t570 : ShortTree := (PL 4 0)
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T,T] t570 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t570
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F,T] t561 = true := checkShortTree_node_of h562_ok t563_ok t570_ok
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_445 1 T [F] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def t571 : ShortTree := (PL 4 0)
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_445 1 T [T] t571 = true := rfl
private def t557 : ShortTree := SN none t558 t571
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_445 1 T [] t557 = true := checkShortTree_node_of rfl t558_ok t571_ok
private theorem st_445_ok : ∃ st mv, certSigmaS1Tbl.get 445 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_445) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t557) rfl (checkSigmaMove_freeze_of rfl rfl t557_ok)

private def st_446 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 1)
private def t573 : ShortTree := (PL 4 0)
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_446 1 T [F] t573 = true := rfl
private def h575 : HereWit := (DF 4)
private theorem h575_ok : checkHereWit certSigmaS1Tbl st_446 1 [T] h575 = true := rfl
private def h577 : HereWit := (DF 4)
private theorem h577_ok : checkHereWit certSigmaS1Tbl st_446 1 [T,F] h577 = true := rfl
private def h579 : HereWit := (DF 4)
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_446 1 [T,F,F] h579 = true := rfl
private def t580 : ShortTree := PF
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,F,F] t580 = true := rfl
private def h582 : HereWit := (DF 4)
private theorem h582_ok : checkHereWit certSigmaS1Tbl st_446 1 [T,F,F,T] h582 = true := rfl
private def t583 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 430 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 441 0 2 0 0 [4,0,2,1,3,5,6])))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,F,T,F] t583 = true := rfl
private def t584 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,F,T,T] t584 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t584
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,F,T] t581 = true := checkShortTree_node_of h582_ok t583_ok t584_ok
private def t578 : ShortTree := SN (some h579) t580 t581
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,F] t578 = true := checkShortTree_node_of h579_ok t580_ok t581_ok
private def t585 : ShortTree := (PL 4 0)
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F,T] t585 = true := rfl
private def t576 : ShortTree := SN (some h577) t578 t585
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,F] t576 = true := checkShortTree_node_of h577_ok t578_ok t585_ok
private def t586 : ShortTree := (PL 4 0)
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T,T] t586 = true := rfl
private def t574 : ShortTree := SN (some h575) t576 t586
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_446 1 T [T] t574 = true := checkShortTree_node_of h575_ok t576_ok t586_ok
private def t572 : ShortTree := SN none t573 t574
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_446 1 T [] t572 = true := checkShortTree_node_of rfl t573_ok t574_ok
private theorem st_446_ok : ∃ st mv, certSigmaS1Tbl.get 446 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_446) (mv := MF 1 T (LS (SW 526 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t572) rfl (checkSigmaMove_freeze_of rfl rfl t572_ok)

private def st_447 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 1)
private def h589 : HereWit := (DF 4)
private theorem h589_ok : checkHereWit certSigmaS1Tbl st_447 1 [F] h589 = true := rfl
private def h591 : HereWit := (DF 4)
private theorem h591_ok : checkHereWit certSigmaS1Tbl st_447 1 [F,F] h591 = true := rfl
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,F,F] t592 = true := rfl
private def h594 : HereWit := (DF 4)
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_447 1 [F,F,T] h594 = true := rfl
private def t595 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 239 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 257 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,F,T,F] t595 = true := rfl
private def t596 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,F,T,T] t596 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,F,T] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t590 : ShortTree := SN (some h591) t592 t593
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,F] t590 = true := checkShortTree_node_of h591_ok t592_ok t593_ok
private def t597 : ShortTree := (PL 4 0)
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F,T] t597 = true := rfl
private def t588 : ShortTree := SN (some h589) t590 t597
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_447 1 T [F] t588 = true := checkShortTree_node_of h589_ok t590_ok t597_ok
private def t598 : ShortTree := (PL 4 0)
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_447 1 T [T] t598 = true := rfl
private def t587 : ShortTree := SN none t588 t598
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_447 1 T [] t587 = true := checkShortTree_node_of rfl t588_ok t598_ok
private theorem st_447_ok : ∃ st mv, certSigmaS1Tbl.get 447 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_447) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t587) rfl (checkSigmaMove_freeze_of rfl rfl t587_ok)

private def st_448 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F])] 1)
private def h601 : HereWit := (DF 4)
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_448 1 [F] h601 = true := rfl
private def t602 : ShortTree := (PL 4 0)
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_448 1 T [F,F] t602 = true := rfl
private def h604 : HereWit := (DF 4)
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_448 1 [F,T] h604 = true := rfl
private def t605 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 329 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 344 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_448 1 T [F,T,F] t605 = true := rfl
private def t606 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_448 1 T [F,T,T] t606 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_448 1 T [F,T] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_448 1 T [F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t607 : ShortTree := (PL 4 0)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_448 1 T [T] t607 = true := rfl
private def t599 : ShortTree := SN none t600 t607
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_448 1 T [] t599 = true := checkShortTree_node_of rfl t600_ok t607_ok
private theorem st_448_ok : ∃ st mv, certSigmaS1Tbl.get 448 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_448) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t599) rfl (checkSigmaMove_freeze_of rfl rfl t599_ok)

private def st_449 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F])] 1)
private def t609 : ShortTree := (PL 4 0)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_449 1 T [F] t609 = true := rfl
private def h611 : HereWit := (DF 4)
private theorem h611_ok : checkHereWit certSigmaS1Tbl st_449 1 [T] h611 = true := rfl
private def h613 : HereWit := (DF 4)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_449 1 [T,F] h613 = true := rfl
private def t614 : ShortTree := (PL 4 0)
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,F,F] t614 = true := rfl
private def h616 : HereWit := (HS (SW 450 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h616_ok : checkHereWit certSigmaS1Tbl st_449 1 [T,F,T] h616 = true := rfl
private def t617 : ShortTree := PF
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,F,T,F] t617 = true := rfl
private def t618 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 451 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF))) PF) PF)
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,F,T,T] t618 = true := rfl
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,F,T] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t619 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T,T] t619 = true := rfl
private def t610 : ShortTree := SN (some h611) t612 t619
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_449 1 T [T] t610 = true := checkShortTree_node_of h611_ok t612_ok t619_ok
private def t608 : ShortTree := SN none t609 t610
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_449 1 T [] t608 = true := checkShortTree_node_of rfl t609_ok t610_ok
private theorem st_449_ok : ∃ st mv, certSigmaS1Tbl.get 449 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_449) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t608) rfl (checkSigmaMove_freeze_of rfl rfl t608_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 450 sl22 = true := rfl

private def st_452 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h622 : HereWit := (DF 4)
private theorem h622_ok : checkHereWit certSigmaS1Tbl st_452 1 [F] h622 = true := rfl
private def t623 : ShortTree := (PL 4 0)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,F] t623 = true := rfl
private def h625 : HereWit := (HS (SW 295 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h625_ok : checkHereWit certSigmaS1Tbl st_452 1 [F,T] h625 = true := rfl
private def t626 : ShortTree := (PL 4 0)
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,T,F] t626 = true := rfl
private def h628 : HereWit := (DF 4)
private theorem h628_ok : checkHereWit certSigmaS1Tbl st_452 1 [F,T,T] h628 = true := rfl
private def t629 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 380 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) PF)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,T,T,F] t629 = true := rfl
private def t630 : ShortTree := PF
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,T,T,T] t630 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,T,T] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F,T] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t621 : ShortTree := SN (some h622) t623 t624
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_452 1 T [F] t621 = true := checkShortTree_node_of h622_ok t623_ok t624_ok
private def t631 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_452 1 T [T] t631 = true := rfl
private def t620 : ShortTree := SN none t621 t631
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_452 1 T [] t620 = true := checkShortTree_node_of rfl t621_ok t631_ok
private theorem st_452_ok : ∃ st mv, certSigmaS1Tbl.get 452 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_452) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t620) rfl (checkSigmaMove_freeze_of rfl rfl t620_ok)

private def st_453 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t633 : ShortTree := (PL 4 0)
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_453 1 T [F] t633 = true := rfl
private def h635 : HereWit := (DF 4)
private theorem h635_ok : checkHereWit certSigmaS1Tbl st_453 1 [T] h635 = true := rfl
private def t636 : ShortTree := (PL 4 0)
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,F] t636 = true := rfl
private def h638 : HereWit := (DF 4)
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_453 1 [T,T] h638 = true := rfl
private def h640 : HereWit := (DF 4)
private theorem h640_ok : checkHereWit certSigmaS1Tbl st_453 1 [T,T,F] h640 = true := rfl
private def h642 : HereWit := (DF 4)
private theorem h642_ok : checkHereWit certSigmaS1Tbl st_453 1 [T,T,F,F] h642 = true := rfl
private def t643 : ShortTree := PF
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,F,F,F] t643 = true := rfl
private def t644 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 454 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,F,F,T] t644 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,F,F] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t645 : ShortTree := PF
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,F,T] t645 = true := rfl
private def t639 : ShortTree := SN (some h640) t641 t645
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,F] t639 = true := checkShortTree_node_of h640_ok t641_ok t645_ok
private def t646 : ShortTree := PF
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T,T] t646 = true := rfl
private def t637 : ShortTree := SN (some h638) t639 t646
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T,T] t637 = true := checkShortTree_node_of h638_ok t639_ok t646_ok
private def t634 : ShortTree := SN (some h635) t636 t637
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_453 1 T [T] t634 = true := checkShortTree_node_of h635_ok t636_ok t637_ok
private def t632 : ShortTree := SN none t633 t634
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_453 1 T [] t632 = true := checkShortTree_node_of rfl t633_ok t634_ok
private theorem st_453_ok : ∃ st mv, certSigmaS1Tbl.get 453 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_453) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t632) rfl (checkSigmaMove_freeze_of rfl rfl t632_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (PL 1 0))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 454 sl23 = true := rfl

private def st_455 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T])] 1)
private def t647 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_455 1 T [] t647 = true := rfl
private theorem st_455_ok : ∃ st mv, certSigmaS1Tbl.get 455 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_455) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t647) rfl (checkSigmaMove_freeze_of rfl rfl t647_ok)

private def st_456 : SState := (SS [(SF [0] [] [T,F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T] [T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T] [T,F,T])] 1)
private def t649 : ShortTree := (PL 4 0)
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_456 1 T [F] t649 = true := rfl
private def h651 : HereWit := (DF 4)
private theorem h651_ok : checkHereWit certSigmaS1Tbl st_456 1 [T] h651 = true := rfl
private def h653 : HereWit := (DF 4)
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_456 1 [T,F] h653 = true := rfl
private def h655 : HereWit := (HS (SW 407 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h655_ok : checkHereWit certSigmaS1Tbl st_456 1 [T,F,F] h655 = true := rfl
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,F,F] t656 = true := rfl
private def h658 : HereWit := (DF 4)
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_456 1 [T,F,F,T] h658 = true := rfl
private def t659 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,F,T,F] t659 = true := rfl
private def t660 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 450 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,F,T,T] t660 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,F,T] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t654 : ShortTree := SN (some h655) t656 t657
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,F] t654 = true := checkShortTree_node_of h655_ok t656_ok t657_ok
private def t661 : ShortTree := (PL 4 0)
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F,T] t661 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t661
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,F] t652 = true := checkShortTree_node_of h653_ok t654_ok t661_ok
private def t662 : ShortTree := (PL 4 0)
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T,T] t662 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t662
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_456 1 T [T] t650 = true := checkShortTree_node_of h651_ok t652_ok t662_ok
private def t648 : ShortTree := SN none t649 t650
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_456 1 T [] t648 = true := checkShortTree_node_of rfl t649_ok t650_ok
private theorem st_456_ok : ∃ st mv, certSigmaS1Tbl.get 456 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_456) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t648) rfl (checkSigmaMove_freeze_of rfl rfl t648_ok)

private def st_457 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T] [T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T] [T,F,T,T])] 1)
private def h665 : HereWit := (DF 4)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_457 1 [F] h665 = true := rfl
private def h667 : HereWit := (HS (SW 200 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_457 1 [F,F] h667 = true := rfl
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,F,F] t668 = true := rfl
private def h670 : HereWit := (DF 4)
private theorem h670_ok : checkHereWit certSigmaS1Tbl st_457 1 [F,F,T] h670 = true := rfl
private def t671 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,F,T,F] t671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 278 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,F,T,T] t672 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t672
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,F,T] t669 = true := checkShortTree_node_of h670_ok t671_ok t672_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,F] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t673 : ShortTree := (PL 4 0)
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F,T] t673 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t673
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_457 1 T [F] t664 = true := checkShortTree_node_of h665_ok t666_ok t673_ok
private def t674 : ShortTree := (PL 4 0)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_457 1 T [T] t674 = true := rfl
private def t663 : ShortTree := SN none t664 t674
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_457 1 T [] t663 = true := checkShortTree_node_of rfl t664_ok t674_ok
private theorem st_457_ok : ∃ st mv, certSigmaS1Tbl.get 457 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_457) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def st_458 : SState := (SS [(SF [0] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F] [T,F,T,T,F])] 1)
private def h677 : HereWit := (HS (SW 184 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_458 1 [F] h677 = true := rfl
private def h679 : HereWit := (DF 4)
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_458 1 [F,F] h679 = true := rfl
private def t680 : ShortTree := PF
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_458 1 F [F,F,F] t680 = true := rfl
private def h682 : HereWit := (DF 4)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_458 1 [T,F,F] h682 = true := rfl
private def t683 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 367 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_458 1 F [F,T,F,F] t683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_458 1 F [T,T,F,F] t684 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_458 1 F [T,F,F] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_458 1 F [F,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t685 : ShortTree := (PR 4 0)
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_458 1 F [T,F] t685 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t685
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_458 1 F [F] t676 = true := checkShortTree_node_of h677_ok t678_ok t685_ok
private def t686 : ShortTree := (PR 4 0)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_458 1 F [T] t686 = true := rfl
private def t675 : ShortTree := SN none t676 t686
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_458 1 F [] t675 = true := checkShortTree_node_of rfl t676_ok t686_ok
private theorem st_458_ok : ∃ st mv, certSigmaS1Tbl.get 458 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_458) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t675) rfl (checkSigmaMove_freeze_of rfl rfl t675_ok)

private def st_459 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F])] 1)
private def h689 : HereWit := (DF 4)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_459 1 [F] h689 = true := rfl
private def h691 : HereWit := (DF 4)
private theorem h691_ok : checkHereWit certSigmaS1Tbl st_459 1 [F,F] h691 = true := rfl
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_459 1 F [F,F,F] t692 = true := rfl
private def h694 : HereWit := (DF 4)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_459 1 [T,F,F] h694 = true := rfl
private def t695 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 460 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_459 1 F [F,T,F,F] t695 = true := rfl
private def t696 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_459 1 F [T,T,F,F] t696 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_459 1 F [T,F,F] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t690 : ShortTree := SN (some h691) t692 t693
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_459 1 F [F,F] t690 = true := checkShortTree_node_of h691_ok t692_ok t693_ok
private def t697 : ShortTree := (PR 4 0)
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_459 1 F [T,F] t697 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t697
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_459 1 F [F] t688 = true := checkShortTree_node_of h689_ok t690_ok t697_ok
private def t698 : ShortTree := (PR 4 0)
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_459 1 F [T] t698 = true := rfl
private def t687 : ShortTree := SN none t688 t698
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_459 1 F [] t687 = true := checkShortTree_node_of rfl t688_ok t698_ok
private theorem st_459_ok : ∃ st mv, certSigmaS1Tbl.get 459 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_459) (mv := MF 1 F (LS (SW 527 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t687) rfl (checkSigmaMove_freeze_of rfl rfl t687_ok)

private def st_460 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 0)
private def h701 : HereWit := (DF 0)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_460 0 [F] h701 = true := rfl
private def h703 : HereWit := (DF 0)
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_460 0 [F,F] h703 = true := rfl
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_460 0 F [F,F,F] t704 = true := rfl
private def h706 : HereWit := (DF 0)
private theorem h706_ok : checkHereWit certSigmaS1Tbl st_460 0 [T,F,F] h706 = true := rfl
private def t707 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_460 0 F [F,T,F,F] t707 = true := rfl
private def t708 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_460 0 F [T,T,F,F] t708 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t708
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_460 0 F [T,F,F] t705 = true := checkShortTree_node_of h706_ok t707_ok t708_ok
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_460 0 F [F,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t709 : ShortTree := (PR 0 0)
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_460 0 F [T,F] t709 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t709
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_460 0 F [F] t700 = true := checkShortTree_node_of h701_ok t702_ok t709_ok
private def t710 : ShortTree := (PR 0 0)
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_460 0 F [T] t710 = true := rfl
private def t699 : ShortTree := SN none t700 t710
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_460 0 F [] t699 = true := checkShortTree_node_of rfl t700_ok t710_ok
private theorem st_460_ok : ∃ st mv, certSigmaS1Tbl.get 460 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_460) (mv := MF 0 F (LS (SW 528 0 1 0 0 [0,1,2,3,4,5,6])) t699) rfl (checkSigmaMove_freeze_of rfl rfl t699_ok)

private def st_461 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T])] 1)
private def h713 : HereWit := (DF 4)
private theorem h713_ok : checkHereWit certSigmaS1Tbl st_461 1 [F] h713 = true := rfl
private def h715 : HereWit := (DF 4)
private theorem h715_ok : checkHereWit certSigmaS1Tbl st_461 1 [F,F] h715 = true := rfl
private def t716 : ShortTree := PF
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_461 1 F [F,F,F] t716 = true := rfl
private def h718 : HereWit := (DF 4)
private theorem h718_ok : checkHereWit certSigmaS1Tbl st_461 1 [T,F,F] h718 = true := rfl
private def t719 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 414 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (HS (SW 396 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) PF) PF))) PF)
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_461 1 F [F,T,F,F] t719 = true := rfl
private def t720 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 423 0 2 0 0 [4,0,2,1,3,5,6])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_461 1 F [T,T,F,F] t720 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_461 1 F [T,F,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t714 : ShortTree := SN (some h715) t716 t717
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_461 1 F [F,F] t714 = true := checkShortTree_node_of h715_ok t716_ok t717_ok
private def t721 : ShortTree := (PR 4 0)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_461 1 F [T,F] t721 = true := rfl
private def t712 : ShortTree := SN (some h713) t714 t721
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_461 1 F [F] t712 = true := checkShortTree_node_of h713_ok t714_ok t721_ok
private def t722 : ShortTree := (PR 4 0)
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_461 1 F [T] t722 = true := rfl
private def t711 : ShortTree := SN none t712 t722
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_461 1 F [] t711 = true := checkShortTree_node_of rfl t712_ok t722_ok
private theorem st_461_ok : ∃ st mv, certSigmaS1Tbl.get 461 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_461) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t711) rfl (checkSigmaMove_freeze_of rfl rfl t711_ok)

private def st_462 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F])] 1)
private def t723 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 463 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_462 1 T [] t723 = true := rfl
private theorem st_462_ok : ∃ st mv, certSigmaS1Tbl.get 462 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_462) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 463 sl24 = true := rfl

private def st_464 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T])] 1)
private def t724 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 451 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_464 1 T [] t724 = true := rfl
private theorem st_464_ok : ∃ st mv, certSigmaS1Tbl.get 464 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_464) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t724) rfl (checkSigmaMove_freeze_of rfl rfl t724_ok)

private def st_465 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T])] 1)
private def t725 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 279 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_465 1 T [] t725 = true := rfl
private theorem st_465_ok : ∃ st mv, certSigmaS1Tbl.get 465 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_465) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t725) rfl (checkSigmaMove_freeze_of rfl rfl t725_ok)

private def st_466 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t726 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 368 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_466 1 F [] t726 = true := rfl
private theorem st_466_ok : ∃ st mv, certSigmaS1Tbl.get 466 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_466) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t726) rfl (checkSigmaMove_freeze_of rfl rfl t726_ok)

private def st_467 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t727 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 468 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_467 1 F [] t727 = true := rfl
private theorem st_467_ok : ∃ st mv, certSigmaS1Tbl.get 467 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_467) (mv := MF 1 F (LS (SW 529 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t727) rfl (checkSigmaMove_freeze_of rfl rfl t727_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LS (SW 530 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 468 sl25 = true := rfl

private def st_469 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T])] 1)
private def h730 : HereWit := (DF 4)
private theorem h730_ok : checkHereWit certSigmaS1Tbl st_469 1 [F] h730 = true := rfl
private def h732 : HereWit := (DF 4)
private theorem h732_ok : checkHereWit certSigmaS1Tbl st_469 1 [F,F] h732 = true := rfl
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,F] t733 = true := rfl
private def h735 : HereWit := (DF 4)
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_469 1 [F,F,T] h735 = true := rfl
private def h737 : HereWit := (DF 4)
private theorem h737_ok : checkHereWit certSigmaS1Tbl st_469 1 [F,F,T,F] h737 = true := rfl
private def t738 : ShortTree := (SN (some (HS (SW 215 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 228 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,T,F,F] t738 = true := rfl
private def t739 : ShortTree := (PL 4 0)
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,T,F,T] t739 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,T,F] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t740 : ShortTree := (PL 4 0)
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,T,T] t740 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t740
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t740_ok
private def t731 : ShortTree := SN (some h732) t733 t734
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,F] t731 = true := checkShortTree_node_of h732_ok t733_ok t734_ok
private def t741 : ShortTree := (PL 4 0)
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F,T] t741 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t741
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_469 1 T [F] t729 = true := checkShortTree_node_of h730_ok t731_ok t741_ok
private def t742 : ShortTree := (PL 4 0)
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_469 1 T [T] t742 = true := rfl
private def t728 : ShortTree := SN none t729 t742
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_469 1 T [] t728 = true := checkShortTree_node_of rfl t729_ok t742_ok
private theorem st_469_ok : ∃ st mv, certSigmaS1Tbl.get 469 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_469) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t728) rfl (checkSigmaMove_freeze_of rfl rfl t728_ok)

private def st_470 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F])] 1)
private def h745 : HereWit := (DF 4)
private theorem h745_ok : checkHereWit certSigmaS1Tbl st_470 1 [F] h745 = true := rfl
private def t746 : ShortTree := (PL 4 0)
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,F] t746 = true := rfl
private def h748 : HereWit := (DF 4)
private theorem h748_ok : checkHereWit certSigmaS1Tbl st_470 1 [F,T] h748 = true := rfl
private def h750 : HereWit := (DF 4)
private theorem h750_ok : checkHereWit certSigmaS1Tbl st_470 1 [F,T,F] h750 = true := rfl
private def h752 : HereWit := (HS (SW 303 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h752_ok : checkHereWit certSigmaS1Tbl st_470 1 [F,T,F,F] h752 = true := rfl
private def t753 : ShortTree := PF
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,F,F] t753 = true := rfl
private def h755 : HereWit := (DF 4)
private theorem h755_ok : checkHereWit certSigmaS1Tbl st_470 1 [F,T,F,F,T] h755 = true := rfl
private def t756 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 314 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,F,T,F] t756 = true := rfl
private def t757 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,F,T,T] t757 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t757
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,F,T] t754 = true := checkShortTree_node_of h755_ok t756_ok t757_ok
private def t751 : ShortTree := SN (some h752) t753 t754
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,F] t751 = true := checkShortTree_node_of h752_ok t753_ok t754_ok
private def t758 : ShortTree := (PL 4 0)
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F,T] t758 = true := rfl
private def t749 : ShortTree := SN (some h750) t751 t758
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,F] t749 = true := checkShortTree_node_of h750_ok t751_ok t758_ok
private def t759 : ShortTree := (PL 4 0)
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T,T] t759 = true := rfl
private def t747 : ShortTree := SN (some h748) t749 t759
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F,T] t747 = true := checkShortTree_node_of h748_ok t749_ok t759_ok
private def t744 : ShortTree := SN (some h745) t746 t747
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_470 1 T [F] t744 = true := checkShortTree_node_of h745_ok t746_ok t747_ok
private def t760 : ShortTree := (PL 4 0)
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_470 1 T [T] t760 = true := rfl
private def t743 : ShortTree := SN none t744 t760
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_470 1 T [] t743 = true := checkShortTree_node_of rfl t744_ok t760_ok
private theorem st_470_ok : ∃ st mv, certSigmaS1Tbl.get 470 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_470) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t743) rfl (checkSigmaMove_freeze_of rfl rfl t743_ok)

private def st_471 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F])] 1)
private def t762 : ShortTree := (PL 4 0)
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_471 1 T [F] t762 = true := rfl
private def h764 : HereWit := (DF 4)
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_471 1 [T] h764 = true := rfl
private def h766 : HereWit := (DF 4)
private theorem h766_ok : checkHereWit certSigmaS1Tbl st_471 1 [T,F] h766 = true := rfl
private def h768 : HereWit := (HS (SW 408 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_471 1 [T,F,F] h768 = true := rfl
private def t769 : ShortTree := PF
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,F,F] t769 = true := rfl
private def h771 : HereWit := (DF 4)
private theorem h771_ok : checkHereWit certSigmaS1Tbl st_471 1 [T,F,F,T] h771 = true := rfl
private def t772 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 434 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,F,T,F] t772 = true := rfl
private def t773 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,F,T,T] t773 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t773
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,F,T] t770 = true := checkShortTree_node_of h771_ok t772_ok t773_ok
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t774 : ShortTree := (PL 4 0)
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F,T] t774 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t774
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,F] t765 = true := checkShortTree_node_of h766_ok t767_ok t774_ok
private def t775 : ShortTree := (PL 4 0)
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T,T] t775 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t775
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_471 1 T [T] t763 = true := checkShortTree_node_of h764_ok t765_ok t775_ok
private def t761 : ShortTree := SN none t762 t763
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_471 1 T [] t761 = true := checkShortTree_node_of rfl t762_ok t763_ok
private theorem st_471_ok : ∃ st mv, certSigmaS1Tbl.get 471 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_471) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t761) rfl (checkSigmaMove_freeze_of rfl rfl t761_ok)

private def st_472 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h778 : HereWit := (DF 4)
private theorem h778_ok : checkHereWit certSigmaS1Tbl st_472 1 [F] h778 = true := rfl
private def h780 : HereWit := (HS (SW 196 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h780_ok : checkHereWit certSigmaS1Tbl st_472 1 [F,F] h780 = true := rfl
private def t781 : ShortTree := PF
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_472 1 F [F,F,F] t781 = true := rfl
private def h783 : HereWit := (DF 4)
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_472 1 [T,F,F] h783 = true := rfl
private def t784 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_472 1 F [F,T,F,F] t784 = true := rfl
private def t785 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 247 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_472 1 F [T,T,F,F] t785 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_472 1 F [T,F,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t779 : ShortTree := SN (some h780) t781 t782
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_472 1 F [F,F] t779 = true := checkShortTree_node_of h780_ok t781_ok t782_ok
private def t786 : ShortTree := (PR 4 0)
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_472 1 F [T,F] t786 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t786
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_472 1 F [F] t777 = true := checkShortTree_node_of h778_ok t779_ok t786_ok
private def t787 : ShortTree := (PR 4 0)
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_472 1 F [T] t787 = true := rfl
private def t776 : ShortTree := SN none t777 t787
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_472 1 F [] t776 = true := checkShortTree_node_of rfl t777_ok t787_ok
private theorem st_472_ok : ∃ st mv, certSigmaS1Tbl.get 472 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_472) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t776) rfl (checkSigmaMove_freeze_of rfl rfl t776_ok)

private def st_473 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def h790 : HereWit := (HS (SW 180 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h790_ok : checkHereWit certSigmaS1Tbl st_473 1 [F] h790 = true := rfl
private def h792 : HereWit := (DF 4)
private theorem h792_ok : checkHereWit certSigmaS1Tbl st_473 1 [F,F] h792 = true := rfl
private def t793 : ShortTree := PF
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_473 1 F [F,F,F] t793 = true := rfl
private def h795 : HereWit := (DF 4)
private theorem h795_ok : checkHereWit certSigmaS1Tbl st_473 1 [T,F,F] h795 = true := rfl
private def t796 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_473 1 F [F,T,F,F] t796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 335 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_473 1 F [T,T,F,F] t797 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_473 1 F [T,F,F] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_473 1 F [F,F] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t798 : ShortTree := (PR 4 0)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_473 1 F [T,F] t798 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t798
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_473 1 F [F] t789 = true := checkShortTree_node_of h790_ok t791_ok t798_ok
private def t799 : ShortTree := (PR 4 0)
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_473 1 F [T] t799 = true := rfl
private def t788 : ShortTree := SN none t789 t799
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_473 1 F [] t788 = true := checkShortTree_node_of rfl t789_ok t799_ok
private theorem st_473_ok : ∃ st mv, certSigmaS1Tbl.get 473 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_473) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t788) rfl (checkSigmaMove_freeze_of rfl rfl t788_ok)

private def st_474 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T] [T,T])] 1)
private def h802 : HereWit := (DF 4)
private theorem h802_ok : checkHereWit certSigmaS1Tbl st_474 1 [F] h802 = true := rfl
private def h804 : HereWit := (HS (SW 197 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h804_ok : checkHereWit certSigmaS1Tbl st_474 1 [F,F] h804 = true := rfl
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,F] t805 = true := rfl
private def h807 : HereWit := (DF 4)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_474 1 [F,F,T] h807 = true := rfl
private def h809 : HereWit := (HS (SW 210 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h809_ok : checkHereWit certSigmaS1Tbl st_474 1 [F,F,T,F] h809 = true := rfl
private def t810 : ShortTree := (SN (some (HS (SW 214 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,T,F,F] t810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,T,F,T] t811 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t811
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,T,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t811_ok
private def t812 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,T,T] t812 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t812
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F,T] t806 = true := checkShortTree_node_of h807_ok t808_ok t812_ok
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,F] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t813 : ShortTree := (PL 4 0)
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F,T] t813 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t813
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_474 1 T [F] t801 = true := checkShortTree_node_of h802_ok t803_ok t813_ok
private def t814 : ShortTree := (PL 4 0)
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_474 1 T [T] t814 = true := rfl
private def t800 : ShortTree := SN none t801 t814
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_474 1 T [] t800 = true := checkShortTree_node_of rfl t801_ok t814_ok
private theorem st_474_ok : ∃ st mv, certSigmaS1Tbl.get 474 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_474) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t800) rfl (checkSigmaMove_freeze_of rfl rfl t800_ok)

private def st_475 : SState := (SS [(SF [0] [] [T,T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F] [T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F] [T,T,F])] 1)
private def h817 : HereWit := (HS (SW 181 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h817_ok : checkHereWit certSigmaS1Tbl st_475 1 [F] h817 = true := rfl
private def t818 : ShortTree := (PL 4 0)
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,F] t818 = true := rfl
private def h820 : HereWit := (DF 4)
private theorem h820_ok : checkHereWit certSigmaS1Tbl st_475 1 [F,T] h820 = true := rfl
private def h822 : HereWit := (HS (SW 298 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_475 1 [F,T,F] h822 = true := rfl
private def h824 : HereWit := (HS (SW 302 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_475 1 [F,T,F,F] h824 = true := rfl
private def t825 : ShortTree := PF
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,F,F,F] t825 = true := rfl
private def t826 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 6)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,F,F,T] t826 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,F,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t827 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF))
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,F,T] t827 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t827
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t827_ok
private def t828 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T,T] t828 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t828
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F,T] t819 = true := checkShortTree_node_of h820_ok t821_ok t828_ok
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_475 1 T [F] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t829 : ShortTree := (PL 4 0)
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_475 1 T [T] t829 = true := rfl
private def t815 : ShortTree := SN none t816 t829
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_475 1 T [] t815 = true := checkShortTree_node_of rfl t816_ok t829_ok
private theorem st_475_ok : ∃ st mv, certSigmaS1Tbl.get 475 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_475) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t815) rfl (checkSigmaMove_freeze_of rfl rfl t815_ok)

private def st_476 : SState := (SS [(SF [0] [] [T,T,F,F] [T,T,F,F]),(SF [0,0] [[T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F] [T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F] [T,T,F,F])] 1)
private def lst_476 : SState := ⟨st_476.frags, setBit4 st_476.lmask 1⟩
private def d830_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d830_tl_ok : checkDesubChildren certSigmaS1Tbl lst_476 A0 0 F 3 d830_tl = true := rfl
private def d831_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d831_tl_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 6 d831_tl = true := rfl
private def d832 : DesubTree := (DG 2 0)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 5) d832 = true := rfl
private def d831_l5 : List DesubTree := d832 :: d831_tl
private theorem d831_l5_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 5 d831_l5 = true := checkDesubChildren_cons_of d832_ok d831_tl_ok
private def d833 : DesubTree := (DG 2 0)
private theorem d833_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 4) d833 = true := rfl
private def d831_l4 : List DesubTree := d833 :: d831_l5
private theorem d831_l4_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 4 d831_l4 = true := checkDesubChildren_cons_of d833_ok d831_l5_ok
private def d834 : DesubTree := (DG 2 0)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 3) d834 = true := rfl
private def d831_l3 : List DesubTree := d834 :: d831_l4
private theorem d831_l3_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 3 d831_l3 = true := checkDesubChildren_cons_of d834_ok d831_l4_ok
private def d835 : DesubTree := (DG 2 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 2) d835 = true := rfl
private def d831_l2 : List DesubTree := d835 :: d831_l3
private theorem d831_l2_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 2 d831_l2 = true := checkDesubChildren_cons_of d835_ok d831_l3_ok
private def d836 : DesubTree := (DG 2 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 1) d836 = true := rfl
private def d831_l1 : List DesubTree := d836 :: d831_l2
private theorem d831_l1_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 1 d831_l1 = true := checkDesubChildren_cons_of d836_ok d831_l2_ok
private def d837 : DesubTree := (DG 2 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl lst_476 ((A0.setP 0 2).setS 1 0) d837 = true := rfl
private def d831_l0 : List DesubTree := d837 :: d831_l1
private theorem d831_l0_ok : checkDesubChildren certSigmaS1Tbl lst_476 (A0.setP 0 2) 1 T 0 d831_l0 = true := checkDesubChildren_cons_of d837_ok d831_l1_ok
private def d831 : DesubTree := BS 1 d831_l0
private theorem d831_ok : checkDesubTree certSigmaS1Tbl lst_476 (A0.setP 0 2) d831 = true := checkDesubTree_branchS_of rfl d831_l0_ok
private def d830_l2 : List DesubTree := d831 :: d830_tl
private theorem d830_l2_ok : checkDesubChildren certSigmaS1Tbl lst_476 A0 0 F 2 d830_l2 = true := checkDesubChildren_cons_of d831_ok d830_tl_ok
private def d838 : DesubTree := (DR 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl lst_476 (A0.setP 0 1) d838 = true := rfl
private def d830_l1 : List DesubTree := d838 :: d830_l2
private theorem d830_l1_ok : checkDesubChildren certSigmaS1Tbl lst_476 A0 0 F 1 d830_l1 = true := checkDesubChildren_cons_of d838_ok d830_l2_ok
private def d839 : DesubTree := (DR 0)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl lst_476 (A0.setP 0 0) d839 = true := rfl
private def d830_l0 : List DesubTree := d839 :: d830_l1
private theorem d830_l0_ok : checkDesubChildren certSigmaS1Tbl lst_476 A0 0 F 0 d830_l0 = true := checkDesubChildren_cons_of d839_ok d830_l1_ok
private def d830 : DesubTree := BP 0 d830_l0
private theorem d830_ok : checkDesubTree certSigmaS1Tbl lst_476 A0 d830 = true := checkDesubTree_branchP_of rfl d830_l0_ok
private def h842 : HereWit := (DF 4)
private theorem h842_ok : checkHereWit certSigmaS1Tbl st_476 1 [F] h842 = true := rfl
private def h844 : HereWit := (DF 4)
private theorem h844_ok : checkHereWit certSigmaS1Tbl st_476 1 [F,F] h844 = true := rfl
private def t845 : ShortTree := PF
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F,F,F] t845 = true := rfl
private def h847 : HereWit := (HS (SW 409 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h847_ok : checkHereWit certSigmaS1Tbl st_476 1 [T,F,F] h847 = true := rfl
private def t848 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F,T,F,F] t848 = true := rfl
private def t849 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 435 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) PF) PF)) PF)
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T,T,F,F] t849 = true := rfl
private def t846 : ShortTree := SN (some h847) t848 t849
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T,F,F] t846 = true := checkShortTree_node_of h847_ok t848_ok t849_ok
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F,F] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def h851 : HereWit := (HS (SW 402 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h851_ok : checkHereWit certSigmaS1Tbl st_476 1 [T,F] h851 = true := rfl
private def h853 : HereWit := (DF 4)
private theorem h853_ok : checkHereWit certSigmaS1Tbl st_476 1 [F,T,F] h853 = true := rfl
private def t854 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) PF)) PF) PF)) PF)))
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F,F,T,F] t854 = true := rfl
private def t855 : ShortTree := PF
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T,F,T,F] t855 = true := rfl
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F,T,F] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t856 : ShortTree := (PR 4 0)
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T,T,F] t856 = true := rfl
private def t850 : ShortTree := SN (some h851) t852 t856
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T,F] t850 = true := checkShortTree_node_of h851_ok t852_ok t856_ok
private def t841 : ShortTree := SN (some h842) t843 t850
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_476 1 F [F] t841 = true := checkShortTree_node_of h842_ok t843_ok t850_ok
private def t857 : ShortTree := (PR 4 0)
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_476 1 F [T] t857 = true := rfl
private def t840 : ShortTree := SN none t841 t857
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_476 1 F [] t840 = true := checkShortTree_node_of rfl t841_ok t857_ok
private theorem st_476_ok : ∃ st mv, certSigmaS1Tbl.get 476 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_476) (mv := MF 1 F (LD d830) t840) rfl (checkSigmaMove_freeze_of rfl d830_ok t840_ok)

private def st_477 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F,T])] 1)
private def h860 : HereWit := (HS (SW 188 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h860_ok : checkHereWit certSigmaS1Tbl st_477 1 [F] h860 = true := rfl
private def h862 : HereWit := (HS (SW 195 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h862_ok : checkHereWit certSigmaS1Tbl st_477 1 [F,F] h862 = true := rfl
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F,F,F] t863 = true := rfl
private def h865 : HereWit := (DF 4)
private theorem h865_ok : checkHereWit certSigmaS1Tbl st_477 1 [T,F,F] h865 = true := rfl
private def t866 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F,T,F,F] t866 = true := rfl
private def t867 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 248 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) PF) PF)) PF)
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T,T,F,F] t867 = true := rfl
private def t864 : ShortTree := SN (some h865) t866 t867
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T,F,F] t864 = true := checkShortTree_node_of h865_ok t866_ok t867_ok
private def t861 : ShortTree := SN (some h862) t863 t864
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F,F] t861 = true := checkShortTree_node_of h862_ok t863_ok t864_ok
private def h869 : HereWit := (DF 4)
private theorem h869_ok : checkHereWit certSigmaS1Tbl st_477 1 [T,F] h869 = true := rfl
private def h871 : HereWit := (DF 4)
private theorem h871_ok : checkHereWit certSigmaS1Tbl st_477 1 [F,T,F] h871 = true := rfl
private def t872 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF)))
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F,F,T,F] t872 = true := rfl
private def t873 : ShortTree := PF
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T,F,T,F] t873 = true := rfl
private def t870 : ShortTree := SN (some h871) t872 t873
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F,T,F] t870 = true := checkShortTree_node_of h871_ok t872_ok t873_ok
private def t874 : ShortTree := (PR 4 0)
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T,T,F] t874 = true := rfl
private def t868 : ShortTree := SN (some h869) t870 t874
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T,F] t868 = true := checkShortTree_node_of h869_ok t870_ok t874_ok
private def t859 : ShortTree := SN (some h860) t861 t868
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_477 1 F [F] t859 = true := checkShortTree_node_of h860_ok t861_ok t868_ok
private def t875 : ShortTree := (PR 4 0)
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_477 1 F [T] t875 = true := rfl
private def t858 : ShortTree := SN none t859 t875
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_477 1 F [] t858 = true := checkShortTree_node_of rfl t859_ok t875_ok
private theorem st_477_ok : ∃ st mv, certSigmaS1Tbl.get 477 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_477) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t858) rfl (checkSigmaMove_freeze_of rfl rfl t858_ok)

private def st_478 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F])] 1)
private def h878 : HereWit := (HS (SW 179 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h878_ok : checkHereWit certSigmaS1Tbl st_478 1 [F] h878 = true := rfl
private def h880 : HereWit := (DF 4)
private theorem h880_ok : checkHereWit certSigmaS1Tbl st_478 1 [F,F] h880 = true := rfl
private def t881 : ShortTree := PF
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_478 1 F [F,F,F] t881 = true := rfl
private def h883 : HereWit := (DF 4)
private theorem h883_ok : checkHereWit certSigmaS1Tbl st_478 1 [T,F,F] h883 = true := rfl
private def t884 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 6)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t884_ok : checkShortTree certSigmaS1Tbl st_478 1 F [F,T,F,F] t884 = true := rfl
private def t885 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 334 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) PF) PF)) PF)
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_478 1 F [T,T,F,F] t885 = true := rfl
private def t882 : ShortTree := SN (some h883) t884 t885
private theorem t882_ok : checkShortTree certSigmaS1Tbl st_478 1 F [T,F,F] t882 = true := checkShortTree_node_of h883_ok t884_ok t885_ok
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_478 1 F [F,F] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t886 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 4 0))
private theorem t886_ok : checkShortTree certSigmaS1Tbl st_478 1 F [T,F] t886 = true := rfl
private def t877 : ShortTree := SN (some h878) t879 t886
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_478 1 F [F] t877 = true := checkShortTree_node_of h878_ok t879_ok t886_ok
private def t887 : ShortTree := (PR 4 0)
private theorem t887_ok : checkShortTree certSigmaS1Tbl st_478 1 F [T] t887 = true := rfl
private def t876 : ShortTree := SN none t877 t887
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_478 1 F [] t876 = true := checkShortTree_node_of rfl t877_ok t887_ok
private theorem st_478_ok : ∃ st mv, certSigmaS1Tbl.get 478 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_478) (mv := MF 1 F (LS (SW 531 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t876) rfl (checkSigmaMove_freeze_of rfl rfl t876_ok)

private def st_479 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 1)
private def h890 : HereWit := (DF 4)
private theorem h890_ok : checkHereWit certSigmaS1Tbl st_479 1 [F] h890 = true := rfl
private def h892 : HereWit := (DF 4)
private theorem h892_ok : checkHereWit certSigmaS1Tbl st_479 1 [F,F] h892 = true := rfl
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS1Tbl st_479 1 F [F,F,F] t893 = true := rfl
private def h895 : HereWit := (DF 4)
private theorem h895_ok : checkHereWit certSigmaS1Tbl st_479 1 [T,F,F] h895 = true := rfl
private def t896 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_479 1 F [F,T,F,F] t896 = true := rfl
private def t897 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 460 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 468 0 2 0 0 [4,0,2,1,3,5,6])))) PF))) PF) PF)) PF)
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_479 1 F [T,T,F,F] t897 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_479 1 F [T,F,F] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def t891 : ShortTree := SN (some h892) t893 t894
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_479 1 F [F,F] t891 = true := checkShortTree_node_of h892_ok t893_ok t894_ok
private def t898 : ShortTree := (PR 4 0)
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_479 1 F [T,F] t898 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t898
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_479 1 F [F] t889 = true := checkShortTree_node_of h890_ok t891_ok t898_ok
private def t899 : ShortTree := (PR 4 0)
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_479 1 F [T] t899 = true := rfl
private def t888 : ShortTree := SN none t889 t899
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_479 1 F [] t888 = true := checkShortTree_node_of rfl t889_ok t899_ok
private theorem st_479_ok : ∃ st mv, certSigmaS1Tbl.get 479 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_479) (mv := MF 1 F (LS (SW 532 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t888) rfl (checkSigmaMove_freeze_of rfl rfl t888_ok)

private def st_480 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 1)
private def h902 : HereWit := (DF 4)
private theorem h902_ok : checkHereWit certSigmaS1Tbl st_480 1 [F] h902 = true := rfl
private def h904 : HereWit := (DF 4)
private theorem h904_ok : checkHereWit certSigmaS1Tbl st_480 1 [F,F] h904 = true := rfl
private def t905 : ShortTree := PF
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_480 1 F [F,F,F] t905 = true := rfl
private def h907 : HereWit := (DF 4)
private theorem h907_ok : checkHereWit certSigmaS1Tbl st_480 1 [T,F,F] h907 = true := rfl
private def t908 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t908_ok : checkShortTree certSigmaS1Tbl st_480 1 F [F,T,F,F] t908 = true := rfl
private def t909 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 361 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (HS (SW 384 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF))) PF) PF)) PF)
private theorem t909_ok : checkShortTree certSigmaS1Tbl st_480 1 F [T,T,F,F] t909 = true := rfl
private def t906 : ShortTree := SN (some h907) t908 t909
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_480 1 F [T,F,F] t906 = true := checkShortTree_node_of h907_ok t908_ok t909_ok
private def t903 : ShortTree := SN (some h904) t905 t906
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_480 1 F [F,F] t903 = true := checkShortTree_node_of h904_ok t905_ok t906_ok
private def t910 : ShortTree := (PR 4 0)
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_480 1 F [T,F] t910 = true := rfl
private def t901 : ShortTree := SN (some h902) t903 t910
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_480 1 F [F] t901 = true := checkShortTree_node_of h902_ok t903_ok t910_ok
private def t911 : ShortTree := (PR 4 0)
private theorem t911_ok : checkShortTree certSigmaS1Tbl st_480 1 F [T] t911 = true := rfl
private def t900 : ShortTree := SN none t901 t911
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_480 1 F [] t900 = true := checkShortTree_node_of rfl t901_ok t911_ok
private theorem st_480_ok : ∃ st mv, certSigmaS1Tbl.get 480 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_480) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t900) rfl (checkSigmaMove_freeze_of rfl rfl t900_ok)

private def st_481 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F])] 1)
private def t913 : ShortTree := (PL 4 0)
private theorem t913_ok : checkShortTree certSigmaS1Tbl st_481 1 T [F] t913 = true := rfl
private def h915 : HereWit := (DF 4)
private theorem h915_ok : checkHereWit certSigmaS1Tbl st_481 1 [T] h915 = true := rfl
private def t916 : ShortTree := (PL 4 0)
private theorem t916_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,F] t916 = true := rfl
private def h918 : HereWit := (DF 4)
private theorem h918_ok : checkHereWit certSigmaS1Tbl st_481 1 [T,T] h918 = true := rfl
private def h920 : HereWit := (DF 4)
private theorem h920_ok : checkHereWit certSigmaS1Tbl st_481 1 [T,T,F] h920 = true := rfl
private def h922 : HereWit := (DF 4)
private theorem h922_ok : checkHereWit certSigmaS1Tbl st_481 1 [T,T,F,F] h922 = true := rfl
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,F,F,F] t923 = true := rfl
private def t924 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 482 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,F,F,T] t924 = true := rfl
private def t921 : ShortTree := SN (some h922) t923 t924
private theorem t921_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,F,F] t921 = true := checkShortTree_node_of h922_ok t923_ok t924_ok
private def t925 : ShortTree := PF
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,F,T] t925 = true := rfl
private def t919 : ShortTree := SN (some h920) t921 t925
private theorem t919_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,F] t919 = true := checkShortTree_node_of h920_ok t921_ok t925_ok
private def t926 : ShortTree := PF
private theorem t926_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T,T] t926 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t926
private theorem t917_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t926_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS1Tbl st_481 1 T [T] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t912 : ShortTree := SN none t913 t914
private theorem t912_ok : checkShortTree certSigmaS1Tbl st_481 1 T [] t912 = true := checkShortTree_node_of rfl t913_ok t914_ok
private theorem st_481_ok : ∃ st mv, certSigmaS1Tbl.get 481 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_481) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t912) rfl (checkSigmaMove_freeze_of rfl rfl t912_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 482 sl26 = true := rfl

private def st_483 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T])] 1)
private def t928 : ShortTree := (PL 4 0)
private theorem t928_ok : checkShortTree certSigmaS1Tbl st_483 1 T [F] t928 = true := rfl
private def h930 : HereWit := (DF 4)
private theorem h930_ok : checkHereWit certSigmaS1Tbl st_483 1 [T] h930 = true := rfl
private def h932 : HereWit := (DF 4)
private theorem h932_ok : checkHereWit certSigmaS1Tbl st_483 1 [T,F] h932 = true := rfl
private def h934 : HereWit := (DF 4)
private theorem h934_ok : checkHereWit certSigmaS1Tbl st_483 1 [T,F,F] h934 = true := rfl
private def t935 : ShortTree := PF
private theorem t935_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,F,F] t935 = true := rfl
private def h937 : HereWit := (DF 4)
private theorem h937_ok : checkHereWit certSigmaS1Tbl st_483 1 [T,F,F,T] h937 = true := rfl
private def t938 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 436 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t938_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,F,T,F] t938 = true := rfl
private def t939 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t939_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,F,T,T] t939 = true := rfl
private def t936 : ShortTree := SN (some h937) t938 t939
private theorem t936_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,F,T] t936 = true := checkShortTree_node_of h937_ok t938_ok t939_ok
private def t933 : ShortTree := SN (some h934) t935 t936
private theorem t933_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,F] t933 = true := checkShortTree_node_of h934_ok t935_ok t936_ok
private def t940 : ShortTree := (PL 4 0)
private theorem t940_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F,T] t940 = true := rfl
private def t931 : ShortTree := SN (some h932) t933 t940
private theorem t931_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,F] t931 = true := checkShortTree_node_of h932_ok t933_ok t940_ok
private def t941 : ShortTree := (PL 4 0)
private theorem t941_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T,T] t941 = true := rfl
private def t929 : ShortTree := SN (some h930) t931 t941
private theorem t929_ok : checkShortTree certSigmaS1Tbl st_483 1 T [T] t929 = true := checkShortTree_node_of h930_ok t931_ok t941_ok
private def t927 : ShortTree := SN none t928 t929
private theorem t927_ok : checkShortTree certSigmaS1Tbl st_483 1 T [] t927 = true := checkShortTree_node_of rfl t928_ok t929_ok
private theorem st_483_ok : ∃ st mv, certSigmaS1Tbl.get 483 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_483) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t927) rfl (checkSigmaMove_freeze_of rfl rfl t927_ok)

private def st_484 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h944 : HereWit := (DF 4)
private theorem h944_ok : checkHereWit certSigmaS1Tbl st_484 1 [F] h944 = true := rfl
private def h946 : HereWit := (DF 4)
private theorem h946_ok : checkHereWit certSigmaS1Tbl st_484 1 [F,F] h946 = true := rfl
private def t947 : ShortTree := PF
private theorem t947_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,F,F] t947 = true := rfl
private def h949 : HereWit := (DF 4)
private theorem h949_ok : checkHereWit certSigmaS1Tbl st_484 1 [F,F,T] h949 = true := rfl
private def t950 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 249 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t950_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,F,T,F] t950 = true := rfl
private def t951 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t951_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,F,T,T] t951 = true := rfl
private def t948 : ShortTree := SN (some h949) t950 t951
private theorem t948_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,F,T] t948 = true := checkShortTree_node_of h949_ok t950_ok t951_ok
private def t945 : ShortTree := SN (some h946) t947 t948
private theorem t945_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,F] t945 = true := checkShortTree_node_of h946_ok t947_ok t948_ok
private def t952 : ShortTree := (PL 4 0)
private theorem t952_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F,T] t952 = true := rfl
private def t943 : ShortTree := SN (some h944) t945 t952
private theorem t943_ok : checkShortTree certSigmaS1Tbl st_484 1 T [F] t943 = true := checkShortTree_node_of h944_ok t945_ok t952_ok
private def t953 : ShortTree := (PL 4 0)
private theorem t953_ok : checkShortTree certSigmaS1Tbl st_484 1 T [T] t953 = true := rfl
private def t942 : ShortTree := SN none t943 t953
private theorem t942_ok : checkShortTree certSigmaS1Tbl st_484 1 T [] t942 = true := checkShortTree_node_of rfl t943_ok t953_ok
private theorem st_484_ok : ∃ st mv, certSigmaS1Tbl.get 484 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_484) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t942) rfl (checkSigmaMove_freeze_of rfl rfl t942_ok)

private def st_485 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h956 : HereWit := (DF 4)
private theorem h956_ok : checkHereWit certSigmaS1Tbl st_485 1 [F] h956 = true := rfl
private def h958 : HereWit := (DF 4)
private theorem h958_ok : checkHereWit certSigmaS1Tbl st_485 1 [F,F] h958 = true := rfl
private def t959 : ShortTree := PF
private theorem t959_ok : checkShortTree certSigmaS1Tbl st_485 1 F [F,F,F] t959 = true := rfl
private def h961 : HereWit := (DF 4)
private theorem h961_ok : checkHereWit certSigmaS1Tbl st_485 1 [T,F,F] h961 = true := rfl
private def t962 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t962_ok : checkShortTree certSigmaS1Tbl st_485 1 F [F,T,F,F] t962 = true := rfl
private def t963 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 336 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) PF) PF)) PF)
private theorem t963_ok : checkShortTree certSigmaS1Tbl st_485 1 F [T,T,F,F] t963 = true := rfl
private def t960 : ShortTree := SN (some h961) t962 t963
private theorem t960_ok : checkShortTree certSigmaS1Tbl st_485 1 F [T,F,F] t960 = true := checkShortTree_node_of h961_ok t962_ok t963_ok
private def t957 : ShortTree := SN (some h958) t959 t960
private theorem t957_ok : checkShortTree certSigmaS1Tbl st_485 1 F [F,F] t957 = true := checkShortTree_node_of h958_ok t959_ok t960_ok
private def t964 : ShortTree := (PR 4 0)
private theorem t964_ok : checkShortTree certSigmaS1Tbl st_485 1 F [T,F] t964 = true := rfl
private def t955 : ShortTree := SN (some h956) t957 t964
private theorem t955_ok : checkShortTree certSigmaS1Tbl st_485 1 F [F] t955 = true := checkShortTree_node_of h956_ok t957_ok t964_ok
private def t965 : ShortTree := (PR 4 0)
private theorem t965_ok : checkShortTree certSigmaS1Tbl st_485 1 F [T] t965 = true := rfl
private def t954 : ShortTree := SN none t955 t965
private theorem t954_ok : checkShortTree certSigmaS1Tbl st_485 1 F [] t954 = true := checkShortTree_node_of rfl t955_ok t965_ok
private theorem st_485_ok : ∃ st mv, certSigmaS1Tbl.get 485 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_485) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t954) rfl (checkSigmaMove_freeze_of rfl rfl t954_ok)

private def st_486 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T])] 1)
private def t966 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t966_ok : checkShortTree certSigmaS1Tbl st_486 1 T [] t966 = true := rfl
private theorem st_486_ok : ∃ st mv, certSigmaS1Tbl.get 486 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_486) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t966) rfl (checkSigmaMove_freeze_of rfl rfl t966_ok)

private def st_487 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F] [T,T,F,F,T,F,F,T,T,F])] 1)
private def t967 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t967_ok : checkShortTree certSigmaS1Tbl st_487 1 T [] t967 = true := rfl
private theorem st_487_ok : ∃ st mv, certSigmaS1Tbl.get 487 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_487) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t967) rfl (checkSigmaMove_freeze_of rfl rfl t967_ok)

theorem sigmaS1P3_ok :
    ∀ i, 369 ≤ i → i < 488 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 430
  · 
    by_cases h1 : i < 398
    · 
      by_cases h2 : i < 382
      · 
        by_cases h3 : i < 375
        · 
          by_cases h4 : i < 372
          · 
            by_cases h5 : i < 370
            · exact (by omega : 369 = i) ▸ st_369_ok
            · 
              by_cases h6 : i < 371
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 371; omega)
              · exact (by omega : 371 = i) ▸ st_371_ok
          · 
            by_cases h7 : i < 373
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 373; omega)
            · 
              by_cases h8 : i < 374
              · exact (by omega : 373 = i) ▸ st_373_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 375; omega)
        · 
          by_cases h9 : i < 378
          · 
            by_cases h10 : i < 376
            · exact (by omega : 375 = i) ▸ st_375_ok
            · 
              by_cases h11 : i < 377
              · exact (by omega : 376 = i) ▸ st_376_ok
              · exact (by omega : 377 = i) ▸ st_377_ok
          · 
            by_cases h12 : i < 380
            · 
              by_cases h13 : i < 379
              · exact (by omega : 378 = i) ▸ st_378_ok
              · exact (by omega : 379 = i) ▸ st_379_ok
            · 
              by_cases h14 : i < 381
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 381; omega)
              · exact (by omega : 381 = i) ▸ st_381_ok
      · 
        by_cases h15 : i < 389
        · 
          by_cases h16 : i < 385
          · 
            by_cases h17 : i < 383
            · exact (by omega : 382 = i) ▸ st_382_ok
            · 
              by_cases h18 : i < 384
              · exact (by omega : 383 = i) ▸ st_383_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 385; omega)
          · 
            by_cases h19 : i < 387
            · 
              by_cases h20 : i < 386
              · exact (by omega : 385 = i) ▸ st_385_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 387; omega)
            · 
              by_cases h21 : i < 388
              · exact (by omega : 387 = i) ▸ st_387_ok
              · exact (by omega : 388 = i) ▸ st_388_ok
        · 
          by_cases h22 : i < 393
          · 
            by_cases h23 : i < 390
            · exact (by omega : 389 = i) ▸ st_389_ok
            · 
              by_cases h24 : i < 392
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 392; omega)
              · exact (by omega : 392 = i) ▸ st_392_ok
          · 
            by_cases h25 : i < 395
            · 
              by_cases h26 : i < 394
              · exact (by omega : 393 = i) ▸ st_393_ok
              · exact (by omega : 394 = i) ▸ st_394_ok
            · 
              by_cases h27 : i < 397
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 397; omega)
              · exact (by omega : 397 = i) ▸ st_397_ok
    · 
      by_cases h28 : i < 416
      · 
        by_cases h29 : i < 409
        · 
          by_cases h30 : i < 402
          · 
            by_cases h31 : i < 399
            · exact (by omega : 398 = i) ▸ st_398_ok
            · 
              by_cases h32 : i < 401
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 401; omega)
              · exact (by omega : 401 = i) ▸ st_401_ok
          · 
            by_cases h33 : i < 405
            · 
              by_cases h34 : i < 404
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 404; omega)
              · exact (by omega : 404 = i) ▸ st_404_ok
            · 
              by_cases h35 : i < 407
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 407; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 409; omega)
        · 
          by_cases h36 : i < 412
          · 
            by_cases h37 : i < 410
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 410; omega)
            · 
              by_cases h38 : i < 411
              · exact (by omega : 410 = i) ▸ st_410_ok
              · exact (by omega : 411 = i) ▸ st_411_ok
          · 
            by_cases h39 : i < 414
            · 
              by_cases h40 : i < 413
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 413; omega)
              · exact (by omega : 413 = i) ▸ st_413_ok
            · 
              by_cases h41 : i < 415
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 415; omega)
              · exact (by omega : 415 = i) ▸ st_415_ok
      · 
        by_cases h42 : i < 423
        · 
          by_cases h43 : i < 419
          · 
            by_cases h44 : i < 417
            · exact (by omega : 416 = i) ▸ st_416_ok
            · 
              by_cases h45 : i < 418
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 418; omega)
              · exact (by omega : 418 = i) ▸ st_418_ok
          · 
            by_cases h46 : i < 421
            · 
              by_cases h47 : i < 420
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 420; omega)
              · exact (by omega : 420 = i) ▸ st_420_ok
            · 
              by_cases h48 : i < 422
              · exact (by omega : 421 = i) ▸ st_421_ok
              · exact (by omega : 422 = i) ▸ st_422_ok
        · 
          by_cases h49 : i < 426
          · 
            by_cases h50 : i < 424
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 424; omega)
            · 
              by_cases h51 : i < 425
              · exact (by omega : 424 = i) ▸ st_424_ok
              · exact (by omega : 425 = i) ▸ st_425_ok
          · 
            by_cases h52 : i < 428
            · 
              by_cases h53 : i < 427
              · exact (by omega : 426 = i) ▸ st_426_ok
              · exact (by omega : 427 = i) ▸ st_427_ok
            · 
              by_cases h54 : i < 429
              · exact (by omega : 428 = i) ▸ st_428_ok
              · exact (by omega : 429 = i) ▸ st_429_ok
  · 
    by_cases h55 : i < 460
    · 
      by_cases h56 : i < 445
      · 
        by_cases h57 : i < 438
        · 
          by_cases h58 : i < 433
          · 
            by_cases h59 : i < 431
            · exact (by omega : 430 = i) ▸ st_430_ok
            · 
              by_cases h60 : i < 432
              · exact (by omega : 431 = i) ▸ st_431_ok
              · exact (by omega : 432 = i) ▸ st_432_ok
          · 
            by_cases h61 : i < 436
            · 
              by_cases h62 : i < 434
              · exact (by omega : 433 = i) ▸ st_433_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 436; omega)
            · 
              by_cases h63 : i < 437
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 437; omega)
              · exact (by omega : 437 = i) ▸ st_437_ok
        · 
          by_cases h64 : i < 441
          · 
            by_cases h65 : i < 439
            · exact (by omega : 438 = i) ▸ st_438_ok
            · 
              by_cases h66 : i < 440
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 440; omega)
              · exact (by omega : 440 = i) ▸ st_440_ok
          · 
            by_cases h67 : i < 443
            · 
              by_cases h68 : i < 442
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 442; omega)
              · exact (by omega : 442 = i) ▸ st_442_ok
            · 
              by_cases h69 : i < 444
              · exact (by omega : 443 = i) ▸ st_443_ok
              · exact (by omega : 444 = i) ▸ st_444_ok
      · 
        by_cases h70 : i < 453
        · 
          by_cases h71 : i < 448
          · 
            by_cases h72 : i < 446
            · exact (by omega : 445 = i) ▸ st_445_ok
            · 
              by_cases h73 : i < 447
              · exact (by omega : 446 = i) ▸ st_446_ok
              · exact (by omega : 447 = i) ▸ st_447_ok
          · 
            by_cases h74 : i < 450
            · 
              by_cases h75 : i < 449
              · exact (by omega : 448 = i) ▸ st_448_ok
              · exact (by omega : 449 = i) ▸ st_449_ok
            · 
              by_cases h76 : i < 452
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 452; omega)
              · exact (by omega : 452 = i) ▸ st_452_ok
        · 
          by_cases h77 : i < 456
          · 
            by_cases h78 : i < 454
            · exact (by omega : 453 = i) ▸ st_453_ok
            · 
              by_cases h79 : i < 455
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 455; omega)
              · exact (by omega : 455 = i) ▸ st_455_ok
          · 
            by_cases h80 : i < 458
            · 
              by_cases h81 : i < 457
              · exact (by omega : 456 = i) ▸ st_456_ok
              · exact (by omega : 457 = i) ▸ st_457_ok
            · 
              by_cases h82 : i < 459
              · exact (by omega : 458 = i) ▸ st_458_ok
              · exact (by omega : 459 = i) ▸ st_459_ok
    · 
      by_cases h83 : i < 474
      · 
        by_cases h84 : i < 467
        · 
          by_cases h85 : i < 463
          · 
            by_cases h86 : i < 461
            · exact (by omega : 460 = i) ▸ st_460_ok
            · 
              by_cases h87 : i < 462
              · exact (by omega : 461 = i) ▸ st_461_ok
              · exact (by omega : 462 = i) ▸ st_462_ok
          · 
            by_cases h88 : i < 465
            · 
              by_cases h89 : i < 464
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 464; omega)
              · exact (by omega : 464 = i) ▸ st_464_ok
            · 
              by_cases h90 : i < 466
              · exact (by omega : 465 = i) ▸ st_465_ok
              · exact (by omega : 466 = i) ▸ st_466_ok
        · 
          by_cases h91 : i < 470
          · 
            by_cases h92 : i < 468
            · exact (by omega : 467 = i) ▸ st_467_ok
            · 
              by_cases h93 : i < 469
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 469; omega)
              · exact (by omega : 469 = i) ▸ st_469_ok
          · 
            by_cases h94 : i < 472
            · 
              by_cases h95 : i < 471
              · exact (by omega : 470 = i) ▸ st_470_ok
              · exact (by omega : 471 = i) ▸ st_471_ok
            · 
              by_cases h96 : i < 473
              · exact (by omega : 472 = i) ▸ st_472_ok
              · exact (by omega : 473 = i) ▸ st_473_ok
      · 
        by_cases h97 : i < 481
        · 
          by_cases h98 : i < 477
          · 
            by_cases h99 : i < 475
            · exact (by omega : 474 = i) ▸ st_474_ok
            · 
              by_cases h100 : i < 476
              · exact (by omega : 475 = i) ▸ st_475_ok
              · exact (by omega : 476 = i) ▸ st_476_ok
          · 
            by_cases h101 : i < 479
            · 
              by_cases h102 : i < 478
              · exact (by omega : 477 = i) ▸ st_477_ok
              · exact (by omega : 478 = i) ▸ st_478_ok
            · 
              by_cases h103 : i < 480
              · exact (by omega : 479 = i) ▸ st_479_ok
              · exact (by omega : 480 = i) ▸ st_480_ok
        · 
          by_cases h104 : i < 484
          · 
            by_cases h105 : i < 482
            · exact (by omega : 481 = i) ▸ st_481_ok
            · 
              by_cases h106 : i < 483
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 483; omega)
              · exact (by omega : 483 = i) ▸ st_483_ok
          · 
            by_cases h107 : i < 486
            · 
              by_cases h108 : i < 485
              · exact (by omega : 484 = i) ▸ st_484_ok
              · exact (by omega : 485 = i) ▸ st_485_ok
            · 
              by_cases h109 : i < 487
              · exact (by omega : 486 = i) ▸ st_486_ok
              · exact (by omega : 487 = i) ▸ st_487_ok

end SigmaS1P3

end XYXAvoid
