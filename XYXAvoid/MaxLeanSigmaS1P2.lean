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
# Pure-Kernel `W_sigma` Verification Part 2 for `S1` (states 208..368)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P2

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

private def st_208 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F] [F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F] [F,F,T,F])] 1)
private def t1 : ShortTree := (PR 4 0)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F] t1 = true := rfl
private def h3 : HereWit := (DF 4)
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_208 1 [T] h3 = true := rfl
private def t4 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (HS (SW 209 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F,T] t4 = true := rfl
private def h6 : HereWit := (HS (SW 210 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h6_ok : checkHereWit certSigmaS1Tbl st_208 1 [T,T] h6 = true := rfl
private def h8 : HereWit := (HS (SW 211 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h8_ok : checkHereWit certSigmaS1Tbl st_208 1 [F,T,T] h8 = true := rfl
private def h10 : HereWit := (DF 4)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_208 1 [F,F,T,T] h10 = true := rfl
private def t11 : ShortTree := PF
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F,F,F,T,T] t11 = true := rfl
private def h13 : HereWit := (DF 4)
private theorem h13_ok : checkHereWit certSigmaS1Tbl st_208 1 [T,F,F,T,T] h13 = true := rfl
private def t14 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F,T,F,F,T,T] t14 = true := rfl
private def t15 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 212 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 6)))) PF) PF)) PF)
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T,T,F,F,T,T] t15 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t15
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T,F,F,T,T] t12 = true := checkShortTree_node_of h13_ok t14_ok t15_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F,F,T,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t16 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) PF) (PR 4 0))) PF) PF)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T,F,T,T] t16 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t16
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_208 1 F [F,T,T] t7 = true := checkShortTree_node_of h8_ok t9_ok t16_ok
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T,T,T] t17 = true := rfl
private def t5 : ShortTree := SN (some h6) t7 t17
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T,T] t5 = true := checkShortTree_node_of h6_ok t7_ok t17_ok
private def t2 : ShortTree := SN (some h3) t4 t5
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_208 1 F [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t5_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_208 1 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_208_ok : ∃ st mv, certSigmaS1Tbl.get 208 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_208) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 209 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 212 sl1 = true := rfl

private def st_213 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F,F])] 1)
private def t19 : ShortTree := (PR 4 0)
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F] t19 = true := rfl
private def h21 : HereWit := (DF 4)
private theorem h21_ok : checkHereWit certSigmaS1Tbl st_213 1 [T] h21 = true := rfl
private def t22 : ShortTree := (PR 4 0)
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F,T] t22 = true := rfl
private def h24 : HereWit := (HS (SW 214 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_213 1 [T,T] h24 = true := rfl
private def h26 : HereWit := (DF 4)
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_213 1 [F,T,T] h26 = true := rfl
private def h28 : HereWit := (DF 4)
private theorem h28_ok : checkHereWit certSigmaS1Tbl st_213 1 [F,F,T,T] h28 = true := rfl
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F,F,F,T,T] t29 = true := rfl
private def h31 : HereWit := (DF 4)
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_213 1 [T,F,F,T,T] h31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F,T,F,F,T,T] t32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 215 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T,T,F,F,T,T] t33 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T,F,F,T,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t27 : ShortTree := SN (some h28) t29 t30
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F,F,T,T] t27 = true := checkShortTree_node_of h28_ok t29_ok t30_ok
private def t34 : ShortTree := (PR 4 0)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T,F,T,T] t34 = true := rfl
private def t25 : ShortTree := SN (some h26) t27 t34
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_213 1 F [F,T,T] t25 = true := checkShortTree_node_of h26_ok t27_ok t34_ok
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T,T,T] t35 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t35
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T,T] t23 = true := checkShortTree_node_of h24_ok t25_ok t35_ok
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_213 1 F [T] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def t18 : ShortTree := SN none t19 t20
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_213 1 F [] t18 = true := checkShortTree_node_of rfl t19_ok t20_ok
private theorem st_213_ok : ∃ st mv, certSigmaS1Tbl.get 213 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_213) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t18) rfl (checkSigmaMove_freeze_of rfl rfl t18_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 214 sl2 = true := rfl

private def st_216 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T] [F,F,T,F,F,T])] 1)
private def t37 : ShortTree := (PR 4 0)
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F] t37 = true := rfl
private def h39 : HereWit := (HS (SW 217 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_216 1 [T] h39 = true := rfl
private def t40 : ShortTree := (PR 4 0)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F,T] t40 = true := rfl
private def h42 : HereWit := (DF 4)
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_216 1 [T,T] h42 = true := rfl
private def h44 : HereWit := (DF 4)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_216 1 [F,T,T] h44 = true := rfl
private def h46 : HereWit := (DF 4)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_216 1 [F,F,T,T] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F,F,F,T,T] t47 = true := rfl
private def h49 : HereWit := (DF 4)
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_216 1 [T,F,F,T,T] h49 = true := rfl
private def t50 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F,T,F,F,T,T] t50 = true := rfl
private def t51 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 218 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T,T,F,F,T,T] t51 = true := rfl
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T,F,F,T,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F,F,T,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t52 : ShortTree := (PR 4 0)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T,F,T,T] t52 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t52
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_216 1 F [F,T,T] t43 = true := checkShortTree_node_of h44_ok t45_ok t52_ok
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T,T,T] t53 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t53
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t53_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_216 1 F [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t36 : ShortTree := SN none t37 t38
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_216 1 F [] t36 = true := checkShortTree_node_of rfl t37_ok t38_ok
private theorem st_216_ok : ∃ st mv, certSigmaS1Tbl.get 216 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_216) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (PR 0 0) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 217 sl3 = true := rfl

private def st_219 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F])] 1)
private def t55 : ShortTree := (PL 4 0)
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_219 1 T [F] t55 = true := rfl
private def h57 : HereWit := (DF 4)
private theorem h57_ok : checkHereWit certSigmaS1Tbl st_219 1 [T] h57 = true := rfl
private def t58 : ShortTree := (PL 4 0)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,F] t58 = true := rfl
private def h60 : HereWit := (DF 4)
private theorem h60_ok : checkHereWit certSigmaS1Tbl st_219 1 [T,T] h60 = true := rfl
private def h62 : HereWit := (DF 4)
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_219 1 [T,T,F] h62 = true := rfl
private def h64 : HereWit := (DF 4)
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_219 1 [T,T,F,F] h64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,F,F,F] t65 = true := rfl
private def t66 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 220 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,F,F,T] t66 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,F,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,F,T] t67 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t67
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,F] t61 = true := checkShortTree_node_of h62_ok t63_ok t67_ok
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T,T] t68 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t68
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T,T] t59 = true := checkShortTree_node_of h60_ok t61_ok t68_ok
private def t56 : ShortTree := SN (some h57) t58 t59
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_219 1 T [T] t56 = true := checkShortTree_node_of h57_ok t58_ok t59_ok
private def t54 : ShortTree := SN none t55 t56
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_219 1 T [] t54 = true := checkShortTree_node_of rfl t55_ok t56_ok
private theorem st_219_ok : ∃ st mv, certSigmaS1Tbl.get 219 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_219) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 220 sl4 = true := rfl

private def st_221 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T])] 1)
private def t70 : ShortTree := (PR 4 0)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_221 1 F [F] t70 = true := rfl
private def h72 : HereWit := (DF 4)
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_221 1 [T] h72 = true := rfl
private def t73 : ShortTree := (PR 4 0)
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_221 1 F [F,T] t73 = true := rfl
private def h75 : HereWit := (DF 4)
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_221 1 [T,T] h75 = true := rfl
private def h77 : HereWit := (DF 4)
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_221 1 [F,T,T] h77 = true := rfl
private def h79 : HereWit := (DF 4)
private theorem h79_ok : checkHereWit certSigmaS1Tbl st_221 1 [F,F,T,T] h79 = true := rfl
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_221 1 F [F,F,F,T,T] t80 = true := rfl
private def t81 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 222 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_221 1 F [T,F,F,T,T] t81 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t81
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_221 1 F [F,F,T,T] t78 = true := checkShortTree_node_of h79_ok t80_ok t81_ok
private def t82 : ShortTree := (PR 4 0)
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_221 1 F [T,F,T,T] t82 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t82
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_221 1 F [F,T,T] t76 = true := checkShortTree_node_of h77_ok t78_ok t82_ok
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_221 1 F [T,T,T] t83 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t83
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_221 1 F [T,T] t74 = true := checkShortTree_node_of h75_ok t76_ok t83_ok
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_221 1 F [T] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t69 : ShortTree := SN none t70 t71
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_221 1 F [] t69 = true := checkShortTree_node_of rfl t70_ok t71_ok
private theorem st_221_ok : ∃ st mv, certSigmaS1Tbl.get 221 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_221) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t69) rfl (checkSigmaMove_freeze_of rfl rfl t69_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 222 sl5 = true := rfl

private def st_223 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T])] 1)
private def t85 : ShortTree := (PR 4 0)
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_223 1 F [F] t85 = true := rfl
private def h87 : HereWit := (DF 4)
private theorem h87_ok : checkHereWit certSigmaS1Tbl st_223 1 [T] h87 = true := rfl
private def t88 : ShortTree := (PR 4 0)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_223 1 F [F,T] t88 = true := rfl
private def h90 : HereWit := (DF 4)
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_223 1 [T,T] h90 = true := rfl
private def h92 : HereWit := (DF 4)
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_223 1 [F,T,T] h92 = true := rfl
private def h94 : HereWit := (DF 4)
private theorem h94_ok : checkHereWit certSigmaS1Tbl st_223 1 [F,F,T,T] h94 = true := rfl
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_223 1 F [F,F,F,T,T] t95 = true := rfl
private def t96 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 224 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_223 1 F [T,F,F,T,T] t96 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_223 1 F [F,F,T,T] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t97 : ShortTree := (PR 4 0)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_223 1 F [T,F,T,T] t97 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t97
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_223 1 F [F,T,T] t91 = true := checkShortTree_node_of h92_ok t93_ok t97_ok
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_223 1 F [T,T,T] t98 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t98
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_223 1 F [T,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t98_ok
private def t86 : ShortTree := SN (some h87) t88 t89
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_223 1 F [T] t86 = true := checkShortTree_node_of h87_ok t88_ok t89_ok
private def t84 : ShortTree := SN none t85 t86
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_223 1 F [] t84 = true := checkShortTree_node_of rfl t85_ok t86_ok
private theorem st_223_ok : ∃ st mv, certSigmaS1Tbl.get 223 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_223) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t84) rfl (checkSigmaMove_freeze_of rfl rfl t84_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 224 sl6 = true := rfl

private def st_225 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F])] 1)
private def t100 : ShortTree := (PR 4 0)
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_225 1 F [F] t100 = true := rfl
private def h102 : HereWit := (DF 4)
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_225 1 [T] h102 = true := rfl
private def t103 : ShortTree := (PR 4 0)
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_225 1 F [F,T] t103 = true := rfl
private def h105 : HereWit := (DF 4)
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_225 1 [T,T] h105 = true := rfl
private def h107 : HereWit := (DF 4)
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_225 1 [F,T,T] h107 = true := rfl
private def h109 : HereWit := (DF 4)
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_225 1 [F,F,T,T] h109 = true := rfl
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_225 1 F [F,F,F,T,T] t110 = true := rfl
private def t111 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 226 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_225 1 F [T,F,F,T,T] t111 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_225 1 F [F,F,T,T] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t112 : ShortTree := (PR 4 0)
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_225 1 F [T,F,T,T] t112 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t112
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_225 1 F [F,T,T] t106 = true := checkShortTree_node_of h107_ok t108_ok t112_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_225 1 F [T,T,T] t113 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t113
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_225 1 F [T,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t113_ok
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_225 1 F [T] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t99 : ShortTree := SN none t100 t101
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_225 1 F [] t99 = true := checkShortTree_node_of rfl t100_ok t101_ok
private theorem st_225_ok : ∃ st mv, certSigmaS1Tbl.get 225 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_225) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t99) rfl (checkSigmaMove_freeze_of rfl rfl t99_ok)

private def sl7 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 226 sl7 = true := rfl

private def st_227 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F])] 1)
private def t115 : ShortTree := (PR 4 0)
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_227 1 F [F] t115 = true := rfl
private def h117 : HereWit := (DF 4)
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_227 1 [T] h117 = true := rfl
private def t118 : ShortTree := (PR 4 0)
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_227 1 F [F,T] t118 = true := rfl
private def h120 : HereWit := (DF 4)
private theorem h120_ok : checkHereWit certSigmaS1Tbl st_227 1 [T,T] h120 = true := rfl
private def h122 : HereWit := (DF 4)
private theorem h122_ok : checkHereWit certSigmaS1Tbl st_227 1 [F,T,T] h122 = true := rfl
private def h124 : HereWit := (DF 4)
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_227 1 [F,F,T,T] h124 = true := rfl
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_227 1 F [F,F,F,T,T] t125 = true := rfl
private def t126 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 228 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_227 1 F [T,F,F,T,T] t126 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_227 1 F [F,F,T,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t127 : ShortTree := (PR 4 0)
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_227 1 F [T,F,T,T] t127 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t127
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_227 1 F [F,T,T] t121 = true := checkShortTree_node_of h122_ok t123_ok t127_ok
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_227 1 F [T,T,T] t128 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t128
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_227 1 F [T,T] t119 = true := checkShortTree_node_of h120_ok t121_ok t128_ok
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_227 1 F [T] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t114 : ShortTree := SN none t115 t116
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_227 1 F [] t114 = true := checkShortTree_node_of rfl t115_ok t116_ok
private theorem st_227_ok : ∃ st mv, certSigmaS1Tbl.get 227 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_227) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t114) rfl (checkSigmaMove_freeze_of rfl rfl t114_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 228 sl8 = true := rfl

private def st_229 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t130 : ShortTree := (PR 4 0)
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_229 1 F [F] t130 = true := rfl
private def h132 : HereWit := (DF 4)
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_229 1 [T] h132 = true := rfl
private def t133 : ShortTree := (PR 4 0)
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_229 1 F [F,T] t133 = true := rfl
private def h135 : HereWit := (DF 4)
private theorem h135_ok : checkHereWit certSigmaS1Tbl st_229 1 [T,T] h135 = true := rfl
private def h137 : HereWit := (DF 4)
private theorem h137_ok : checkHereWit certSigmaS1Tbl st_229 1 [F,T,T] h137 = true := rfl
private def h139 : HereWit := (DF 4)
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_229 1 [F,F,T,T] h139 = true := rfl
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_229 1 F [F,F,F,T,T] t140 = true := rfl
private def t141 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 230 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_229 1 F [T,F,F,T,T] t141 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_229 1 F [F,F,T,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def t142 : ShortTree := (PR 4 0)
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_229 1 F [T,F,T,T] t142 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t142
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_229 1 F [F,T,T] t136 = true := checkShortTree_node_of h137_ok t138_ok t142_ok
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_229 1 F [T,T,T] t143 = true := rfl
private def t134 : ShortTree := SN (some h135) t136 t143
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_229 1 F [T,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t143_ok
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_229 1 F [T] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t129 : ShortTree := SN none t130 t131
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_229 1 F [] t129 = true := checkShortTree_node_of rfl t130_ok t131_ok
private theorem st_229_ok : ∃ st mv, certSigmaS1Tbl.get 229 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_229) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t129) rfl (checkSigmaMove_freeze_of rfl rfl t129_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 1 T (LS (SW 505 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 230 sl9 = true := rfl

private def st_232 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F])] 1)
private def t144 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_232 1 T [] t144 = true := rfl
private theorem st_232_ok : ∃ st mv, certSigmaS1Tbl.get 232 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_232) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t144) rfl (checkSigmaMove_freeze_of rfl rfl t144_ok)

private def st_233 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F])] 1)
private def t145 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_233 1 T [] t145 = true := rfl
private theorem st_233_ok : ∃ st mv, certSigmaS1Tbl.get 233 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_233) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t145) rfl (checkSigmaMove_freeze_of rfl rfl t145_ok)

private def st_234 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F,T])] 1)
private def t146 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_234 1 T [] t146 = true := rfl
private theorem st_234_ok : ∃ st mv, certSigmaS1Tbl.get 234 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_234) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t146) rfl (checkSigmaMove_freeze_of rfl rfl t146_ok)

private def st_235 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F])] 1)
private def t147 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_235 1 T [] t147 = true := rfl
private theorem st_235_ok : ∃ st mv, certSigmaS1Tbl.get 235 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_235) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t147) rfl (checkSigmaMove_freeze_of rfl rfl t147_ok)

private def st_236 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F])] 1)
private def t148 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_236 1 T [] t148 = true := rfl
private theorem st_236_ok : ∃ st mv, certSigmaS1Tbl.get 236 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_236) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t148) rfl (checkSigmaMove_freeze_of rfl rfl t148_ok)

private def st_237 : SState := (SS [(SF [0] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F,T])] 1)
private def t150 : ShortTree := (PL 4 0)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_237 1 T [F] t150 = true := rfl
private def h152 : HereWit := (HS (SW 238 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_237 1 [T] h152 = true := rfl
private def h154 : HereWit := (DF 4)
private theorem h154_ok : checkHereWit certSigmaS1Tbl st_237 1 [T,F] h154 = true := rfl
private def h156 : HereWit := (DF 4)
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_237 1 [T,F,F] h156 = true := rfl
private def t157 : ShortTree := PF
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,F,F] t157 = true := rfl
private def h159 : HereWit := (DF 4)
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_237 1 [T,F,F,T] h159 = true := rfl
private def t160 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,F,T,F] t160 = true := rfl
private def t161 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 239 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,F,T,T] t161 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t161
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,F,T] t158 = true := checkShortTree_node_of h159_ok t160_ok t161_ok
private def t155 : ShortTree := SN (some h156) t157 t158
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t158_ok
private def t162 : ShortTree := (PL 4 0)
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F,T] t162 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t162
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t162_ok
private def t163 : ShortTree := (PL 4 0)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T,T] t163 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t163
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_237 1 T [T] t151 = true := checkShortTree_node_of h152_ok t153_ok t163_ok
private def t149 : ShortTree := SN none t150 t151
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_237 1 T [] t149 = true := checkShortTree_node_of rfl t150_ok t151_ok
private theorem st_237_ok : ∃ st mv, certSigmaS1Tbl.get 237 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_237) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t149) rfl (checkSigmaMove_freeze_of rfl rfl t149_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 238 sl10 = true := rfl

private def st_240 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T])] 1)
private def h166 : HereWit := (DF 4)
private theorem h166_ok : checkHereWit certSigmaS1Tbl st_240 1 [F] h166 = true := rfl
private def h168 : HereWit := (DF 4)
private theorem h168_ok : checkHereWit certSigmaS1Tbl st_240 1 [F,F] h168 = true := rfl
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,F,F] t169 = true := rfl
private def h171 : HereWit := (DF 4)
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_240 1 [F,F,T] h171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,F,T,F] t172 = true := rfl
private def t173 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 241 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,F,T,T] t173 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t174 : ShortTree := (PL 4 0)
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F,T] t174 = true := rfl
private def t165 : ShortTree := SN (some h166) t167 t174
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_240 1 T [F] t165 = true := checkShortTree_node_of h166_ok t167_ok t174_ok
private def t175 : ShortTree := (PL 4 0)
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_240 1 T [T] t175 = true := rfl
private def t164 : ShortTree := SN none t165 t175
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_240 1 T [] t164 = true := checkShortTree_node_of rfl t165_ok t175_ok
private theorem st_240_ok : ∃ st mv, certSigmaS1Tbl.get 240 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_240) (mv := MF 1 T (LS (SW 506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t164) rfl (checkSigmaMove_freeze_of rfl rfl t164_ok)

private def st_241 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 0)
private def h178 : HereWit := (DF 0)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_241 0 [F] h178 = true := rfl
private def h180 : HereWit := (DF 0)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_241 0 [F,F] h180 = true := rfl
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,F,F] t181 = true := rfl
private def h183 : HereWit := (DF 0)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_241 0 [F,F,T] h183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,F,T,F] t184 = true := rfl
private def t185 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,F,T,T] t185 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,F,T] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t186 : ShortTree := (PL 0 0)
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F,T] t186 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t186
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_241 0 T [F] t177 = true := checkShortTree_node_of h178_ok t179_ok t186_ok
private def t187 : ShortTree := (PL 0 0)
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_241 0 T [T] t187 = true := rfl
private def t176 : ShortTree := SN none t177 t187
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_241 0 T [] t176 = true := checkShortTree_node_of rfl t177_ok t187_ok
private theorem st_241_ok : ∃ st mv, certSigmaS1Tbl.get 241 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_241) (mv := MF 0 T (LS (SW 507 0 1 0 0 [0,1,2,3,4,5,6])) t176) rfl (checkSigmaMove_freeze_of rfl rfl t176_ok)

private def st_242 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F])] 1)
private def h190 : HereWit := (DF 4)
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_242 1 [F] h190 = true := rfl
private def t191 : ShortTree := (PL 4 0)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_242 1 T [F,F] t191 = true := rfl
private def h193 : HereWit := (DF 4)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_242 1 [F,T] h193 = true := rfl
private def t194 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 243 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) PF) PF)))
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_242 1 T [F,T,F] t194 = true := rfl
private def t195 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 244 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 245 0 2 0 0 [0,4,1,2,3,6,5]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_242 1 T [F,T,T] t195 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_242 1 T [F,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_242 1 T [F] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t196 : ShortTree := (PL 4 0)
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_242 1 T [T] t196 = true := rfl
private def t188 : ShortTree := SN none t189 t196
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_242 1 T [] t188 = true := checkShortTree_node_of rfl t189_ok t196_ok
private theorem st_242_ok : ∃ st mv, certSigmaS1Tbl.get 242 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_242) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t188) rfl (checkSigmaMove_freeze_of rfl rfl t188_ok)

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 243 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 245 sl12 = true := rfl

private def st_246 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F])] 1)
private def t198 : ShortTree := (PL 4 0)
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_246 1 T [F] t198 = true := rfl
private def h200 : HereWit := (DF 4)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_246 1 [T] h200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 247 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF) PF))) PF) PF)))
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_246 1 T [T,F] t201 = true := rfl
private def h203 : HereWit := (DF 4)
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_246 1 [T,T] h203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 248 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 249 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_246 1 T [T,T,F] t204 = true := rfl
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_246 1 T [T,T,T] t205 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_246 1 T [T,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_246 1 T [T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t197 : ShortTree := SN none t198 t199
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_246 1 T [] t197 = true := checkShortTree_node_of rfl t198_ok t199_ok
private theorem st_246_ok : ∃ st mv, certSigmaS1Tbl.get 246 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_246) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t197) rfl (checkSigmaMove_freeze_of rfl rfl t197_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 247 sl13 = true := rfl

private def st_250 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T])] 1)
private def t207 : ShortTree := (PR 4 0)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_250 1 F [F] t207 = true := rfl
private def h209 : HereWit := (DF 4)
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_250 1 [T] h209 = true := rfl
private def h211 : HereWit := (DF 4)
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_250 1 [F,T] h211 = true := rfl
private def t212 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 251 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (HS (SW 252 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF)))
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_250 1 F [F,F,T] t212 = true := rfl
private def t213 : ShortTree := (PR 4 0)
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_250 1 F [T,F,T] t213 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_250 1 F [F,T] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t214 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 253 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_250 1 F [T,T] t214 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t214
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_250 1 F [T] t208 = true := checkShortTree_node_of h209_ok t210_ok t214_ok
private def t206 : ShortTree := SN none t207 t208
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_250 1 F [] t206 = true := checkShortTree_node_of rfl t207_ok t208_ok
private theorem st_250_ok : ∃ st mv, certSigmaS1Tbl.get 250 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_250) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t206) rfl (checkSigmaMove_freeze_of rfl rfl t206_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 251 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 253 sl15 = true := rfl

private def st_254 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F])] 1)
private def t215 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 255 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_254 1 T [] t215 = true := rfl
private theorem st_254_ok : ∃ st mv, certSigmaS1Tbl.get 254 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_254) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t215) rfl (checkSigmaMove_freeze_of rfl rfl t215_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 255 sl16 = true := rfl

private def st_256 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T])] 1)
private def t216 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 257 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_256 1 T [] t216 = true := rfl
private theorem st_256_ok : ∃ st mv, certSigmaS1Tbl.get 256 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_256) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t216) rfl (checkSigmaMove_freeze_of rfl rfl t216_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 257 sl17 = true := rfl

private def st_258 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T])] 1)
private def t217 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 259 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_258 1 T [] t217 = true := rfl
private theorem st_258_ok : ∃ st mv, certSigmaS1Tbl.get 258 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_258) (mv := MF 1 T (LS (SW 508 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t217) rfl (checkSigmaMove_freeze_of rfl rfl t217_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 509 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 259 sl18 = true := rfl

private def st_260 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T])] 1)
private def h220 : HereWit := (DF 4)
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_260 1 [F] h220 = true := rfl
private def h222 : HereWit := (DF 4)
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_260 1 [F,F] h222 = true := rfl
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,F,F] t223 = true := rfl
private def h225 : HereWit := (HS (SW 207 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_260 1 [F,F,T] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 224 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,F,T,F] t226 = true := rfl
private def t227 : ShortTree := (PL 4 0)
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,F,T,T] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t228 : ShortTree := (PL 4 0)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F,T] t228 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t228
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_260 1 T [F] t219 = true := checkShortTree_node_of h220_ok t221_ok t228_ok
private def t229 : ShortTree := (PL 4 0)
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_260 1 T [T] t229 = true := rfl
private def t218 : ShortTree := SN none t219 t229
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_260 1 T [] t218 = true := checkShortTree_node_of rfl t219_ok t229_ok
private theorem st_260_ok : ∃ st mv, certSigmaS1Tbl.get 260 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_260) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t218) rfl (checkSigmaMove_freeze_of rfl rfl t218_ok)

private def st_261 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F])] 1)
private def h232 : HereWit := (DF 4)
private theorem h232_ok : checkHereWit certSigmaS1Tbl st_261 1 [F] h232 = true := rfl
private def t233 : ShortTree := (PL 4 0)
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,F] t233 = true := rfl
private def h235 : HereWit := (HS (SW 262 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_261 1 [F,T] h235 = true := rfl
private def h237 : HereWit := (DF 4)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_261 1 [F,T,F] h237 = true := rfl
private def h239 : HereWit := (DF 4)
private theorem h239_ok : checkHereWit certSigmaS1Tbl st_261 1 [F,T,F,F] h239 = true := rfl
private def t240 : ShortTree := PF
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,F,F] t240 = true := rfl
private def h242 : HereWit := (DF 4)
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_261 1 [F,T,F,F,T] h242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 263 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,F,T,F] t243 = true := rfl
private def t244 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,F,T,T] t244 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t244
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t244_ok
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,F] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t245 : ShortTree := (PL 4 0)
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F,T] t245 = true := rfl
private def t236 : ShortTree := SN (some h237) t238 t245
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,F] t236 = true := checkShortTree_node_of h237_ok t238_ok t245_ok
private def t246 : ShortTree := (PL 4 0)
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T,T] t246 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t246
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t246_ok
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_261 1 T [F] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t247 : ShortTree := (PL 4 0)
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_261 1 T [T] t247 = true := rfl
private def t230 : ShortTree := SN none t231 t247
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_261 1 T [] t230 = true := checkShortTree_node_of rfl t231_ok t247_ok
private theorem st_261_ok : ∃ st mv, certSigmaS1Tbl.get 261 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_261) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 0 0))) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 262 sl19 = true := rfl

private def st_264 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 1)
private def t249 : ShortTree := (PL 4 0)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_264 1 T [F] t249 = true := rfl
private def h251 : HereWit := (HS (SW 265 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_264 1 [T] h251 = true := rfl
private def h253 : HereWit := (DF 4)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_264 1 [T,F] h253 = true := rfl
private def h255 : HereWit := (DF 4)
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_264 1 [T,F,F] h255 = true := rfl
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,F,F] t256 = true := rfl
private def h258 : HereWit := (DF 4)
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_264 1 [T,F,F,T] h258 = true := rfl
private def t259 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 266 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,F,T,F] t259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,F,T,T] t260 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,F,T] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,F] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t261 : ShortTree := (PL 4 0)
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F,T] t261 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t261
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,F] t252 = true := checkShortTree_node_of h253_ok t254_ok t261_ok
private def t262 : ShortTree := (PL 4 0)
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T,T] t262 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t262
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_264 1 T [T] t250 = true := checkShortTree_node_of h251_ok t252_ok t262_ok
private def t248 : ShortTree := SN none t249 t250
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_264 1 T [] t248 = true := checkShortTree_node_of rfl t249_ok t250_ok
private theorem st_264_ok : ∃ st mv, certSigmaS1Tbl.get 264 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_264) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t248) rfl (checkSigmaMove_freeze_of rfl rfl t248_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 265 sl20 = true := rfl

private def st_267 : SState := (SS [(SF [0] [] [F,F,T,T] [F,F,T,T]),(SF [0,0] [[F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T] [F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T] [F,F,T,T])] 1)
private def h265 : HereWit := (DF 4)
private theorem h265_ok : checkHereWit certSigmaS1Tbl st_267 1 [F] h265 = true := rfl
private def h267 : HereWit := (DF 4)
private theorem h267_ok : checkHereWit certSigmaS1Tbl st_267 1 [F,F] h267 = true := rfl
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,F,F] t268 = true := rfl
private def h270 : HereWit := (HS (SW 206 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_267 1 [F,F,T] h270 = true := rfl
private def t271 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0))
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,F,T,F] t271 = true := rfl
private def t272 : ShortTree := (PL 4 0)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,F,T,T] t272 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,F,T] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,F] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t273 : ShortTree := (PL 4 0)
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F,T] t273 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t273
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_267 1 T [F] t264 = true := checkShortTree_node_of h265_ok t266_ok t273_ok
private def t274 : ShortTree := (PL 4 0)
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_267 1 T [T] t274 = true := rfl
private def t263 : ShortTree := SN none t264 t274
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_267 1 T [] t263 = true := checkShortTree_node_of rfl t264_ok t274_ok
private theorem st_267_ok : ∃ st mv, certSigmaS1Tbl.get 267 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_267) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t263) rfl (checkSigmaMove_freeze_of rfl rfl t263_ok)

private def st_268 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T,F])] 1)
private def h277 : HereWit := (DF 4)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_268 1 [F] h277 = true := rfl
private def t278 : ShortTree := (PL 4 0)
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,F] t278 = true := rfl
private def h280 : HereWit := (HS (SW 269 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h280_ok : checkHereWit certSigmaS1Tbl st_268 1 [F,T] h280 = true := rfl
private def h282 : HereWit := (DF 4)
private theorem h282_ok : checkHereWit certSigmaS1Tbl st_268 1 [F,T,F] h282 = true := rfl
private def h284 : HereWit := (DF 4)
private theorem h284_ok : checkHereWit certSigmaS1Tbl st_268 1 [F,T,F,F] h284 = true := rfl
private def t285 : ShortTree := PF
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,F,F,F] t285 = true := rfl
private def t286 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,F,F,T] t286 = true := rfl
private def t283 : ShortTree := SN (some h284) t285 t286
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,F,F] t283 = true := checkShortTree_node_of h284_ok t285_ok t286_ok
private def t287 : ShortTree := (PL 4 0)
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,F,T] t287 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t287
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t287_ok
private def t288 : ShortTree := (PL 4 0)
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T,T] t288 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t288
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F,T] t279 = true := checkShortTree_node_of h280_ok t281_ok t288_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_268 1 T [F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t289 : ShortTree := (PL 4 0)
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_268 1 T [T] t289 = true := rfl
private def t275 : ShortTree := SN none t276 t289
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_268 1 T [] t275 = true := checkShortTree_node_of rfl t276_ok t289_ok
private theorem st_268_ok : ∃ st mv, certSigmaS1Tbl.get 268 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_268) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t275) rfl (checkSigmaMove_freeze_of rfl rfl t275_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (PL 0 0))) (PL 0 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 269 sl21 = true := rfl

private def st_270 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F,F])] 1)
private def t291 : ShortTree := (PL 4 0)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_270 1 T [F] t291 = true := rfl
private def h293 : HereWit := (HS (SW 271 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_270 1 [T] h293 = true := rfl
private def h295 : HereWit := (DF 4)
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_270 1 [T,F] h295 = true := rfl
private def h297 : HereWit := (DF 4)
private theorem h297_ok : checkHereWit certSigmaS1Tbl st_270 1 [T,F,F] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,F,F] t298 = true := rfl
private def h300 : HereWit := (DF 4)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_270 1 [T,F,F,T] h300 = true := rfl
private def t301 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 272 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,F,T,F] t301 = true := rfl
private def t302 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,F,T,T] t302 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,F] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t303 : ShortTree := (PL 4 0)
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F,T] t303 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t303
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t303_ok
private def t304 : ShortTree := (PL 4 0)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T,T] t304 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t304
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_270 1 T [T] t292 = true := checkShortTree_node_of h293_ok t294_ok t304_ok
private def t290 : ShortTree := SN none t291 t292
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_270 1 T [] t290 = true := checkShortTree_node_of rfl t291_ok t292_ok
private theorem st_270_ok : ∃ st mv, certSigmaS1Tbl.get 270 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_270) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t290) rfl (checkSigmaMove_freeze_of rfl rfl t290_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 271 sl22 = true := rfl

private def st_273 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 1)
private def h307 : HereWit := (DF 4)
private theorem h307_ok : checkHereWit certSigmaS1Tbl st_273 1 [F] h307 = true := rfl
private def h309 : HereWit := (DF 4)
private theorem h309_ok : checkHereWit certSigmaS1Tbl st_273 1 [F,F] h309 = true := rfl
private def t310 : ShortTree := PF
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,F,F] t310 = true := rfl
private def h312 : HereWit := (DF 4)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_273 1 [F,F,T] h312 = true := rfl
private def t313 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 241 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 259 0 2 0 0 [4,0,2,1,3,5,6]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,F,T,F] t313 = true := rfl
private def t314 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,F,T,T] t314 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,F,T] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,F] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t315 : ShortTree := (PL 4 0)
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F,T] t315 = true := rfl
private def t306 : ShortTree := SN (some h307) t308 t315
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_273 1 T [F] t306 = true := checkShortTree_node_of h307_ok t308_ok t315_ok
private def t316 : ShortTree := (PL 4 0)
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_273 1 T [T] t316 = true := rfl
private def t305 : ShortTree := SN none t306 t316
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_273 1 T [] t305 = true := checkShortTree_node_of rfl t306_ok t316_ok
private theorem st_273_ok : ∃ st mv, certSigmaS1Tbl.get 273 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_273) (mv := MF 1 T (LS (SW 510 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t305) rfl (checkSigmaMove_freeze_of rfl rfl t305_ok)

private def st_274 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 1)
private def h319 : HereWit := (DF 4)
private theorem h319_ok : checkHereWit certSigmaS1Tbl st_274 1 [F] h319 = true := rfl
private def t320 : ShortTree := (PL 4 0)
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_274 1 T [F,F] t320 = true := rfl
private def h322 : HereWit := (DF 4)
private theorem h322_ok : checkHereWit certSigmaS1Tbl st_274 1 [F,T] h322 = true := rfl
private def t323 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 275 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 276 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_274 1 T [F,T,F] t323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_274 1 T [F,T,T] t324 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_274 1 T [F,T] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t318 : ShortTree := SN (some h319) t320 t321
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_274 1 T [F] t318 = true := checkShortTree_node_of h319_ok t320_ok t321_ok
private def t325 : ShortTree := (PL 4 0)
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_274 1 T [T] t325 = true := rfl
private def t317 : ShortTree := SN none t318 t325
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_274 1 T [] t317 = true := checkShortTree_node_of rfl t318_ok t325_ok
private theorem st_274_ok : ∃ st mv, certSigmaS1Tbl.get 274 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_274) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t317) rfl (checkSigmaMove_freeze_of rfl rfl t317_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 275 sl23 = true := rfl

private def st_277 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F])] 1)
private def t327 : ShortTree := (PL 4 0)
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_277 1 T [F] t327 = true := rfl
private def h329 : HereWit := (DF 4)
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_277 1 [T] h329 = true := rfl
private def h331 : HereWit := (DF 4)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_277 1 [T,F] h331 = true := rfl
private def t332 : ShortTree := (PL 4 0)
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,F,F] t332 = true := rfl
private def h334 : HereWit := (DF 4)
private theorem h334_ok : checkHereWit certSigmaS1Tbl st_277 1 [T,F,T] h334 = true := rfl
private def t335 : ShortTree := PF
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,F,T,F] t335 = true := rfl
private def t336 : ShortTree := (SN (some (HS (SW 278 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (HS (SW 279 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) PF)) PF) PF))) PF) PF)
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,F,T,T] t336 = true := rfl
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,F,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t337 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T,T] t337 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t337
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_277 1 T [T] t328 = true := checkShortTree_node_of h329_ok t330_ok t337_ok
private def t326 : ShortTree := SN none t327 t328
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_277 1 T [] t326 = true := checkShortTree_node_of rfl t327_ok t328_ok
private theorem st_277_ok : ∃ st mv, certSigmaS1Tbl.get 277 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_277) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 278 sl24 = true := rfl

private def st_280 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T])] 1)
private def t339 : ShortTree := (PR 4 0)
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_280 1 F [F] t339 = true := rfl
private def h341 : HereWit := (DF 4)
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_280 1 [T] h341 = true := rfl
private def t342 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_280 1 F [F,T] t342 = true := rfl
private def h344 : HereWit := (DF 4)
private theorem h344_ok : checkHereWit certSigmaS1Tbl st_280 1 [T,T] h344 = true := rfl
private def h346 : HereWit := (HS (SW 281 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_280 1 [F,T,T] h346 = true := rfl
private def t347 : ShortTree := (PR 4 0)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_280 1 F [F,F,T,T] t347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 282 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF))) PF) PF)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_280 1 F [T,F,T,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_280 1 F [F,T,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_280 1 F [T,T,T] t349 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t349
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_280 1 F [T,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t349_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_280 1 F [T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t338 : ShortTree := SN none t339 t340
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_280 1 F [] t338 = true := checkShortTree_node_of rfl t339_ok t340_ok
private theorem st_280_ok : ∃ st mv, certSigmaS1Tbl.get 280 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_280) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 281 sl25 = true := rfl

private def st_283 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t351 : ShortTree := (PL 4 0)
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_283 1 T [F] t351 = true := rfl
private def h353 : HereWit := (DF 4)
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_283 1 [T] h353 = true := rfl
private def t354 : ShortTree := (PL 4 0)
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,F] t354 = true := rfl
private def h356 : HereWit := (DF 4)
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_283 1 [T,T] h356 = true := rfl
private def h358 : HereWit := (DF 4)
private theorem h358_ok : checkHereWit certSigmaS1Tbl st_283 1 [T,T,F] h358 = true := rfl
private def h360 : HereWit := (DF 4)
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_283 1 [T,T,F,F] h360 = true := rfl
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,F,F,F] t361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 284 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,F,F,T] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,F,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t363 : ShortTree := PF
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,F,T] t363 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t363
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,F] t357 = true := checkShortTree_node_of h358_ok t359_ok t363_ok
private def t364 : ShortTree := PF
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T,T] t364 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t364
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t364_ok
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_283 1 T [T] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t350 : ShortTree := SN none t351 t352
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_283 1 T [] t350 = true := checkShortTree_node_of rfl t351_ok t352_ok
private theorem st_283_ok : ∃ st mv, certSigmaS1Tbl.get 283 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_283) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t350) rfl (checkSigmaMove_freeze_of rfl rfl t350_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 284 sl26 = true := rfl

private def st_285 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t366 : ShortTree := (PL 4 0)
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_285 1 T [F] t366 = true := rfl
private def h368 : HereWit := (DF 4)
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_285 1 [T] h368 = true := rfl
private def h370 : HereWit := (DF 4)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_285 1 [T,F] h370 = true := rfl
private def h372 : HereWit := (DF 4)
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_285 1 [T,F,F] h372 = true := rfl
private def t373 : ShortTree := PF
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,F,F] t373 = true := rfl
private def h375 : HereWit := (DF 4)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_285 1 [T,F,F,T] h375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (HS (SW 286 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,F,T,F] t376 = true := rfl
private def t377 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,F,T,T] t377 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t371 : ShortTree := SN (some h372) t373 t374
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,F] t371 = true := checkShortTree_node_of h372_ok t373_ok t374_ok
private def t378 : ShortTree := (PL 4 0)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F,T] t378 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t378
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,F] t369 = true := checkShortTree_node_of h370_ok t371_ok t378_ok
private def t379 : ShortTree := (PL 4 0)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T,T] t379 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t379
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_285 1 T [T] t367 = true := checkShortTree_node_of h368_ok t369_ok t379_ok
private def t365 : ShortTree := SN none t366 t367
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_285 1 T [] t365 = true := checkShortTree_node_of rfl t366_ok t367_ok
private theorem st_285_ok : ∃ st mv, certSigmaS1Tbl.get 285 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_285) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t365) rfl (checkSigmaMove_freeze_of rfl rfl t365_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 286 sl27 = true := rfl

private def st_287 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T,T])] 1)
private def t380 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_287 1 T [] t380 = true := rfl
private theorem st_287_ok : ∃ st mv, certSigmaS1Tbl.get 287 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_287) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t380) rfl (checkSigmaMove_freeze_of rfl rfl t380_ok)

private def st_288 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t381 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_288 1 T [] t381 = true := rfl
private theorem st_288_ok : ∃ st mv, certSigmaS1Tbl.get 288 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_288) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t381) rfl (checkSigmaMove_freeze_of rfl rfl t381_ok)

private def st_289 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T] [F,T])] 1)
private def lst_289 : SState := ⟨st_289.frags, setBit4 st_289.lmask 1⟩
private def d382_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl lst_289 A0 0 F 4 d382_tl = true := rfl
private def d383_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 5 d383_tl = true := rfl
private def d384 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)])
private theorem d384_ok : checkDesubTree certSigmaS1Tbl lst_289 ((A0.setP 0 3).setS 1 4) d384 = true := rfl
private def d383_l4 : List DesubTree := d384 :: d383_tl
private theorem d383_l4_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 4 d383_l4 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DG 2 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl lst_289 ((A0.setP 0 3).setS 1 3) d385 = true := rfl
private def d383_l3 : List DesubTree := d385 :: d383_l4
private theorem d383_l3_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 3 d383_l3 = true := checkDesubChildren_cons_of d385_ok d383_l4_ok
private def d386 : DesubTree := (DG 2 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl lst_289 ((A0.setP 0 3).setS 1 2) d386 = true := rfl
private def d383_l2 : List DesubTree := d386 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 2 d383_l2 = true := checkDesubChildren_cons_of d386_ok d383_l3_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl lst_289 ((A0.setP 0 3).setS 1 1) d387 = true := rfl
private def d383_l1 : List DesubTree := d387 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 1 d383_l1 = true := checkDesubChildren_cons_of d387_ok d383_l2_ok
private def d388 : DesubTree := (DG 2 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl lst_289 ((A0.setP 0 3).setS 1 0) d388 = true := rfl
private def d383_l0 : List DesubTree := d388 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS1Tbl lst_289 (A0.setP 0 3) 1 T 0 d383_l0 = true := checkDesubChildren_cons_of d388_ok d383_l1_ok
private def d383 : DesubTree := BS 1 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS1Tbl lst_289 (A0.setP 0 3) d383 = true := checkDesubTree_branchS_of rfl d383_l0_ok
private def d382_l3 : List DesubTree := d383 :: d382_tl
private theorem d382_l3_ok : checkDesubChildren certSigmaS1Tbl lst_289 A0 0 F 3 d382_l3 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d389 : DesubTree := (DR 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl lst_289 (A0.setP 0 2) d389 = true := rfl
private def d382_l2 : List DesubTree := d389 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl lst_289 A0 0 F 2 d382_l2 = true := checkDesubChildren_cons_of d389_ok d382_l3_ok
private def d390 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl lst_289 (A0.setP 0 1) d390 = true := rfl
private def d382_l1 : List DesubTree := d390 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl lst_289 A0 0 F 1 d382_l1 = true := checkDesubChildren_cons_of d390_ok d382_l2_ok
private def d391 : DesubTree := (DR 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl lst_289 (A0.setP 0 0) d391 = true := rfl
private def d382_l0 : List DesubTree := d391 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl lst_289 A0 0 F 0 d382_l0 = true := checkDesubChildren_cons_of d391_ok d382_l1_ok
private def d382 : DesubTree := BP 0 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl lst_289 A0 d382 = true := checkDesubTree_branchP_of rfl d382_l0_ok
private def h394 : HereWit := (HS (SW 186 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h394_ok : checkHereWit certSigmaS1Tbl st_289 1 [F] h394 = true := rfl
private def t395 : ShortTree := (PR 4 0)
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,F] t395 = true := rfl
private def h397 : HereWit := (HS (SW 290 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_289 1 [T,F] h397 = true := rfl
private def t398 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 291 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) (SN (some (DF 4)) (SN (some (HS (SW 292 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,T,F] t398 = true := rfl
private def h400 : HereWit := (DF 4)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_289 1 [T,T,F] h400 = true := rfl
private def h402 : HereWit := (HS (SW 293 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h402_ok : checkHereWit certSigmaS1Tbl st_289 1 [F,T,T,F] h402 = true := rfl
private def t403 : ShortTree := (SN (some (HS (SW 269 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 262 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 6))) PF) PF)) PF)))
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,F,T,T,F] t403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,F,T,T,F] t404 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,T,T,F] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t405 : ShortTree := PF
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,T,T,F] t405 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t405
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,T,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t405_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,F] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def h407 : HereWit := (DF 4)
private theorem h407_ok : checkHereWit certSigmaS1Tbl st_289 1 [T] h407 = true := rfl
private def h409 : HereWit := (DF 4)
private theorem h409_ok : checkHereWit certSigmaS1Tbl st_289 1 [F,T] h409 = true := rfl
private def h411 : HereWit := (DF 6)
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_289 1 [F,F,T] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,F,F,T] t412 = true := rfl
private def h414 : HereWit := (HS (SW 294 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_289 1 [T,F,F,T] h414 = true := rfl
private def t415 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (HS (SW 295 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF)
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,T,F,F,T] t415 = true := rfl
private def t416 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,T,F,F,T] t416 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t416
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,F,F,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t416_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,F,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t417 : ShortTree := (PR 4 0)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,F,T] t417 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t417
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_289 1 F [F,T] t408 = true := checkShortTree_node_of h409_ok t410_ok t417_ok
private def t418 : ShortTree := (PR 4 0)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T,T] t418 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t418
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_289 1 F [T] t406 = true := checkShortTree_node_of h407_ok t408_ok t418_ok
private def t392 : ShortTree := SN none t393 t406
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_289 1 F [] t392 = true := checkShortTree_node_of rfl t393_ok t406_ok
private theorem st_289_ok : ∃ st mv, certSigmaS1Tbl.get 289 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_289) (mv := MF 1 F (LD d382) t392) rfl (checkSigmaMove_freeze_of rfl d382_ok t392_ok)

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (HS (SW 504 1 0 0 0 [0,1,2]))) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 290 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 291 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 1 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 292 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 1 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 293 sl31 = true := rfl

private def st_294 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,0] [[T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1] [] [T,F,F,T] [T,F,F,T])] 0)
private def t420 : ShortTree := (SN (some (DF 1)) (PR 0 0) (PR 1 0))
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_294 0 F [F] t420 = true := rfl
private def h422 : HereWit := (DF 0)
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_294 0 [T] h422 = true := rfl
private def h424 : HereWit := (DF 0)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_294 0 [F,T] h424 = true := rfl
private def h426 : HereWit := (DF 2)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_294 0 [F,F,T] h426 = true := rfl
private def t427 : ShortTree := PF
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_294 0 F [F,F,F,T] t427 = true := rfl
private def h429 : HereWit := (DF 1)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_294 0 [T,F,F,T] h429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_294 0 F [F,T,F,F,T] t430 = true := rfl
private def t431 : ShortTree := (SN (some (DF 0)) (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_294 0 F [T,T,F,F,T] t431 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_294 0 F [T,F,F,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_294 0 F [F,F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t432 : ShortTree := (PR 0 0)
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_294 0 F [T,F,T] t432 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t432
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_294 0 F [F,T] t423 = true := checkShortTree_node_of h424_ok t425_ok t432_ok
private def t433 : ShortTree := (PR 0 0)
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_294 0 F [T,T] t433 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t433
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_294 0 F [T] t421 = true := checkShortTree_node_of h422_ok t423_ok t433_ok
private def t419 : ShortTree := SN none t420 t421
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_294 0 F [] t419 = true := checkShortTree_node_of rfl t420_ok t421_ok
private theorem st_294_ok : ∃ st mv, certSigmaS1Tbl.get 294 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_294) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t419) rfl (checkSigmaMove_freeze_of rfl rfl t419_ok)

private def sl32 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 295 sl32 = true := rfl

private def st_296 : SState := (SS [(SF [0] [] [F,T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F] [F,T,F])] 1)
private def lst_296 : SState := ⟨st_296.frags, setBit4 st_296.lmask 1⟩
private def d434_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl lst_296 A0 0 F 2 d434_tl = true := rfl
private def d435_tl : List DesubTree := [(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS1Tbl lst_296 (A0.setP 0 1) 1 T 4 d435_tl = true := rfl
private def d436 : DesubTree := (BP 1 [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4)])
private theorem d436_ok : checkDesubTree certSigmaS1Tbl lst_296 ((A0.setP 0 1).setS 1 3) d436 = true := rfl
private def d435_l3 : List DesubTree := d436 :: d435_tl
private theorem d435_l3_ok : checkDesubChildren certSigmaS1Tbl lst_296 (A0.setP 0 1) 1 T 3 d435_l3 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d437 : DesubTree := (DG 2 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl lst_296 ((A0.setP 0 1).setS 1 2) d437 = true := rfl
private def d435_l2 : List DesubTree := d437 :: d435_l3
private theorem d435_l2_ok : checkDesubChildren certSigmaS1Tbl lst_296 (A0.setP 0 1) 1 T 2 d435_l2 = true := checkDesubChildren_cons_of d437_ok d435_l3_ok
private def d438 : DesubTree := (DG 2 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl lst_296 ((A0.setP 0 1).setS 1 1) d438 = true := rfl
private def d435_l1 : List DesubTree := d438 :: d435_l2
private theorem d435_l1_ok : checkDesubChildren certSigmaS1Tbl lst_296 (A0.setP 0 1) 1 T 1 d435_l1 = true := checkDesubChildren_cons_of d438_ok d435_l2_ok
private def d439 : DesubTree := (DG 2 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl lst_296 ((A0.setP 0 1).setS 1 0) d439 = true := rfl
private def d435_l0 : List DesubTree := d439 :: d435_l1
private theorem d435_l0_ok : checkDesubChildren certSigmaS1Tbl lst_296 (A0.setP 0 1) 1 T 0 d435_l0 = true := checkDesubChildren_cons_of d439_ok d435_l1_ok
private def d435 : DesubTree := BS 1 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS1Tbl lst_296 (A0.setP 0 1) d435 = true := checkDesubTree_branchS_of rfl d435_l0_ok
private def d434_l1 : List DesubTree := d435 :: d434_tl
private theorem d434_l1_ok : checkDesubChildren certSigmaS1Tbl lst_296 A0 0 F 1 d434_l1 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d440 : DesubTree := (DR 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl lst_296 (A0.setP 0 0) d440 = true := rfl
private def d434_l0 : List DesubTree := d440 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS1Tbl lst_296 A0 0 F 0 d434_l0 = true := checkDesubChildren_cons_of d440_ok d434_l1_ok
private def d434 : DesubTree := BP 0 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS1Tbl lst_296 A0 d434 = true := checkDesubTree_branchP_of rfl d434_l0_ok
private def h443 : HereWit := (DF 4)
private theorem h443_ok : checkHereWit certSigmaS1Tbl st_296 1 [F] h443 = true := rfl
private def t444 : ShortTree := (PR 4 0)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_296 1 F [F,F] t444 = true := rfl
private def h446 : HereWit := (DF 4)
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_296 1 [T,F] h446 = true := rfl
private def t447 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (HS (SW 297 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_296 1 F [F,T,F] t447 = true := rfl
private def h449 : HereWit := (HS (SW 298 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h449_ok : checkHereWit certSigmaS1Tbl st_296 1 [T,T,F] h449 = true := rfl
private def h451 : HereWit := (HS (SW 299 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h451_ok : checkHereWit certSigmaS1Tbl st_296 1 [F,T,T,F] h451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 300 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_296 1 F [F,F,T,T,F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_296 1 F [T,F,T,T,F] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_296 1 F [F,T,T,F] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_296 1 F [T,T,T,F] t454 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t454
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_296 1 F [T,T,F] t448 = true := checkShortTree_node_of h449_ok t450_ok t454_ok
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_296 1 F [T,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_296 1 F [F] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t455 : ShortTree := (PR 4 0)
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_296 1 F [T] t455 = true := rfl
private def t441 : ShortTree := SN none t442 t455
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_296 1 F [] t441 = true := checkShortTree_node_of rfl t442_ok t455_ok
private theorem st_296_ok : ∃ st mv, certSigmaS1Tbl.get 296 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_296) (mv := MF 1 F (LD d434) t441) rfl (checkSigmaMove_freeze_of rfl d434_ok t441_ok)

private def sl33 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 0 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 297 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 0 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 298 sl34 = true := rfl

private def st_299 : SState := (SS [(SF [0] [] [F,T,F] [F,T,F]),(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,F]] [] []),(SF [0,0] [[F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [1] [] [F,T,T,F] [F,T,T,F])] 0)
private def h458 : HereWit := (DF 0)
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_299 0 [F] h458 = true := rfl
private def t459 : ShortTree := (PL 0 0)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_299 0 T [F,F] t459 = true := rfl
private def h461 : HereWit := (DF 0)
private theorem h461_ok : checkHereWit certSigmaS1Tbl st_299 0 [F,T] h461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_299 0 T [F,T,F] t462 = true := rfl
private def t463 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_299 0 T [F,T,T] t463 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_299 0 T [F,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_299 0 T [F] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t464 : ShortTree := (PL 1 0)
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_299 0 T [T] t464 = true := rfl
private def t456 : ShortTree := SN none t457 t464
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_299 0 T [] t456 = true := checkShortTree_node_of rfl t457_ok t464_ok
private theorem st_299_ok : ∃ st mv, certSigmaS1Tbl.get 299 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_299) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def sl35 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 300 sl35 = true := rfl

private def st_301 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F] [F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F] [F,T,F,F])] 1)
private def h467 : HereWit := (DF 4)
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_301 1 [F] h467 = true := rfl
private def t468 : ShortTree := (PR 4 0)
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_301 1 F [F,F] t468 = true := rfl
private def h470 : HereWit := (DF 4)
private theorem h470_ok : checkHereWit certSigmaS1Tbl st_301 1 [T,F] h470 = true := rfl
private def t471 : ShortTree := (PR 4 0)
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_301 1 F [F,T,F] t471 = true := rfl
private def h473 : HereWit := (HS (SW 302 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h473_ok : checkHereWit certSigmaS1Tbl st_301 1 [T,T,F] h473 = true := rfl
private def t474 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 303 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_301 1 F [F,T,T,F] t474 = true := rfl
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_301 1 F [T,T,T,F] t475 = true := rfl
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_301 1 F [T,T,F] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_301 1 F [T,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_301 1 F [F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t476 : ShortTree := (PR 4 0)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_301 1 F [T] t476 = true := rfl
private def t465 : ShortTree := SN none t466 t476
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_301 1 F [] t465 = true := checkShortTree_node_of rfl t466_ok t476_ok
private theorem st_301_ok : ∃ st mv, certSigmaS1Tbl.get 301 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_301) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t465) rfl (checkSigmaMove_freeze_of rfl rfl t465_ok)

private def sl36 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 302 sl36 = true := rfl

private def st_304 : SState := (SS [(SF [0] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T] [F,T,F,F,T])] 1)
private def h479 : HereWit := (DF 4)
private theorem h479_ok : checkHereWit certSigmaS1Tbl st_304 1 [F] h479 = true := rfl
private def t480 : ShortTree := (PR 4 0)
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_304 1 F [F,F] t480 = true := rfl
private def h482 : HereWit := (HS (SW 305 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_304 1 [T,F] h482 = true := rfl
private def t483 : ShortTree := (PR 4 0)
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_304 1 F [F,T,F] t483 = true := rfl
private def h485 : HereWit := (DF 4)
private theorem h485_ok : checkHereWit certSigmaS1Tbl st_304 1 [T,T,F] h485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 306 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_304 1 F [F,T,T,F] t486 = true := rfl
private def t487 : ShortTree := PF
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_304 1 F [T,T,T,F] t487 = true := rfl
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_304 1 F [T,T,F] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t481 : ShortTree := SN (some h482) t483 t484
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_304 1 F [T,F] t481 = true := checkShortTree_node_of h482_ok t483_ok t484_ok
private def t478 : ShortTree := SN (some h479) t480 t481
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_304 1 F [F] t478 = true := checkShortTree_node_of h479_ok t480_ok t481_ok
private def t488 : ShortTree := (PR 4 0)
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_304 1 F [T] t488 = true := rfl
private def t477 : ShortTree := SN none t478 t488
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_304 1 F [] t477 = true := checkShortTree_node_of rfl t478_ok t488_ok
private theorem st_304_ok : ∃ st mv, certSigmaS1Tbl.get 304 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_304) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 305 sl37 = true := rfl

private def st_307 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T,F])] 1)
private def h491 : HereWit := (DF 4)
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_307 1 [F] h491 = true := rfl
private def t492 : ShortTree := (PR 4 0)
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_307 1 F [F,F] t492 = true := rfl
private def h494 : HereWit := (DF 4)
private theorem h494_ok : checkHereWit certSigmaS1Tbl st_307 1 [T,F] h494 = true := rfl
private def t495 : ShortTree := (PR 4 0)
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_307 1 F [F,T,F] t495 = true := rfl
private def t496 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_307 1 F [T,T,F] t496 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_307 1 F [T,F] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_307 1 F [F] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t497 : ShortTree := (PR 4 0)
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_307 1 F [T] t497 = true := rfl
private def t489 : ShortTree := SN none t490 t497
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_307 1 F [] t489 = true := checkShortTree_node_of rfl t490_ok t497_ok
private theorem st_307_ok : ∃ st mv, certSigmaS1Tbl.get 307 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_307) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def st_308 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T])] 1)
private def h500 : HereWit := (DF 4)
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_308 1 [F] h500 = true := rfl
private def t501 : ShortTree := (PR 4 0)
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_308 1 F [F,F] t501 = true := rfl
private def h503 : HereWit := (DF 4)
private theorem h503_ok : checkHereWit certSigmaS1Tbl st_308 1 [T,F] h503 = true := rfl
private def t504 : ShortTree := (PR 4 0)
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_308 1 F [F,T,F] t504 = true := rfl
private def h506 : HereWit := (DF 4)
private theorem h506_ok : checkHereWit certSigmaS1Tbl st_308 1 [T,T,F] h506 = true := rfl
private def t507 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 309 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF))) (PR 4 0))
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_308 1 F [F,T,T,F] t507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_308 1 F [T,T,T,F] t508 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_308 1 F [T,T,F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_308 1 F [T,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def t499 : ShortTree := SN (some h500) t501 t502
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_308 1 F [F] t499 = true := checkShortTree_node_of h500_ok t501_ok t502_ok
private def t509 : ShortTree := (PR 4 0)
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_308 1 F [T] t509 = true := rfl
private def t498 : ShortTree := SN none t499 t509
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_308 1 F [] t498 = true := checkShortTree_node_of rfl t499_ok t509_ok
private theorem st_308_ok : ∃ st mv, certSigmaS1Tbl.get 308 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_308) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def sl38 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 309 sl38 = true := rfl

private def st_310 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T])] 1)
private def h512 : HereWit := (DF 4)
private theorem h512_ok : checkHereWit certSigmaS1Tbl st_310 1 [F] h512 = true := rfl
private def t513 : ShortTree := (PR 4 0)
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_310 1 F [F,F] t513 = true := rfl
private def h515 : HereWit := (DF 4)
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_310 1 [T,F] h515 = true := rfl
private def t516 : ShortTree := (PR 4 0)
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_310 1 F [F,T,F] t516 = true := rfl
private def h518 : HereWit := (DF 4)
private theorem h518_ok : checkHereWit certSigmaS1Tbl st_310 1 [T,T,F] h518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 263 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_310 1 F [F,T,T,F] t519 = true := rfl
private def t520 : ShortTree := PF
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_310 1 F [T,T,T,F] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_310 1 F [T,T,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_310 1 F [T,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t511 : ShortTree := SN (some h512) t513 t514
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_310 1 F [F] t511 = true := checkShortTree_node_of h512_ok t513_ok t514_ok
private def t521 : ShortTree := (PR 4 0)
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_310 1 F [T] t521 = true := rfl
private def t510 : ShortTree := SN none t511 t521
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_310 1 F [] t510 = true := checkShortTree_node_of rfl t511_ok t521_ok
private theorem st_310_ok : ∃ st mv, certSigmaS1Tbl.get 310 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_310) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t510) rfl (checkSigmaMove_freeze_of rfl rfl t510_ok)

private def st_311 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F])] 1)
private def h524 : HereWit := (DF 4)
private theorem h524_ok : checkHereWit certSigmaS1Tbl st_311 1 [F] h524 = true := rfl
private def t525 : ShortTree := (PR 4 0)
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_311 1 F [F,F] t525 = true := rfl
private def h527 : HereWit := (DF 4)
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_311 1 [T,F] h527 = true := rfl
private def t528 : ShortTree := (PR 4 0)
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_311 1 F [F,T,F] t528 = true := rfl
private def h530 : HereWit := (DF 4)
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_311 1 [T,T,F] h530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 312 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_311 1 F [F,T,T,F] t531 = true := rfl
private def t532 : ShortTree := PF
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_311 1 F [T,T,T,F] t532 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_311 1 F [T,T,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_311 1 F [T,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t523 : ShortTree := SN (some h524) t525 t526
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_311 1 F [F] t523 = true := checkShortTree_node_of h524_ok t525_ok t526_ok
private def t533 : ShortTree := (PR 4 0)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_311 1 F [T] t533 = true := rfl
private def t522 : ShortTree := SN none t523 t533
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_311 1 F [] t522 = true := checkShortTree_node_of rfl t523_ok t533_ok
private theorem st_311_ok : ∃ st mv, certSigmaS1Tbl.get 311 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_311) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def sl39 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 312 sl39 = true := rfl

private def st_313 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F])] 1)
private def h536 : HereWit := (DF 4)
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_313 1 [F] h536 = true := rfl
private def t537 : ShortTree := (PR 4 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_313 1 F [F,F] t537 = true := rfl
private def h539 : HereWit := (DF 4)
private theorem h539_ok : checkHereWit certSigmaS1Tbl st_313 1 [T,F] h539 = true := rfl
private def t540 : ShortTree := (PR 4 0)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_313 1 F [F,T,F] t540 = true := rfl
private def h542 : HereWit := (DF 4)
private theorem h542_ok : checkHereWit certSigmaS1Tbl st_313 1 [T,T,F] h542 = true := rfl
private def t543 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 314 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_313 1 F [F,T,T,F] t543 = true := rfl
private def t544 : ShortTree := PF
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_313 1 F [T,T,T,F] t544 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_313 1 F [T,T,F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_313 1 F [T,F] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_313 1 F [F] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t545 : ShortTree := (PR 4 0)
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_313 1 F [T] t545 = true := rfl
private def t534 : ShortTree := SN none t535 t545
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_313 1 F [] t534 = true := checkShortTree_node_of rfl t535_ok t545_ok
private theorem st_313_ok : ∃ st mv, certSigmaS1Tbl.get 313 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_313) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t534) rfl (checkSigmaMove_freeze_of rfl rfl t534_ok)

private def sl40 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 314 sl40 = true := rfl

private def st_315 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T])] 1)
private def h548 : HereWit := (DF 4)
private theorem h548_ok : checkHereWit certSigmaS1Tbl st_315 1 [F] h548 = true := rfl
private def t549 : ShortTree := (PR 4 0)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_315 1 F [F,F] t549 = true := rfl
private def h551 : HereWit := (DF 4)
private theorem h551_ok : checkHereWit certSigmaS1Tbl st_315 1 [T,F] h551 = true := rfl
private def t552 : ShortTree := (PR 4 0)
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_315 1 F [F,T,F] t552 = true := rfl
private def h554 : HereWit := (DF 4)
private theorem h554_ok : checkHereWit certSigmaS1Tbl st_315 1 [T,T,F] h554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (HS (SW 316 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_315 1 F [F,T,T,F] t555 = true := rfl
private def t556 : ShortTree := PF
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_315 1 F [T,T,T,F] t556 = true := rfl
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_315 1 F [T,T,F] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t550 : ShortTree := SN (some h551) t552 t553
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_315 1 F [T,F] t550 = true := checkShortTree_node_of h551_ok t552_ok t553_ok
private def t547 : ShortTree := SN (some h548) t549 t550
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_315 1 F [F] t547 = true := checkShortTree_node_of h548_ok t549_ok t550_ok
private def t557 : ShortTree := (PR 4 0)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_315 1 F [T] t557 = true := rfl
private def t546 : ShortTree := SN none t547 t557
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_315 1 F [] t546 = true := checkShortTree_node_of rfl t547_ok t557_ok
private theorem st_315_ok : ∃ st mv, certSigmaS1Tbl.get 315 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_315) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t546) rfl (checkSigmaMove_freeze_of rfl rfl t546_ok)

private def sl41 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS1Tbl 316 sl41 = true := rfl

private def st_317 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F])] 1)
private def t558 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HS (SW 318 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_317 1 T [] t558 = true := rfl
private theorem st_317_ok : ∃ st mv, certSigmaS1Tbl.get 317 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_317) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def sl42 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS1Tbl 318 sl42 = true := rfl

private def st_319 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t559 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_319 1 T [] t559 = true := rfl
private theorem st_319_ok : ∃ st mv, certSigmaS1Tbl.get 319 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_319) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t559) rfl (checkSigmaMove_freeze_of rfl rfl t559_ok)

private def st_320 : SState := (SS [(SF [0] [] [F,T,F,F,T,T] [F,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T] [F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T] [F,T,F,F,T,T])] 1)
private def t560 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_320 1 T [] t560 = true := rfl
private theorem st_320_ok : ∃ st mv, certSigmaS1Tbl.get 320 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_320) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t560) rfl (checkSigmaMove_freeze_of rfl rfl t560_ok)

private def sl43 : List SigmaMove := [
  (MF 1 T (LS (SW 511 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS1Tbl 321 sl43 = true := rfl

private def st_322 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 1)
private def t561 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_322 1 T [] t561 = true := rfl
private theorem st_322_ok : ∃ st mv, certSigmaS1Tbl.get 322 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_322) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t561) rfl (checkSigmaMove_freeze_of rfl rfl t561_ok)

private def st_323 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T])] 1)
private def t562 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_323 1 T [] t562 = true := rfl
private theorem st_323_ok : ∃ st mv, certSigmaS1Tbl.get 323 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_323) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t562) rfl (checkSigmaMove_freeze_of rfl rfl t562_ok)

private def st_324 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F])] 1)
private def t563 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_324 1 T [] t563 = true := rfl
private theorem st_324_ok : ∃ st mv, certSigmaS1Tbl.get 324 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_324) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t563) rfl (checkSigmaMove_freeze_of rfl rfl t563_ok)

private def st_325 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F])] 1)
private def t564 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_325 1 T [] t564 = true := rfl
private theorem st_325_ok : ∃ st mv, certSigmaS1Tbl.get 325 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_325) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t564) rfl (checkSigmaMove_freeze_of rfl rfl t564_ok)

private def st_326 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t565 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0))
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_326 1 T [] t565 = true := rfl
private theorem st_326_ok : ∃ st mv, certSigmaS1Tbl.get 326 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_326) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t565) rfl (checkSigmaMove_freeze_of rfl rfl t565_ok)

private def st_327 : SState := (SS [(SF [0] [] [F,T,F,T] [F,T,F,T]),(SF [0,0] [[F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T] [F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T] [F,T,F,T])] 1)
private def t567 : ShortTree := (PL 4 0)
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_327 1 T [F] t567 = true := rfl
private def h569 : HereWit := (DF 4)
private theorem h569_ok : checkHereWit certSigmaS1Tbl st_327 1 [T] h569 = true := rfl
private def h571 : HereWit := (HS (SW 328 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h571_ok : checkHereWit certSigmaS1Tbl st_327 1 [T,F] h571 = true := rfl
private def h573 : HereWit := (DF 4)
private theorem h573_ok : checkHereWit certSigmaS1Tbl st_327 1 [T,F,F] h573 = true := rfl
private def t574 : ShortTree := PF
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,F,F] t574 = true := rfl
private def h576 : HereWit := (DF 4)
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_327 1 [T,F,F,T] h576 = true := rfl
private def t577 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,F,T,F] t577 = true := rfl
private def t578 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 329 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF)
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,F,T,T] t578 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,F] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t579 : ShortTree := (PL 4 0)
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F,T] t579 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t579
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,F] t570 = true := checkShortTree_node_of h571_ok t572_ok t579_ok
private def t580 : ShortTree := (PL 4 0)
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T,T] t580 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t580
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_327 1 T [T] t568 = true := checkShortTree_node_of h569_ok t570_ok t580_ok
private def t566 : ShortTree := SN none t567 t568
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_327 1 T [] t566 = true := checkShortTree_node_of rfl t567_ok t568_ok
private theorem st_327_ok : ∃ st mv, certSigmaS1Tbl.get 327 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_327) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t566) rfl (checkSigmaMove_freeze_of rfl rfl t566_ok)

private def sl44 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS1Tbl 328 sl44 = true := rfl

private def st_330 : SState := (SS [(SF [0] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T] [F,T,F,T,T])] 1)
private def h583 : HereWit := (HS (SW 192 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_330 1 [F] h583 = true := rfl
private def h585 : HereWit := (DF 4)
private theorem h585_ok : checkHereWit certSigmaS1Tbl st_330 1 [F,F] h585 = true := rfl
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,F,F] t586 = true := rfl
private def h588 : HereWit := (DF 4)
private theorem h588_ok : checkHereWit certSigmaS1Tbl st_330 1 [F,F,T] h588 = true := rfl
private def t589 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,F,T,F] t589 = true := rfl
private def t590 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 275 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,F,T,T] t590 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,F,T] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t584 : ShortTree := SN (some h585) t586 t587
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,F] t584 = true := checkShortTree_node_of h585_ok t586_ok t587_ok
private def t591 : ShortTree := (PL 4 0)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F,T] t591 = true := rfl
private def t582 : ShortTree := SN (some h583) t584 t591
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_330 1 T [F] t582 = true := checkShortTree_node_of h583_ok t584_ok t591_ok
private def t592 : ShortTree := (PL 4 0)
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_330 1 T [T] t592 = true := rfl
private def t581 : ShortTree := SN none t582 t592
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_330 1 T [] t581 = true := checkShortTree_node_of rfl t582_ok t592_ok
private theorem st_330_ok : ∃ st mv, certSigmaS1Tbl.get 330 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_330) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t581) rfl (checkSigmaMove_freeze_of rfl rfl t581_ok)

private def st_331 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F])] 1)
private def h595 : HereWit := (DF 4)
private theorem h595_ok : checkHereWit certSigmaS1Tbl st_331 1 [F] h595 = true := rfl
private def t596 : ShortTree := (PL 4 0)
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_331 1 T [F,F] t596 = true := rfl
private def h598 : HereWit := (DF 4)
private theorem h598_ok : checkHereWit certSigmaS1Tbl st_331 1 [F,T] h598 = true := rfl
private def t599 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_331 1 T [F,T,F] t599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 332 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_331 1 T [F,T,T] t600 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_331 1 T [F,T] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_331 1 T [F] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def t601 : ShortTree := (PL 4 0)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_331 1 T [T] t601 = true := rfl
private def t593 : ShortTree := SN none t594 t601
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_331 1 T [] t593 = true := checkShortTree_node_of rfl t594_ok t601_ok
private theorem st_331_ok : ∃ st mv, certSigmaS1Tbl.get 331 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_331) (mv := MF 1 T (LS (SW 512 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t593) rfl (checkSigmaMove_freeze_of rfl rfl t593_ok)

private def st_332 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 0)
private def h604 : HereWit := (DF 0)
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_332 0 [F] h604 = true := rfl
private def t605 : ShortTree := (PL 0 0)
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_332 0 T [F,F] t605 = true := rfl
private def h607 : HereWit := (DF 0)
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_332 0 [F,T] h607 = true := rfl
private def t608 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_332 0 T [F,T,F] t608 = true := rfl
private def t609 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_332 0 T [F,T,T] t609 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t609
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_332 0 T [F,T] t606 = true := checkShortTree_node_of h607_ok t608_ok t609_ok
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_332 0 T [F] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t610 : ShortTree := (PL 0 0)
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_332 0 T [T] t610 = true := rfl
private def t602 : ShortTree := SN none t603 t610
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_332 0 T [] t602 = true := checkShortTree_node_of rfl t603_ok t610_ok
private theorem st_332_ok : ∃ st mv, certSigmaS1Tbl.get 332 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_332) (mv := MF 0 T (LS (SW 513 0 1 0 0 [0,1,2,3,4,5,6])) t602) rfl (checkSigmaMove_freeze_of rfl rfl t602_ok)

private def st_333 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F])] 1)
private def h613 : HereWit := (DF 4)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_333 1 [F] h613 = true := rfl
private def t614 : ShortTree := (PR 4 0)
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_333 1 F [F,F] t614 = true := rfl
private def h616 : HereWit := (DF 4)
private theorem h616_ok : checkHereWit certSigmaS1Tbl st_333 1 [T,F] h616 = true := rfl
private def t617 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 334 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 335 0 2 0 0 [0,4,1,2,3,6,5])))) PF))) (PR 4 0)) PF))) PF)
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_333 1 F [F,T,F] t617 = true := rfl
private def t618 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 336 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_333 1 F [T,T,F] t618 = true := rfl
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_333 1 F [T,F] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_333 1 F [F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t619 : ShortTree := (PR 4 0)
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_333 1 F [T] t619 = true := rfl
private def t611 : ShortTree := SN none t612 t619
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_333 1 F [] t611 = true := checkShortTree_node_of rfl t612_ok t619_ok
private theorem st_333_ok : ∃ st mv, certSigmaS1Tbl.get 333 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_333) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t611) rfl (checkSigmaMove_freeze_of rfl rfl t611_ok)

private def sl45 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS1Tbl 334 sl45 = true := rfl

private def sl46 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS1Tbl 336 sl46 = true := rfl

private def st_337 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T])] 1)
private def h622 : HereWit := (DF 4)
private theorem h622_ok : checkHereWit certSigmaS1Tbl st_337 1 [F] h622 = true := rfl
private def t623 : ShortTree := (PR 4 0)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_337 1 F [F,F] t623 = true := rfl
private def h625 : HereWit := (DF 4)
private theorem h625_ok : checkHereWit certSigmaS1Tbl st_337 1 [T,F] h625 = true := rfl
private def t626 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 338 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) (SN (some (DF 4)) (SN (some (HS (SW 339 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_337 1 F [F,T,F] t626 = true := rfl
private def t627 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 340 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_337 1 F [T,T,F] t627 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_337 1 F [T,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t621 : ShortTree := SN (some h622) t623 t624
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_337 1 F [F] t621 = true := checkShortTree_node_of h622_ok t623_ok t624_ok
private def t628 : ShortTree := (PR 4 0)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_337 1 F [T] t628 = true := rfl
private def t620 : ShortTree := SN none t621 t628
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_337 1 F [] t620 = true := checkShortTree_node_of rfl t621_ok t628_ok
private theorem st_337_ok : ∃ st mv, certSigmaS1Tbl.get 337 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_337) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t620) rfl (checkSigmaMove_freeze_of rfl rfl t620_ok)

private def sl47 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS1Tbl 338 sl47 = true := rfl

private def st_341 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F])] 1)
private def t629 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 342 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_341 1 T [] t629 = true := rfl
private theorem st_341_ok : ∃ st mv, certSigmaS1Tbl.get 341 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_341) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t629) rfl (checkSigmaMove_freeze_of rfl rfl t629_ok)

private def sl48 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS1Tbl 342 sl48 = true := rfl

private def st_343 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T])] 1)
private def t630 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 344 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_343 1 T [] t630 = true := rfl
private theorem st_343_ok : ∃ st mv, certSigmaS1Tbl.get 343 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_343) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def sl49 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS1Tbl 344 sl49 = true := rfl

private def st_345 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T])] 1)
private def t631 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 276 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_345 1 T [] t631 = true := rfl
private theorem st_345_ok : ∃ st mv, certSigmaS1Tbl.get 345 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_345) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t631) rfl (checkSigmaMove_freeze_of rfl rfl t631_ok)

private def st_346 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t633 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 347 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)))
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_346 1 T [F] t633 = true := rfl
private def t634 : ShortTree := (PL 4 0)
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_346 1 T [T] t634 = true := rfl
private def t632 : ShortTree := SN none t633 t634
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_346 1 T [] t632 = true := checkShortTree_node_of rfl t633_ok t634_ok
private theorem st_346_ok : ∃ st mv, certSigmaS1Tbl.get 346 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_346) (mv := MF 1 T (LS (SW 514 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t632) rfl (checkSigmaMove_freeze_of rfl rfl t632_ok)

private def sl50 : List SigmaMove := [
  (MF 0 T (LS (SW 515 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl50_ok : checkSigmaMoveSlice certSigmaS1Tbl 347 sl50 = true := rfl

private def st_348 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T])] 1)
private def h637 : HereWit := (DF 4)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_348 1 [F] h637 = true := rfl
private def h639 : HereWit := (DF 4)
private theorem h639_ok : checkHereWit certSigmaS1Tbl st_348 1 [F,F] h639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,F] t640 = true := rfl
private def h642 : HereWit := (DF 4)
private theorem h642_ok : checkHereWit certSigmaS1Tbl st_348 1 [F,F,T] h642 = true := rfl
private def h644 : HereWit := (HS (SW 212 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h644_ok : checkHereWit certSigmaS1Tbl st_348 1 [F,F,T,F] h644 = true := rfl
private def t645 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 226 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,T,F,F] t645 = true := rfl
private def t646 : ShortTree := (PL 4 0)
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,T,F,T] t646 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t646
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,T,F] t643 = true := checkShortTree_node_of h644_ok t645_ok t646_ok
private def t647 : ShortTree := (PL 4 0)
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,T,T] t647 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t647
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t647_ok
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t648 : ShortTree := (PL 4 0)
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F,T] t648 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t648
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_348 1 T [F] t636 = true := checkShortTree_node_of h637_ok t638_ok t648_ok
private def t649 : ShortTree := (PL 4 0)
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_348 1 T [T] t649 = true := rfl
private def t635 : ShortTree := SN none t636 t649
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_348 1 T [] t635 = true := checkShortTree_node_of rfl t636_ok t649_ok
private theorem st_348_ok : ∃ st mv, certSigmaS1Tbl.get 348 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_348) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t635) rfl (checkSigmaMove_freeze_of rfl rfl t635_ok)

private def st_349 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F])] 1)
private def h652 : HereWit := (DF 4)
private theorem h652_ok : checkHereWit certSigmaS1Tbl st_349 1 [F] h652 = true := rfl
private def t653 : ShortTree := (PL 4 0)
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,F] t653 = true := rfl
private def h655 : HereWit := (DF 4)
private theorem h655_ok : checkHereWit certSigmaS1Tbl st_349 1 [F,T] h655 = true := rfl
private def h657 : HereWit := (HS (SW 300 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h657_ok : checkHereWit certSigmaS1Tbl st_349 1 [F,T,F] h657 = true := rfl
private def h659 : HereWit := (DF 4)
private theorem h659_ok : checkHereWit certSigmaS1Tbl st_349 1 [F,T,F,F] h659 = true := rfl
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,F,F] t660 = true := rfl
private def h662 : HereWit := (DF 4)
private theorem h662_ok : checkHereWit certSigmaS1Tbl st_349 1 [F,T,F,F,T] h662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 312 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)))
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,F,T,F] t663 = true := rfl
private def t664 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,F,T,T] t664 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t664
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,F,T] t661 = true := checkShortTree_node_of h662_ok t663_ok t664_ok
private def t658 : ShortTree := SN (some h659) t660 t661
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,F] t658 = true := checkShortTree_node_of h659_ok t660_ok t661_ok
private def t665 : ShortTree := (PL 4 0)
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F,T] t665 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t665
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,F] t656 = true := checkShortTree_node_of h657_ok t658_ok t665_ok
private def t666 : ShortTree := (PL 4 0)
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T,T] t666 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t666
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F,T] t654 = true := checkShortTree_node_of h655_ok t656_ok t666_ok
private def t651 : ShortTree := SN (some h652) t653 t654
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_349 1 T [F] t651 = true := checkShortTree_node_of h652_ok t653_ok t654_ok
private def t667 : ShortTree := (PL 4 0)
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_349 1 T [T] t667 = true := rfl
private def t650 : ShortTree := SN none t651 t667
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_349 1 T [] t650 = true := checkShortTree_node_of rfl t651_ok t667_ok
private theorem st_349_ok : ∃ st mv, certSigmaS1Tbl.get 349 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_349) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t650) rfl (checkSigmaMove_freeze_of rfl rfl t650_ok)

private def st_350 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 1)
private def t669 : ShortTree := (PL 4 0)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_350 1 T [F] t669 = true := rfl
private def h671 : HereWit := (DF 4)
private theorem h671_ok : checkHereWit certSigmaS1Tbl st_350 1 [T] h671 = true := rfl
private def h673 : HereWit := (HS (SW 351 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h673_ok : checkHereWit certSigmaS1Tbl st_350 1 [T,F] h673 = true := rfl
private def h675 : HereWit := (DF 4)
private theorem h675_ok : checkHereWit certSigmaS1Tbl st_350 1 [T,F,F] h675 = true := rfl
private def t676 : ShortTree := PF
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,F,F] t676 = true := rfl
private def h678 : HereWit := (DF 4)
private theorem h678_ok : checkHereWit certSigmaS1Tbl st_350 1 [T,F,F,T] h678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 352 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,F,T,F] t679 = true := rfl
private def t680 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,F,T,T] t680 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,F,T] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t674 : ShortTree := SN (some h675) t676 t677
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,F] t674 = true := checkShortTree_node_of h675_ok t676_ok t677_ok
private def t681 : ShortTree := (PL 4 0)
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F,T] t681 = true := rfl
private def t672 : ShortTree := SN (some h673) t674 t681
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,F] t672 = true := checkShortTree_node_of h673_ok t674_ok t681_ok
private def t682 : ShortTree := (PL 4 0)
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T,T] t682 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t682
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_350 1 T [T] t670 = true := checkShortTree_node_of h671_ok t672_ok t682_ok
private def t668 : ShortTree := SN none t669 t670
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_350 1 T [] t668 = true := checkShortTree_node_of rfl t669_ok t670_ok
private theorem st_350_ok : ∃ st mv, certSigmaS1Tbl.get 350 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_350) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t668) rfl (checkSigmaMove_freeze_of rfl rfl t668_ok)

private def sl51 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl51_ok : checkSigmaMoveSlice certSigmaS1Tbl 351 sl51 = true := rfl

private def st_353 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h685 : HereWit := (HS (SW 190 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h685_ok : checkHereWit certSigmaS1Tbl st_353 1 [F] h685 = true := rfl
private def t686 : ShortTree := (PR 4 0)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_353 1 F [F,F] t686 = true := rfl
private def h688 : HereWit := (DF 4)
private theorem h688_ok : checkHereWit certSigmaS1Tbl st_353 1 [T,F] h688 = true := rfl
private def t689 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_353 1 F [F,T,F] t689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 243 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_353 1 F [T,T,F] t690 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t690
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_353 1 F [T,F] t687 = true := checkShortTree_node_of h688_ok t689_ok t690_ok
private def t684 : ShortTree := SN (some h685) t686 t687
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_353 1 F [F] t684 = true := checkShortTree_node_of h685_ok t686_ok t687_ok
private def t691 : ShortTree := (PR 4 0)
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_353 1 F [T] t691 = true := rfl
private def t683 : ShortTree := SN none t684 t691
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_353 1 F [] t683 = true := checkShortTree_node_of rfl t684_ok t691_ok
private theorem st_353_ok : ∃ st mv, certSigmaS1Tbl.get 353 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_353) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t683) rfl (checkSigmaMove_freeze_of rfl rfl t683_ok)

private def st_354 : SState := (SS [(SF [0] [] [F,T,T] [F,T,T]),(SF [0,0] [[F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T] [F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T] [F,T,T])] 1)
private def h694 : HereWit := (HS (SW 191 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_354 1 [F] h694 = true := rfl
private def h696 : HereWit := (DF 4)
private theorem h696_ok : checkHereWit certSigmaS1Tbl st_354 1 [F,F] h696 = true := rfl
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,F] t697 = true := rfl
private def h699 : HereWit := (HS (SW 205 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_354 1 [F,F,T] h699 = true := rfl
private def h701 : HereWit := (HS (SW 211 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_354 1 [F,F,T,F] h701 = true := rfl
private def t702 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,T,F,F] t702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,T,F,T] t703 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,T,F] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t704 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (HS (SW 281 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)) PF) PF)
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,T,T] t704 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t704
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t704_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t705 : ShortTree := (PL 4 0)
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F,T] t705 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t705
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_354 1 T [F] t693 = true := checkShortTree_node_of h694_ok t695_ok t705_ok
private def t706 : ShortTree := (PL 4 0)
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_354 1 T [T] t706 = true := rfl
private def t692 : ShortTree := SN none t693 t706
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_354 1 T [] t692 = true := checkShortTree_node_of rfl t693_ok t706_ok
private theorem st_354_ok : ∃ st mv, certSigmaS1Tbl.get 354 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_354) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t692) rfl (checkSigmaMove_freeze_of rfl rfl t692_ok)

private def st_355 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F] [F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F] [F,T,T,F])] 1)
private def lst_355 : SState := ⟨st_355.frags, setBit4 st_355.lmask 1⟩
private def d707_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS1Tbl lst_355 A0 0 F 2 d707_tl = true := rfl
private def d708_tl : List DesubTree := [(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d708_tl_ok : checkDesubChildren certSigmaS1Tbl lst_355 (A0.setP 0 1) 1 T 4 d708_tl = true := rfl
private def d709 : DesubTree := (BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d709_ok : checkDesubTree certSigmaS1Tbl lst_355 ((A0.setP 0 1).setS 1 3) d709 = true := rfl
private def d708_l3 : List DesubTree := d709 :: d708_tl
private theorem d708_l3_ok : checkDesubChildren certSigmaS1Tbl lst_355 (A0.setP 0 1) 1 T 3 d708_l3 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d710 : DesubTree := (DG 2 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl lst_355 ((A0.setP 0 1).setS 1 2) d710 = true := rfl
private def d708_l2 : List DesubTree := d710 :: d708_l3
private theorem d708_l2_ok : checkDesubChildren certSigmaS1Tbl lst_355 (A0.setP 0 1) 1 T 2 d708_l2 = true := checkDesubChildren_cons_of d710_ok d708_l3_ok
private def d711 : DesubTree := (DG 2 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl lst_355 ((A0.setP 0 1).setS 1 1) d711 = true := rfl
private def d708_l1 : List DesubTree := d711 :: d708_l2
private theorem d708_l1_ok : checkDesubChildren certSigmaS1Tbl lst_355 (A0.setP 0 1) 1 T 1 d708_l1 = true := checkDesubChildren_cons_of d711_ok d708_l2_ok
private def d712 : DesubTree := (DG 2 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl lst_355 ((A0.setP 0 1).setS 1 0) d712 = true := rfl
private def d708_l0 : List DesubTree := d712 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS1Tbl lst_355 (A0.setP 0 1) 1 T 0 d708_l0 = true := checkDesubChildren_cons_of d712_ok d708_l1_ok
private def d708 : DesubTree := BS 1 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS1Tbl lst_355 (A0.setP 0 1) d708 = true := checkDesubTree_branchS_of rfl d708_l0_ok
private def d707_l1 : List DesubTree := d708 :: d707_tl
private theorem d707_l1_ok : checkDesubChildren certSigmaS1Tbl lst_355 A0 0 F 1 d707_l1 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d713 : DesubTree := (DR 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl lst_355 (A0.setP 0 0) d713 = true := rfl
private def d707_l0 : List DesubTree := d713 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS1Tbl lst_355 A0 0 F 0 d707_l0 = true := checkDesubChildren_cons_of d713_ok d707_l1_ok
private def d707 : DesubTree := BP 0 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS1Tbl lst_355 A0 d707 = true := checkDesubTree_branchP_of rfl d707_l0_ok
private def h716 : HereWit := (DF 4)
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_355 1 [F] h716 = true := rfl
private def t717 : ShortTree := (PL 4 0)
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,F] t717 = true := rfl
private def h719 : HereWit := (HS (SW 293 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h719_ok : checkHereWit certSigmaS1Tbl st_355 1 [F,T] h719 = true := rfl
private def h721 : HereWit := (HS (SW 299 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h721_ok : checkHereWit certSigmaS1Tbl st_355 1 [F,T,F] h721 = true := rfl
private def h723 : HereWit := (DF 4)
private theorem h723_ok : checkHereWit certSigmaS1Tbl st_355 1 [F,T,F,F] h723 = true := rfl
private def t724 : ShortTree := PF
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,F,F,F] t724 = true := rfl
private def t725 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,F,F,T] t725 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,F,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t726 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF))
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,F,T] t726 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t726
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,F] t720 = true := checkShortTree_node_of h721_ok t722_ok t726_ok
private def t727 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (HS (SW 356 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T,T] t727 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t727
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t727_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_355 1 T [F] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t728 : ShortTree := (PL 4 0)
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_355 1 T [T] t728 = true := rfl
private def t714 : ShortTree := SN none t715 t728
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_355 1 T [] t714 = true := checkShortTree_node_of rfl t715_ok t728_ok
private theorem st_355_ok : ∃ st mv, certSigmaS1Tbl.get 355 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_355) (mv := MF 1 T (LD d707) t714) rfl (checkSigmaMove_freeze_of rfl d707_ok t714_ok)

private def sl52 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl52_ok : checkSigmaMoveSlice certSigmaS1Tbl 356 sl52 = true := rfl

private def st_357 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F,F])] 1)
private def t730 : ShortTree := (PL 4 0)
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_357 1 T [F] t730 = true := rfl
private def h732 : HereWit := (HS (SW 358 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h732_ok : checkHereWit certSigmaS1Tbl st_357 1 [T] h732 = true := rfl
private def h734 : HereWit := (HS (SW 359 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h734_ok : checkHereWit certSigmaS1Tbl st_357 1 [T,F] h734 = true := rfl
private def h736 : HereWit := (DF 4)
private theorem h736_ok : checkHereWit certSigmaS1Tbl st_357 1 [T,F,F] h736 = true := rfl
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,F,F] t737 = true := rfl
private def h739 : HereWit := (DF 6)
private theorem h739_ok : checkHereWit certSigmaS1Tbl st_357 1 [T,F,F,T] h739 = true := rfl
private def t740 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 360 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,F,T,F] t740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,F,T,T] t741 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,F,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,F] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t742 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 6)) PF)) PF) PF))) PF) PF))
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F,T] t742 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t742
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,F] t733 = true := checkShortTree_node_of h734_ok t735_ok t742_ok
private def t743 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (HS (SW 361 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T,T] t743 = true := rfl
private def t731 : ShortTree := SN (some h732) t733 t743
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_357 1 T [T] t731 = true := checkShortTree_node_of h732_ok t733_ok t743_ok
private def t729 : ShortTree := SN none t730 t731
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_357 1 T [] t729 = true := checkShortTree_node_of rfl t730_ok t731_ok
private theorem st_357_ok : ∃ st mv, certSigmaS1Tbl.get 357 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_357) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t729) rfl (checkSigmaMove_freeze_of rfl rfl t729_ok)

private def st_358 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0] [] [T] [T]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1] [] [T] [T])] 0)
private def t745 : ShortTree := (PL 0 0)
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_358 0 T [F] t745 = true := rfl
private def h747 : HereWit := (DF 1)
private theorem h747_ok : checkHereWit certSigmaS1Tbl st_358 0 [T] h747 = true := rfl
private def h749 : HereWit := (DF 1)
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_358 0 [T,F] h749 = true := rfl
private def h751 : HereWit := (DF 0)
private theorem h751_ok : checkHereWit certSigmaS1Tbl st_358 0 [T,F,F] h751 = true := rfl
private def t752 : ShortTree := PF
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,F,F] t752 = true := rfl
private def h754 : HereWit := (DF 2)
private theorem h754_ok : checkHereWit certSigmaS1Tbl st_358 0 [T,F,F,T] h754 = true := rfl
private def t755 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,F,T,F] t755 = true := rfl
private def t756 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,F,T,T] t756 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t757 : ShortTree := (PL 1 0)
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F,T] t757 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t757
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,F] t748 = true := checkShortTree_node_of h749_ok t750_ok t757_ok
private def t758 : ShortTree := (PL 1 0)
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T,T] t758 = true := rfl
private def t746 : ShortTree := SN (some h747) t748 t758
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_358 0 T [T] t746 = true := checkShortTree_node_of h747_ok t748_ok t758_ok
private def t744 : ShortTree := SN none t745 t746
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_358 0 T [] t744 = true := checkShortTree_node_of rfl t745_ok t746_ok
private theorem st_358_ok : ∃ st mv, certSigmaS1Tbl.get 358 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_358) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 0),(DL 1)])) t744) rfl (checkSigmaMove_freeze_of rfl rfl t744_ok)

private def sl53 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl53_ok : checkSigmaMoveSlice certSigmaS1Tbl 359 sl53 = true := rfl

private def sl54 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl54_ok : checkSigmaMoveSlice certSigmaS1Tbl 361 sl54 = true := rfl

private def st_362 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 1)
private def h761 : HereWit := (HS (SW 189 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h761_ok : checkHereWit certSigmaS1Tbl st_362 1 [F] h761 = true := rfl
private def t762 : ShortTree := (PR 4 0)
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,F] t762 = true := rfl
private def h764 : HereWit := (DF 4)
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_362 1 [T,F] h764 = true := rfl
private def t765 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) PF))) (PR 4 0)) PF))) PF)
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,T,F] t765 = true := rfl
private def t766 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 244 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,T,F] t766 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,F] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def h768 : HereWit := (DF 4)
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_362 1 [T] h768 = true := rfl
private def h770 : HereWit := (DF 4)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_362 1 [F,T] h770 = true := rfl
private def h772 : HereWit := (DF 6)
private theorem h772_ok : checkHereWit certSigmaS1Tbl st_362 1 [F,F,T] h772 = true := rfl
private def t773 : ShortTree := PF
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,F,F,T] t773 = true := rfl
private def h775 : HereWit := (DF 4)
private theorem h775_ok : checkHereWit certSigmaS1Tbl st_362 1 [T,F,F,T] h775 = true := rfl
private def t776 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 363 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF)
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,T,F,F,T] t776 = true := rfl
private def t777 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,T,F,F,T] t777 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,F,F,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,F,T] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t778 : ShortTree := (PR 4 0)
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,F,T] t778 = true := rfl
private def t769 : ShortTree := SN (some h770) t771 t778
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_362 1 F [F,T] t769 = true := checkShortTree_node_of h770_ok t771_ok t778_ok
private def t779 : ShortTree := (PR 4 0)
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T,T] t779 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t779
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_362 1 F [T] t767 = true := checkShortTree_node_of h768_ok t769_ok t779_ok
private def t759 : ShortTree := SN none t760 t767
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_362 1 F [] t759 = true := checkShortTree_node_of rfl t760_ok t767_ok
private theorem st_362_ok : ∃ st mv, certSigmaS1Tbl.get 362 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_362) (mv := MF 1 F (LS (SW 516 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t759) rfl (checkSigmaMove_freeze_of rfl rfl t759_ok)

private def st_363 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 0)
private def t781 : ShortTree := (PR 1 0)
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_363 0 F [F] t781 = true := rfl
private def h783 : HereWit := (DF 0)
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_363 0 [T] h783 = true := rfl
private def h785 : HereWit := (DF 0)
private theorem h785_ok : checkHereWit certSigmaS1Tbl st_363 0 [F,T] h785 = true := rfl
private def h787 : HereWit := (DF 1)
private theorem h787_ok : checkHereWit certSigmaS1Tbl st_363 0 [F,F,T] h787 = true := rfl
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_363 0 F [F,F,F,T] t788 = true := rfl
private def h790 : HereWit := (DF 0)
private theorem h790_ok : checkHereWit certSigmaS1Tbl st_363 0 [T,F,F,T] h790 = true := rfl
private def t791 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_363 0 F [F,T,F,F,T] t791 = true := rfl
private def t792 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_363 0 F [T,T,F,F,T] t792 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t792
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_363 0 F [T,F,F,T] t789 = true := checkShortTree_node_of h790_ok t791_ok t792_ok
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_363 0 F [F,F,T] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def t793 : ShortTree := (PR 0 0)
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_363 0 F [T,F,T] t793 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t793
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_363 0 F [F,T] t784 = true := checkShortTree_node_of h785_ok t786_ok t793_ok
private def t794 : ShortTree := (PR 0 0)
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_363 0 F [T,T] t794 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t794
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_363 0 F [T] t782 = true := checkShortTree_node_of h783_ok t784_ok t794_ok
private def t780 : ShortTree := SN none t781 t782
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_363 0 F [] t780 = true := checkShortTree_node_of rfl t781_ok t782_ok
private theorem st_363_ok : ∃ st mv, certSigmaS1Tbl.get 363 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_363) (mv := MF 0 F (LS (SW 517 0 1 0 0 [0,1,2,3,4,5,6])) t780) rfl (checkSigmaMove_freeze_of rfl rfl t780_ok)

private def st_364 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 1)
private def h797 : HereWit := (DF 4)
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_364 1 [F] h797 = true := rfl
private def t798 : ShortTree := (PL 4 0)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_364 1 T [F,F] t798 = true := rfl
private def h800 : HereWit := (DF 6)
private theorem h800_ok : checkHereWit certSigmaS1Tbl st_364 1 [F,T] h800 = true := rfl
private def t801 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (HS (SW 332 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HS (SW 347 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_364 1 T [F,T,F] t801 = true := rfl
private def t802 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_364 1 T [F,T,T] t802 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t802
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_364 1 T [F,T] t799 = true := checkShortTree_node_of h800_ok t801_ok t802_ok
private def t796 : ShortTree := SN (some h797) t798 t799
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_364 1 T [F] t796 = true := checkShortTree_node_of h797_ok t798_ok t799_ok
private def t803 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 365 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF) PF))) PF) PF))
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_364 1 T [T] t803 = true := rfl
private def t795 : ShortTree := SN none t796 t803
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_364 1 T [] t795 = true := checkShortTree_node_of rfl t796_ok t803_ok
private theorem st_364_ok : ∃ st mv, certSigmaS1Tbl.get 364 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_364) (mv := MF 1 T (LS (SW 518 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t795) rfl (checkSigmaMove_freeze_of rfl rfl t795_ok)

private def sl55 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl55_ok : checkSigmaMoveSlice certSigmaS1Tbl 365 sl55 = true := rfl

private def st_366 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 1)
private def h806 : HereWit := (DF 4)
private theorem h806_ok : checkHereWit certSigmaS1Tbl st_366 1 [F] h806 = true := rfl
private def t807 : ShortTree := (PR 4 0)
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_366 1 F [F,F] t807 = true := rfl
private def h809 : HereWit := (DF 4)
private theorem h809_ok : checkHereWit certSigmaS1Tbl st_366 1 [T,F] h809 = true := rfl
private def t810 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 6))) PF))) (PR 4 0)) PF))) PF)
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_366 1 F [F,T,F] t810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 367 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 368 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_366 1 F [T,T,F] t811 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t811
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_366 1 F [T,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t811_ok
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_366 1 F [F] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def t812 : ShortTree := (PR 4 0)
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_366 1 F [T] t812 = true := rfl
private def t804 : ShortTree := SN none t805 t812
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_366 1 F [] t804 = true := checkShortTree_node_of rfl t805_ok t812_ok
private theorem st_366_ok : ∃ st mv, certSigmaS1Tbl.get 366 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_366) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t804) rfl (checkSigmaMove_freeze_of rfl rfl t804_ok)

private def sl56 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl56_ok : checkSigmaMoveSlice certSigmaS1Tbl 367 sl56 = true := rfl

theorem sigmaS1P2_ok :
    ∀ i, 208 ≤ i → i < 369 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 292
  · 
    by_cases h1 : i < 251
    · 
      by_cases h2 : i < 229
      · 
        by_cases h3 : i < 220
        · 
          by_cases h4 : i < 214
          · 
            by_cases h5 : i < 212
            · 
              by_cases h6 : i < 209
              · exact (by omega : 208 = i) ▸ st_208_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 212; omega)
            · 
              by_cases h7 : i < 213
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 213; omega)
              · exact (by omega : 213 = i) ▸ st_213_ok
          · 
            by_cases h8 : i < 217
            · 
              by_cases h9 : i < 216
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 216; omega)
              · exact (by omega : 216 = i) ▸ st_216_ok
            · 
              by_cases h10 : i < 219
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 219; omega)
              · exact (by omega : 219 = i) ▸ st_219_ok
        · 
          by_cases h11 : i < 224
          · 
            by_cases h12 : i < 222
            · 
              by_cases h13 : i < 221
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 221; omega)
              · exact (by omega : 221 = i) ▸ st_221_ok
            · 
              by_cases h14 : i < 223
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 223; omega)
              · exact (by omega : 223 = i) ▸ st_223_ok
          · 
            by_cases h15 : i < 226
            · 
              by_cases h16 : i < 225
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 225; omega)
              · exact (by omega : 225 = i) ▸ st_225_ok
            · 
              by_cases h17 : i < 227
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 227; omega)
              · 
                by_cases h18 : i < 228
                · exact (by omega : 227 = i) ▸ st_227_ok
                · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 229; omega)
      · 
        by_cases h19 : i < 238
        · 
          by_cases h20 : i < 234
          · 
            by_cases h21 : i < 232
            · 
              by_cases h22 : i < 230
              · exact (by omega : 229 = i) ▸ st_229_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 232; omega)
            · 
              by_cases h23 : i < 233
              · exact (by omega : 232 = i) ▸ st_232_ok
              · exact (by omega : 233 = i) ▸ st_233_ok
          · 
            by_cases h24 : i < 236
            · 
              by_cases h25 : i < 235
              · exact (by omega : 234 = i) ▸ st_234_ok
              · exact (by omega : 235 = i) ▸ st_235_ok
            · 
              by_cases h26 : i < 237
              · exact (by omega : 236 = i) ▸ st_236_ok
              · exact (by omega : 237 = i) ▸ st_237_ok
        · 
          by_cases h27 : i < 243
          · 
            by_cases h28 : i < 241
            · 
              by_cases h29 : i < 240
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 240; omega)
              · exact (by omega : 240 = i) ▸ st_240_ok
            · 
              by_cases h30 : i < 242
              · exact (by omega : 241 = i) ▸ st_241_ok
              · exact (by omega : 242 = i) ▸ st_242_ok
          · 
            by_cases h31 : i < 246
            · 
              by_cases h32 : i < 245
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 245; omega)
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 246; omega)
            · 
              by_cases h33 : i < 247
              · exact (by omega : 246 = i) ▸ st_246_ok
              · 
                by_cases h34 : i < 250
                · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 250; omega)
                · exact (by omega : 250 = i) ▸ st_250_ok
    · 
      by_cases h35 : i < 271
      · 
        by_cases h36 : i < 260
        · 
          by_cases h37 : i < 256
          · 
            by_cases h38 : i < 254
            · 
              by_cases h39 : i < 253
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 253; omega)
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 254; omega)
            · 
              by_cases h40 : i < 255
              · exact (by omega : 254 = i) ▸ st_254_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 256; omega)
          · 
            by_cases h41 : i < 258
            · 
              by_cases h42 : i < 257
              · exact (by omega : 256 = i) ▸ st_256_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 258; omega)
            · 
              by_cases h43 : i < 259
              · exact (by omega : 258 = i) ▸ st_258_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 260; omega)
        · 
          by_cases h44 : i < 265
          · 
            by_cases h45 : i < 262
            · 
              by_cases h46 : i < 261
              · exact (by omega : 260 = i) ▸ st_260_ok
              · exact (by omega : 261 = i) ▸ st_261_ok
            · 
              by_cases h47 : i < 264
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 264; omega)
              · exact (by omega : 264 = i) ▸ st_264_ok
          · 
            by_cases h48 : i < 268
            · 
              by_cases h49 : i < 267
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 267; omega)
              · exact (by omega : 267 = i) ▸ st_267_ok
            · 
              by_cases h50 : i < 269
              · exact (by omega : 268 = i) ▸ st_268_ok
              · 
                by_cases h51 : i < 270
                · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 270; omega)
                · exact (by omega : 270 = i) ▸ st_270_ok
      · 
        by_cases h52 : i < 283
        · 
          by_cases h53 : i < 277
          · 
            by_cases h54 : i < 274
            · 
              by_cases h55 : i < 273
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 273; omega)
              · exact (by omega : 273 = i) ▸ st_273_ok
            · 
              by_cases h56 : i < 275
              · exact (by omega : 274 = i) ▸ st_274_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 277; omega)
          · 
            by_cases h57 : i < 280
            · 
              by_cases h58 : i < 278
              · exact (by omega : 277 = i) ▸ st_277_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 280; omega)
            · 
              by_cases h59 : i < 281
              · exact (by omega : 280 = i) ▸ st_280_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 283; omega)
        · 
          by_cases h60 : i < 287
          · 
            by_cases h61 : i < 285
            · 
              by_cases h62 : i < 284
              · exact (by omega : 283 = i) ▸ st_283_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 285; omega)
            · 
              by_cases h63 : i < 286
              · exact (by omega : 285 = i) ▸ st_285_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 287; omega)
          · 
            by_cases h64 : i < 289
            · 
              by_cases h65 : i < 288
              · exact (by omega : 287 = i) ▸ st_287_ok
              · exact (by omega : 288 = i) ▸ st_288_ok
            · 
              by_cases h66 : i < 290
              · exact (by omega : 289 = i) ▸ st_289_ok
              · 
                by_cases h67 : i < 291
                · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 291; omega)
                · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 292; omega)
  · 
    by_cases h68 : i < 328
    · 
      by_cases h69 : i < 311
      · 
        by_cases h70 : i < 300
        · 
          by_cases h71 : i < 296
          · 
            by_cases h72 : i < 294
            · 
              by_cases h73 : i < 293
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 293; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 294; omega)
            · 
              by_cases h74 : i < 295
              · exact (by omega : 294 = i) ▸ st_294_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 296; omega)
          · 
            by_cases h75 : i < 298
            · 
              by_cases h76 : i < 297
              · exact (by omega : 296 = i) ▸ st_296_ok
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 298; omega)
            · 
              by_cases h77 : i < 299
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 299; omega)
              · exact (by omega : 299 = i) ▸ st_299_ok
        · 
          by_cases h78 : i < 305
          · 
            by_cases h79 : i < 302
            · 
              by_cases h80 : i < 301
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 301; omega)
              · exact (by omega : 301 = i) ▸ st_301_ok
            · 
              by_cases h81 : i < 304
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 304; omega)
              · exact (by omega : 304 = i) ▸ st_304_ok
          · 
            by_cases h82 : i < 308
            · 
              by_cases h83 : i < 307
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 307; omega)
              · exact (by omega : 307 = i) ▸ st_307_ok
            · 
              by_cases h84 : i < 309
              · exact (by omega : 308 = i) ▸ st_308_ok
              · 
                by_cases h85 : i < 310
                · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 310; omega)
                · exact (by omega : 310 = i) ▸ st_310_ok
      · 
        by_cases h86 : i < 319
        · 
          by_cases h87 : i < 315
          · 
            by_cases h88 : i < 313
            · 
              by_cases h89 : i < 312
              · exact (by omega : 311 = i) ▸ st_311_ok
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 313; omega)
            · 
              by_cases h90 : i < 314
              · exact (by omega : 313 = i) ▸ st_313_ok
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 315; omega)
          · 
            by_cases h91 : i < 317
            · 
              by_cases h92 : i < 316
              · exact (by omega : 315 = i) ▸ st_315_ok
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 317; omega)
            · 
              by_cases h93 : i < 318
              · exact (by omega : 317 = i) ▸ st_317_ok
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 319; omega)
        · 
          by_cases h94 : i < 323
          · 
            by_cases h95 : i < 321
            · 
              by_cases h96 : i < 320
              · exact (by omega : 319 = i) ▸ st_319_ok
              · exact (by omega : 320 = i) ▸ st_320_ok
            · 
              by_cases h97 : i < 322
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 322; omega)
              · exact (by omega : 322 = i) ▸ st_322_ok
          · 
            by_cases h98 : i < 325
            · 
              by_cases h99 : i < 324
              · exact (by omega : 323 = i) ▸ st_323_ok
              · exact (by omega : 324 = i) ▸ st_324_ok
            · 
              by_cases h100 : i < 326
              · exact (by omega : 325 = i) ▸ st_325_ok
              · 
                by_cases h101 : i < 327
                · exact (by omega : 326 = i) ▸ st_326_ok
                · exact (by omega : 327 = i) ▸ st_327_ok
    · 
      by_cases h102 : i < 349
      · 
        by_cases h103 : i < 338
        · 
          by_cases h104 : i < 333
          · 
            by_cases h105 : i < 331
            · 
              by_cases h106 : i < 330
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 330; omega)
              · exact (by omega : 330 = i) ▸ st_330_ok
            · 
              by_cases h107 : i < 332
              · exact (by omega : 331 = i) ▸ st_331_ok
              · exact (by omega : 332 = i) ▸ st_332_ok
          · 
            by_cases h108 : i < 336
            · 
              by_cases h109 : i < 334
              · exact (by omega : 333 = i) ▸ st_333_ok
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 336; omega)
            · 
              by_cases h110 : i < 337
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 337; omega)
              · exact (by omega : 337 = i) ▸ st_337_ok
        · 
          by_cases h111 : i < 344
          · 
            by_cases h112 : i < 342
            · 
              by_cases h113 : i < 341
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 341; omega)
              · exact (by omega : 341 = i) ▸ st_341_ok
            · 
              by_cases h114 : i < 343
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 343; omega)
              · exact (by omega : 343 = i) ▸ st_343_ok
          · 
            by_cases h115 : i < 346
            · 
              by_cases h116 : i < 345
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 345; omega)
              · exact (by omega : 345 = i) ▸ st_345_ok
            · 
              by_cases h117 : i < 347
              · exact (by omega : 346 = i) ▸ st_346_ok
              · 
                by_cases h118 : i < 348
                · exact sigma_step_of_checkMoveSlice sl50_ok i (by omega) (by change i < 348; omega)
                · exact (by omega : 348 = i) ▸ st_348_ok
      · 
        by_cases h119 : i < 358
        · 
          by_cases h120 : i < 354
          · 
            by_cases h121 : i < 351
            · 
              by_cases h122 : i < 350
              · exact (by omega : 349 = i) ▸ st_349_ok
              · exact (by omega : 350 = i) ▸ st_350_ok
            · 
              by_cases h123 : i < 353
              · exact sigma_step_of_checkMoveSlice sl51_ok i (by omega) (by change i < 353; omega)
              · exact (by omega : 353 = i) ▸ st_353_ok
          · 
            by_cases h124 : i < 356
            · 
              by_cases h125 : i < 355
              · exact (by omega : 354 = i) ▸ st_354_ok
              · exact (by omega : 355 = i) ▸ st_355_ok
            · 
              by_cases h126 : i < 357
              · exact sigma_step_of_checkMoveSlice sl52_ok i (by omega) (by change i < 357; omega)
              · exact (by omega : 357 = i) ▸ st_357_ok
        · 
          by_cases h127 : i < 363
          · 
            by_cases h128 : i < 361
            · 
              by_cases h129 : i < 359
              · exact (by omega : 358 = i) ▸ st_358_ok
              · exact sigma_step_of_checkMoveSlice sl53_ok i (by omega) (by change i < 361; omega)
            · 
              by_cases h130 : i < 362
              · exact sigma_step_of_checkMoveSlice sl54_ok i (by omega) (by change i < 362; omega)
              · exact (by omega : 362 = i) ▸ st_362_ok
          · 
            by_cases h131 : i < 365
            · 
              by_cases h132 : i < 364
              · exact (by omega : 363 = i) ▸ st_363_ok
              · exact (by omega : 364 = i) ▸ st_364_ok
            · 
              by_cases h133 : i < 366
              · exact sigma_step_of_checkMoveSlice sl55_ok i (by omega) (by change i < 366; omega)
              · 
                by_cases h134 : i < 367
                · exact (by omega : 366 = i) ▸ st_366_ok
                · exact sigma_step_of_checkMoveSlice sl56_ok i (by omega) (by change i < 369; omega)

end SigmaS1P2

end XYXAvoid
