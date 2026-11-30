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
# Pure-Kernel `W_sigma` Verification Part 1 for `S1` (states 96..207)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P1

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

private def st_96 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 0)
private def t1 : ShortTree := (PR 0 0)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_96 0 F [F] t1 = true := rfl
private def h3 : HereWit := (DF 0)
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_96 0 [T] h3 = true := rfl
private def h5 : HereWit := (HS (SW 292 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_96 0 [F,T] h5 = true := rfl
private def h7 : HereWit := (DF 0)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_96 0 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_96 0 F [F,F,F,T] t8 = true := rfl
private def h10 : HereWit := (DF 0)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_96 0 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_96 0 F [F,T,F,F,T] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 339 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_96 0 F [T,T,F,F,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_96 0 F [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_96 0 F [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PR 0 0)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_96 0 F [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_96 0 F [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PR 0 0)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_96 0 F [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_96 0 F [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_96 0 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_96_ok : ∃ st mv, certSigmaS1Tbl.get 96 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_96) (mv := MF 0 F (LS (SW 393 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_97 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def t16 : ShortTree := (PR 0 0)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_97 0 F [F] t16 = true := rfl
private def h18 : HereWit := (HS (SW 395 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_97 0 [T] h18 = true := rfl
private def h20 : HereWit := (DF 0)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_97 0 [F,T] h20 = true := rfl
private def h22 : HereWit := (DF 0)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_97 0 [F,F,T] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_97 0 F [F,F,F,T] t23 = true := rfl
private def h25 : HereWit := (DF 0)
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_97 0 [T,F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_97 0 F [F,T,F,F,T] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 396 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_97 0 F [T,T,F,F,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_97 0 F [T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_97 0 F [F,F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := (PR 0 0)
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_97 0 F [T,F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_97 0 F [F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := (PR 0 0)
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_97 0 F [T,T] t29 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t29
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_97 0 F [T] t17 = true := checkShortTree_node_of h18_ok t19_ok t29_ok
private def t15 : ShortTree := SN none t16 t17
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_97 0 F [] t15 = true := checkShortTree_node_of rfl t16_ok t17_ok
private theorem st_97_ok : ∃ st mv, certSigmaS1Tbl.get 97 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_97) (mv := MF 0 F (LS (SW 394 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def st_98 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T] [T])] 0)
private def h32 : HereWit := (HS (SW 185 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_98 0 [F] h32 = true := rfl
private def h34 : HereWit := (HS (SW 194 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,F] h34 = true := rfl
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,F] t35 = true := rfl
private def h37 : HereWit := (HS (SW 202 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,F,T] h37 = true := rfl
private def h39 : HereWit := (DF 1)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,F,T,F] h39 = true := rfl
private def t40 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 217 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,T,F,F] t40 = true := rfl
private def t41 : ShortTree := (SN (some (HS (SW 238 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 265 1 2 0 0 [0,2,3,4,5,1,6]))) PF) PF))) PF) PF))
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,T,F,T] t41 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,T,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t42 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 271 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,T,T] t42 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t42
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F,T] t36 = true := checkShortTree_node_of h37_ok t38_ok t42_ok
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,F] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def h44 : HereWit := (DF 1)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,T] h44 = true := rfl
private def t45 : ShortTree := (PL 0 0)
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,F] t45 = true := rfl
private def h47 : HereWit := (DF 0)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,T,T] h47 = true := rfl
private def h49 : HereWit := (DF 0)
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_98 0 [F,T,T,F] h49 = true := rfl
private def t50 : ShortTree := (SN (some (HS (SW 358 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 395 1 2 0 0 [0,2,3,4,5,1,6]))) PF) PF)) PF) PF)))
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,T,F,F] t50 = true := rfl
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,T,F,T] t51 = true := rfl
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,T,F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,T,T] t52 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t52
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T,T] t46 = true := checkShortTree_node_of h47_ok t48_ok t52_ok
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F,T] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def t31 : ShortTree := SN (some h32) t33 t43
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_98 0 T [F] t31 = true := checkShortTree_node_of h32_ok t33_ok t43_ok
private def h54 : HereWit := (DF 0)
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_98 0 [T] h54 = true := rfl
private def h56 : HereWit := (DF 0)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_98 0 [T,F] h56 = true := rfl
private def h58 : HereWit := (HS (SW 398 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_98 0 [T,F,F] h58 = true := rfl
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,F] t59 = true := rfl
private def h61 : HereWit := (DF 1)
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_98 0 [T,F,F,T] h61 = true := rfl
private def h63 : HereWit := (HS (SW 399 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_98 0 [T,F,F,T,F] h63 = true := rfl
private def t64 : ShortTree := (SN (some (HS (SW 400 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)))
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,T,F,F] t64 = true := rfl
private def t65 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,T,F,T] t65 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t66 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,T,T] t66 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t66
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t66_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def t67 : ShortTree := (PL 0 0)
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F,T] t67 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t67
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t67_ok
private def t68 : ShortTree := (PL 0 0)
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T,T] t68 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t68
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_98 0 T [T] t53 = true := checkShortTree_node_of h54_ok t55_ok t68_ok
private def t30 : ShortTree := SN none t31 t53
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_98 0 T [] t30 = true := checkShortTree_node_of rfl t31_ok t53_ok
private theorem st_98_ok : ∃ st mv, certSigmaS1Tbl.get 98 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_98) (mv := MF 0 T (LS (SW 397 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_99 : SState := (SS [(SF [0] [] [T,F] [T,F]),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F] [T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F] [T,F])] 0)
private def h71 : HereWit := (HS (SW 178 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h71_ok : checkHereWit certSigmaS1Tbl st_99 0 [F] h71 = true := rfl
private def t72 : ShortTree := (PL 0 0)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,F] t72 = true := rfl
private def h74 : HereWit := (HS (SW 290 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_99 0 [F,T] h74 = true := rfl
private def h76 : HereWit := (DF 0)
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_99 0 [F,T,F] h76 = true := rfl
private def h78 : HereWit := (DF 1)
private theorem h78_ok : checkHereWit certSigmaS1Tbl st_99 0 [F,T,F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,F,F] t79 = true := rfl
private def h81 : HereWit := (HS (SW 305 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_99 0 [F,T,F,F,T] h81 = true := rfl
private def t82 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,F,T,F] t82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,F,T,T] t83 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,F,T] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t84 : ShortTree := (SN (some (HS (SW 328 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 351 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F,T] t84 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t84
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,F] t75 = true := checkShortTree_node_of h76_ok t77_ok t84_ok
private def t85 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 359 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T,T] t85 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t85
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F,T] t73 = true := checkShortTree_node_of h74_ok t75_ok t85_ok
private def t70 : ShortTree := SN (some h71) t72 t73
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_99 0 T [F] t70 = true := checkShortTree_node_of h71_ok t72_ok t73_ok
private def h87 : HereWit := (DF 1)
private theorem h87_ok : checkHereWit certSigmaS1Tbl st_99 0 [T] h87 = true := rfl
private def t88 : ShortTree := (PL 0 0)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,F] t88 = true := rfl
private def h90 : HereWit := (DF 0)
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_99 0 [T,T] h90 = true := rfl
private def h92 : HereWit := (DF 0)
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_99 0 [T,T,F] h92 = true := rfl
private def h94 : HereWit := (HS (SW 402 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h94_ok : checkHereWit certSigmaS1Tbl st_99 0 [T,T,F,F] h94 = true := rfl
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,F,F,F] t95 = true := rfl
private def t96 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 403 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,F,F,T] t96 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,F,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,F,T] t97 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t97
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t97_ok
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T,T] t98 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t98
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t98_ok
private def t86 : ShortTree := SN (some h87) t88 t89
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_99 0 T [T] t86 = true := checkShortTree_node_of h87_ok t88_ok t89_ok
private def t69 : ShortTree := SN none t70 t86
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_99 0 T [] t69 = true := checkShortTree_node_of rfl t70_ok t86_ok
private theorem st_99_ok : ∃ st mv, certSigmaS1Tbl.get 99 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_99) (mv := MF 0 T (LS (SW 401 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t69) rfl (checkSigmaMove_freeze_of rfl rfl t69_ok)

private def st_100 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F] [T,F,F])] 0)
private def t100 : ShortTree := (PL 0 0)
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_100 0 T [F] t100 = true := rfl
private def h102 : HereWit := (HS (SW 398 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_100 0 [T] h102 = true := rfl
private def h104 : HereWit := (DF 0)
private theorem h104_ok : checkHereWit certSigmaS1Tbl st_100 0 [T,F] h104 = true := rfl
private def h106 : HereWit := (DF 0)
private theorem h106_ok : checkHereWit certSigmaS1Tbl st_100 0 [T,F,F] h106 = true := rfl
private def t107 : ShortTree := PF
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,F,F] t107 = true := rfl
private def h109 : HereWit := (HS (SW 405 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_100 0 [T,F,F,T] h109 = true := rfl
private def t110 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 406 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,F,T,F] t110 = true := rfl
private def t111 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,F,T,T] t111 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,F,T] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,F] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def h113 : HereWit := (HS (SW 407 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h113_ok : checkHereWit certSigmaS1Tbl st_100 0 [T,F,T] h113 = true := rfl
private def t114 : ShortTree := PF
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,T,F] t114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 408 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,T,T] t115 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F,T] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t103 : ShortTree := SN (some h104) t105 t112
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,F] t103 = true := checkShortTree_node_of h104_ok t105_ok t112_ok
private def t116 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 409 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T,T] t116 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t116
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_100 0 T [T] t101 = true := checkShortTree_node_of h102_ok t103_ok t116_ok
private def t99 : ShortTree := SN none t100 t101
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_100 0 T [] t99 = true := checkShortTree_node_of rfl t100_ok t101_ok
private theorem st_100_ok : ∃ st mv, certSigmaS1Tbl.get 100 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_100) (mv := MF 0 T (LS (SW 404 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t99) rfl (checkSigmaMove_freeze_of rfl rfl t99_ok)

private def st_101 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T] [T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T] [T,F,F,T])] 0)
private def h119 : HereWit := (DF 0)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_101 0 [F] h119 = true := rfl
private def h121 : HereWit := (DF 0)
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_101 0 [F,F] h121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,F,F] t122 = true := rfl
private def h124 : HereWit := (HS (SW 405 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_101 0 [T,F,F] h124 = true := rfl
private def t125 : ShortTree := (PR 0 0)
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,T,F,F] t125 = true := rfl
private def t126 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 390 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,T,F,F] t126 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,F,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def t127 : ShortTree := (PR 0 0)
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,F] t127 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t127
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F] t118 = true := checkShortTree_node_of h119_ok t120_ok t127_ok
private def h129 : HereWit := (DF 0)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_101 0 [T] h129 = true := rfl
private def h131 : HereWit := (HS (SW 294 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_101 0 [F,T] h131 = true := rfl
private def h133 : HereWit := (HS (SW 203 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_101 0 [F,F,T] h133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,F,F,T] t134 = true := rfl
private def h136 : HereWit := (DF 0)
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_101 0 [T,F,F,T] h136 = true := rfl
private def t137 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,T,F,F,T] t137 = true := rfl
private def t138 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 251 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)) PF)
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,T,F,F,T] t138 = true := rfl
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,F,F,T] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,F,T] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t139 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF))) PF) PF)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,F,T] t139 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t139
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_101 0 F [F,T] t130 = true := checkShortTree_node_of h131_ok t132_ok t139_ok
private def t140 : ShortTree := (PR 0 0)
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T,T] t140 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t140
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_101 0 F [T] t128 = true := checkShortTree_node_of h129_ok t130_ok t140_ok
private def t117 : ShortTree := SN none t118 t128
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_101 0 F [] t117 = true := checkShortTree_node_of rfl t118_ok t128_ok
private theorem st_101_ok : ∃ st mv, certSigmaS1Tbl.get 101 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_101) (mv := MF 0 F (LS (SW 410 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t117) rfl (checkSigmaMove_freeze_of rfl rfl t117_ok)

private def st_102 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F] [T,F,F,T,F])] 0)
private def h143 : HereWit := (DF 0)
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_102 0 [F] h143 = true := rfl
private def t144 : ShortTree := (PL 0 0)
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_102 0 T [F,F] t144 = true := rfl
private def h146 : HereWit := (HS (SW 291 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_102 0 [F,T] h146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 338 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_102 0 T [F,T,F] t147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_102 0 T [F,T,T] t148 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_102 0 T [F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_102 0 T [F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def h150 : HereWit := (HS (SW 399 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h150_ok : checkHereWit certSigmaS1Tbl st_102 0 [T] h150 = true := rfl
private def t151 : ShortTree := (PL 0 0)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,F] t151 = true := rfl
private def h153 : HereWit := (DF 0)
private theorem h153_ok : checkHereWit certSigmaS1Tbl st_102 0 [T,T] h153 = true := rfl
private def h155 : HereWit := (DF 0)
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_102 0 [T,T,F] h155 = true := rfl
private def h157 : HereWit := (DF 0)
private theorem h157_ok : checkHereWit certSigmaS1Tbl st_102 0 [T,T,F,F] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,F,F,F] t158 = true := rfl
private def t159 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 412 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,F,F,T] t159 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,F,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,F,T] t160 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t160
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t160_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T,T] t161 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t161
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T,T] t152 = true := checkShortTree_node_of h153_ok t154_ok t161_ok
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_102 0 T [T] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t141 : ShortTree := SN none t142 t149
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_102 0 T [] t141 = true := checkShortTree_node_of rfl t142_ok t149_ok
private theorem st_102_ok : ∃ st mv, certSigmaS1Tbl.get 102 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_102) (mv := MF 0 T (LS (SW 411 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t141) rfl (checkSigmaMove_freeze_of rfl rfl t141_ok)

private def st_103 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F,F])] 0)
private def t163 : ShortTree := (PR 0 0)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_103 0 F [F] t163 = true := rfl
private def h165 : HereWit := (HS (SW 400 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_103 0 [T] h165 = true := rfl
private def h167 : HereWit := (DF 0)
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_103 0 [F,T] h167 = true := rfl
private def h169 : HereWit := (DF 0)
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_103 0 [F,F,T] h169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_103 0 F [F,F,F,T] t170 = true := rfl
private def h172 : HereWit := (DF 0)
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_103 0 [T,F,F,T] h172 = true := rfl
private def t173 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_103 0 F [F,T,F,F,T] t173 = true := rfl
private def t174 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 414 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_103 0 F [T,T,F,F,T] t174 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t174
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_103 0 F [T,F,F,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t174_ok
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_103 0 F [F,F,T] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t175 : ShortTree := (PR 0 0)
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_103 0 F [T,F,T] t175 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t175
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_103 0 F [F,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t175_ok
private def t176 : ShortTree := (PR 0 0)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_103 0 F [T,T] t176 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t176
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_103 0 F [T] t164 = true := checkShortTree_node_of h165_ok t166_ok t176_ok
private def t162 : ShortTree := SN none t163 t164
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_103 0 F [] t162 = true := checkShortTree_node_of rfl t163_ok t164_ok
private theorem st_103_ok : ∃ st mv, certSigmaS1Tbl.get 103 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_103) (mv := MF 0 F (LS (SW 413 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t162) rfl (checkSigmaMove_freeze_of rfl rfl t162_ok)

private def st_104 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 0)
private def t178 : ShortTree := (PR 0 0)
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_104 0 F [F] t178 = true := rfl
private def h180 : HereWit := (DF 0)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_104 0 [T] h180 = true := rfl
private def h182 : HereWit := (DF 0)
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_104 0 [F,T] h182 = true := rfl
private def h184 : HereWit := (DF 0)
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_104 0 [F,F,T] h184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_104 0 F [F,F,F,T] t185 = true := rfl
private def h187 : HereWit := (DF 0)
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_104 0 [T,F,F,T] h187 = true := rfl
private def t188 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_104 0 F [F,T,F,F,T] t188 = true := rfl
private def t189 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 363 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 386 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF)) PF)
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_104 0 F [T,T,F,F,T] t189 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_104 0 F [T,F,F,T] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_104 0 F [F,F,T] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t190 : ShortTree := (PR 0 0)
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_104 0 F [T,F,T] t190 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t190
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_104 0 F [F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t190_ok
private def t191 : ShortTree := (PR 0 0)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_104 0 F [T,T] t191 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t191
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_104 0 F [T] t179 = true := checkShortTree_node_of h180_ok t181_ok t191_ok
private def t177 : ShortTree := SN none t178 t179
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_104 0 F [] t177 = true := checkShortTree_node_of rfl t178_ok t179_ok
private theorem st_104_ok : ∃ st mv, certSigmaS1Tbl.get 104 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_104) (mv := MF 0 F (LS (SW 415 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t177) rfl (checkSigmaMove_freeze_of rfl rfl t177_ok)

private def st_105 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T,F])] 0)
private def t193 : ShortTree := (PL 0 0)
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_105 0 T [F] t193 = true := rfl
private def h195 : HereWit := (DF 0)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_105 0 [T] h195 = true := rfl
private def t196 : ShortTree := (PL 0 0)
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,F] t196 = true := rfl
private def h198 : HereWit := (DF 0)
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_105 0 [T,T] h198 = true := rfl
private def h200 : HereWit := (DF 0)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_105 0 [T,T,F] h200 = true := rfl
private def h202 : HereWit := (DF 0)
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_105 0 [T,T,F,F] h202 = true := rfl
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,F,F,F] t203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 417 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,F,F,T] t204 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,F,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,F,T] t205 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t205
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t205_ok
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T,T] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_105 0 T [T] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def t192 : ShortTree := SN none t193 t194
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_105 0 T [] t192 = true := checkShortTree_node_of rfl t193_ok t194_ok
private theorem st_105_ok : ∃ st mv, certSigmaS1Tbl.get 105 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_105) (mv := MF 0 T (LS (SW 416 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t192) rfl (checkSigmaMove_freeze_of rfl rfl t192_ok)

private def st_106 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T])] 0)
private def t208 : ShortTree := (PL 0 0)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_106 0 T [F] t208 = true := rfl
private def h210 : HereWit := (DF 0)
private theorem h210_ok : checkHereWit certSigmaS1Tbl st_106 0 [T] h210 = true := rfl
private def h212 : HereWit := (DF 0)
private theorem h212_ok : checkHereWit certSigmaS1Tbl st_106 0 [T,F] h212 = true := rfl
private def h214 : HereWit := (DF 0)
private theorem h214_ok : checkHereWit certSigmaS1Tbl st_106 0 [T,F,F] h214 = true := rfl
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,F,F] t215 = true := rfl
private def h217 : HereWit := (DF 0)
private theorem h217_ok : checkHereWit certSigmaS1Tbl st_106 0 [T,F,F,T] h217 = true := rfl
private def t218 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 419 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,F,T,F] t218 = true := rfl
private def t219 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,F,T,T] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t220 : ShortTree := (PL 0 0)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F,T] t220 = true := rfl
private def t211 : ShortTree := SN (some h212) t213 t220
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,F] t211 = true := checkShortTree_node_of h212_ok t213_ok t220_ok
private def t221 : ShortTree := (PL 0 0)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T,T] t221 = true := rfl
private def t209 : ShortTree := SN (some h210) t211 t221
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_106 0 T [T] t209 = true := checkShortTree_node_of h210_ok t211_ok t221_ok
private def t207 : ShortTree := SN none t208 t209
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_106 0 T [] t207 = true := checkShortTree_node_of rfl t208_ok t209_ok
private theorem st_106_ok : ∃ st mv, certSigmaS1Tbl.get 106 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_106) (mv := MF 0 T (LS (SW 418 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t207) rfl (checkSigmaMove_freeze_of rfl rfl t207_ok)

private def st_107 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T])] 0)
private def t223 : ShortTree := (PR 0 0)
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_107 0 F [F] t223 = true := rfl
private def h225 : HereWit := (DF 0)
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_107 0 [T] h225 = true := rfl
private def h227 : HereWit := (DF 0)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_107 0 [F,T] h227 = true := rfl
private def h229 : HereWit := (DF 0)
private theorem h229_ok : checkHereWit certSigmaS1Tbl st_107 0 [F,F,T] h229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_107 0 F [F,F,F,T] t230 = true := rfl
private def h232 : HereWit := (DF 0)
private theorem h232_ok : checkHereWit certSigmaS1Tbl st_107 0 [T,F,F,T] h232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_107 0 F [F,T,F,F,T] t233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 253 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_107 0 F [T,T,F,F,T] t234 = true := rfl
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_107 0 F [T,F,F,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_107 0 F [F,F,T] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def t235 : ShortTree := (PR 0 0)
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_107 0 F [T,F,T] t235 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t235
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_107 0 F [F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t235_ok
private def t236 : ShortTree := (PR 0 0)
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_107 0 F [T,T] t236 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t236
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_107 0 F [T] t224 = true := checkShortTree_node_of h225_ok t226_ok t236_ok
private def t222 : ShortTree := SN none t223 t224
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_107 0 F [] t222 = true := checkShortTree_node_of rfl t223_ok t224_ok
private theorem st_107_ok : ∃ st mv, certSigmaS1Tbl.get 107 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_107) (mv := MF 0 F (LS (SW 420 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t222) rfl (checkSigmaMove_freeze_of rfl rfl t222_ok)

private def st_108 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F])] 0)
private def t238 : ShortTree := (PR 0 0)
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_108 0 F [F] t238 = true := rfl
private def h240 : HereWit := (DF 0)
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_108 0 [T] h240 = true := rfl
private def h242 : HereWit := (DF 0)
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_108 0 [F,T] h242 = true := rfl
private def h244 : HereWit := (DF 0)
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_108 0 [F,F,T] h244 = true := rfl
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_108 0 F [F,F,F,T] t245 = true := rfl
private def h247 : HereWit := (DF 0)
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_108 0 [T,F,F,T] h247 = true := rfl
private def t248 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_108 0 F [F,T,F,F,T] t248 = true := rfl
private def t249 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 340 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_108 0 F [T,T,F,F,T] t249 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_108 0 F [T,F,F,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_108 0 F [F,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t250 : ShortTree := (PR 0 0)
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_108 0 F [T,F,T] t250 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t250
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_108 0 F [F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t250_ok
private def t251 : ShortTree := (PR 0 0)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_108 0 F [T,T] t251 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t251
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_108 0 F [T] t239 = true := checkShortTree_node_of h240_ok t241_ok t251_ok
private def t237 : ShortTree := SN none t238 t239
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_108 0 F [] t237 = true := checkShortTree_node_of rfl t238_ok t239_ok
private theorem st_108_ok : ∃ st mv, certSigmaS1Tbl.get 108 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_108) (mv := MF 0 F (LS (SW 421 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t237) rfl (checkSigmaMove_freeze_of rfl rfl t237_ok)

private def st_109 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def t253 : ShortTree := (PR 0 0)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_109 0 F [F] t253 = true := rfl
private def h255 : HereWit := (DF 0)
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_109 0 [T] h255 = true := rfl
private def h257 : HereWit := (DF 0)
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_109 0 [F,T] h257 = true := rfl
private def h259 : HereWit := (DF 0)
private theorem h259_ok : checkHereWit certSigmaS1Tbl st_109 0 [F,F,T] h259 = true := rfl
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_109 0 F [F,F,F,T] t260 = true := rfl
private def h262 : HereWit := (DF 0)
private theorem h262_ok : checkHereWit certSigmaS1Tbl st_109 0 [T,F,F,T] h262 = true := rfl
private def t263 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_109 0 F [F,T,F,F,T] t263 = true := rfl
private def t264 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 423 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_109 0 F [T,T,F,F,T] t264 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_109 0 F [T,F,F,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_109 0 F [F,F,T] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t265 : ShortTree := (PR 0 0)
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_109 0 F [T,F,T] t265 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t265
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_109 0 F [F,T] t256 = true := checkShortTree_node_of h257_ok t258_ok t265_ok
private def t266 : ShortTree := (PR 0 0)
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_109 0 F [T,T] t266 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t266
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_109 0 F [T] t254 = true := checkShortTree_node_of h255_ok t256_ok t266_ok
private def t252 : ShortTree := SN none t253 t254
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_109 0 F [] t252 = true := checkShortTree_node_of rfl t253_ok t254_ok
private theorem st_109_ok : ∃ st mv, certSigmaS1Tbl.get 109 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_109) (mv := MF 0 F (LS (SW 422 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t252) rfl (checkSigmaMove_freeze_of rfl rfl t252_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 424 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 110 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 425 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 111 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 426 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 112 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 427 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 113 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 114 sl4 = true := rfl

private def st_115 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T])] 0)
private def t268 : ShortTree := (PL 0 0)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_115 0 T [F] t268 = true := rfl
private def h270 : HereWit := (DF 0)
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_115 0 [T] h270 = true := rfl
private def h272 : HereWit := (DF 0)
private theorem h272_ok : checkHereWit certSigmaS1Tbl st_115 0 [T,F] h272 = true := rfl
private def h274 : HereWit := (DF 0)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_115 0 [T,F,F] h274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,F,F] t275 = true := rfl
private def h277 : HereWit := (DF 0)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_115 0 [T,F,F,T] h277 = true := rfl
private def t278 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,F,T,F] t278 = true := rfl
private def t279 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 430 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,F,T,T] t279 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,F,T] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t280 : ShortTree := (PL 0 0)
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F,T] t280 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t280
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,F] t271 = true := checkShortTree_node_of h272_ok t273_ok t280_ok
private def t281 : ShortTree := (PL 0 0)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T,T] t281 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t281
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_115 0 T [T] t269 = true := checkShortTree_node_of h270_ok t271_ok t281_ok
private def t267 : ShortTree := SN none t268 t269
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_115 0 T [] t267 = true := checkShortTree_node_of rfl t268_ok t269_ok
private theorem st_115_ok : ∃ st mv, certSigmaS1Tbl.get 115 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_115) (mv := MF 0 T (LS (SW 429 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t267) rfl (checkSigmaMove_freeze_of rfl rfl t267_ok)

private def st_116 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T])] 0)
private def h284 : HereWit := (DF 0)
private theorem h284_ok : checkHereWit certSigmaS1Tbl st_116 0 [F] h284 = true := rfl
private def h286 : HereWit := (DF 0)
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_116 0 [F,F] h286 = true := rfl
private def t287 : ShortTree := PF
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,F,F] t287 = true := rfl
private def h289 : HereWit := (DF 0)
private theorem h289_ok : checkHereWit certSigmaS1Tbl st_116 0 [F,F,T] h289 = true := rfl
private def t290 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 266 1 2 0 0 [0,2,3,4,5,1,6]))) PF) PF))) PF) PF)))
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,F,T,F] t290 = true := rfl
private def t291 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 272 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 286 1 2 0 0 [0,2,3,4,5,1,6])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,F,T,T] t291 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,F,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,F] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t292 : ShortTree := (PL 0 0)
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F,T] t292 = true := rfl
private def t283 : ShortTree := SN (some h284) t285 t292
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_116 0 T [F] t283 = true := checkShortTree_node_of h284_ok t285_ok t292_ok
private def t293 : ShortTree := (PL 0 0)
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_116 0 T [T] t293 = true := rfl
private def t282 : ShortTree := SN none t283 t293
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_116 0 T [] t282 = true := checkShortTree_node_of rfl t283_ok t293_ok
private theorem st_116_ok : ∃ st mv, certSigmaS1Tbl.get 116 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_116) (mv := MF 0 T (LS (SW 431 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t282) rfl (checkSigmaMove_freeze_of rfl rfl t282_ok)

private def st_117 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F])] 0)
private def h296 : HereWit := (DF 0)
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_117 0 [F] h296 = true := rfl
private def t297 : ShortTree := (PL 0 0)
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_117 0 T [F,F] t297 = true := rfl
private def h299 : HereWit := (DF 0)
private theorem h299_ok : checkHereWit certSigmaS1Tbl st_117 0 [F,T] h299 = true := rfl
private def t300 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 352 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_117 0 T [F,T,F] t300 = true := rfl
private def t301 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 360 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 374 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_117 0 T [F,T,T] t301 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_117 0 T [F,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_117 0 T [F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t302 : ShortTree := (PL 0 0)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_117 0 T [T] t302 = true := rfl
private def t294 : ShortTree := SN none t295 t302
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_117 0 T [] t294 = true := checkShortTree_node_of rfl t295_ok t302_ok
private theorem st_117_ok : ∃ st mv, certSigmaS1Tbl.get 117 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_117) (mv := MF 0 T (LS (SW 432 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t294) rfl (checkSigmaMove_freeze_of rfl rfl t294_ok)

private def st_118 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F])] 0)
private def t304 : ShortTree := (PL 0 0)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_118 0 T [F] t304 = true := rfl
private def h306 : HereWit := (DF 0)
private theorem h306_ok : checkHereWit certSigmaS1Tbl st_118 0 [T] h306 = true := rfl
private def t307 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 434 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_118 0 T [T,F] t307 = true := rfl
private def h309 : HereWit := (DF 0)
private theorem h309_ok : checkHereWit certSigmaS1Tbl st_118 0 [T,T] h309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 435 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 436 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_118 0 T [T,T,F] t310 = true := rfl
private def t311 : ShortTree := PF
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_118 0 T [T,T,T] t311 = true := rfl
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_118 0 T [T,T] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_118 0 T [T] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t303 : ShortTree := SN none t304 t305
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_118 0 T [] t303 = true := checkShortTree_node_of rfl t304_ok t305_ok
private theorem st_118_ok : ∃ st mv, certSigmaS1Tbl.get 118 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_118) (mv := MF 0 T (LS (SW 433 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t303) rfl (checkSigmaMove_freeze_of rfl rfl t303_ok)

private def st_119 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 0)
private def t313 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 391 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF) PF)))
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_119 0 T [F] t313 = true := rfl
private def h315 : HereWit := (DF 0)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_119 0 [T] h315 = true := rfl
private def h317 : HereWit := (DF 0)
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_119 0 [T,F] h317 = true := rfl
private def h319 : HereWit := (HS (SW 406 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h319_ok : checkHereWit certSigmaS1Tbl st_119 0 [T,F,F] h319 = true := rfl
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,F,F,F] t320 = true := rfl
private def t321 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 419 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,F,F,T] t321 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t321
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,F,F] t318 = true := checkShortTree_node_of h319_ok t320_ok t321_ok
private def t322 : ShortTree := (PL 0 0)
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,F,T] t322 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t322
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t322_ok
private def t323 : ShortTree := (PL 0 0)
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T,T] t323 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t323
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_119 0 T [T] t314 = true := checkShortTree_node_of h315_ok t316_ok t323_ok
private def t312 : ShortTree := SN none t313 t314
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_119 0 T [] t312 = true := checkShortTree_node_of rfl t313_ok t314_ok
private theorem st_119_ok : ∃ st mv, certSigmaS1Tbl.get 119 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_119) (mv := MF 0 T (LS (SW 437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t312) rfl (checkSigmaMove_freeze_of rfl rfl t312_ok)

private def st_120 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,T,T,F,F,T,F])] 0)
private def t324 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 439 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_120 0 T [] t324 = true := rfl
private theorem st_120_ok : ∃ st mv, certSigmaS1Tbl.get 120 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_120) (mv := MF 0 T (LS (SW 438 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t324) rfl (checkSigmaMove_freeze_of rfl rfl t324_ok)

private def st_121 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 0)
private def t325 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 441 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_121 0 T [] t325 = true := rfl
private theorem st_121_ok : ∃ st mv, certSigmaS1Tbl.get 121 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_121) (mv := MF 0 T (LS (SW 440 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t325) rfl (checkSigmaMove_freeze_of rfl rfl t325_ok)

private def st_122 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T])] 0)
private def h328 : HereWit := (DF 0)
private theorem h328_ok : checkHereWit certSigmaS1Tbl st_122 0 [F] h328 = true := rfl
private def h330 : HereWit := (HS (SW 199 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h330_ok : checkHereWit certSigmaS1Tbl st_122 0 [F,F] h330 = true := rfl
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,F,F] t331 = true := rfl
private def h333 : HereWit := (DF 0)
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_122 0 [F,F,T] h333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 222 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,F,T,F] t334 = true := rfl
private def t335 : ShortTree := (PL 0 0)
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,F,T,T] t335 = true := rfl
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,F,T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t336 : ShortTree := (PL 0 0)
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F,T] t336 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t336
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_122 0 T [F] t327 = true := checkShortTree_node_of h328_ok t329_ok t336_ok
private def t337 : ShortTree := (PL 0 0)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_122 0 T [T] t337 = true := rfl
private def t326 : ShortTree := SN none t327 t337
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_122 0 T [] t326 = true := checkShortTree_node_of rfl t327_ok t337_ok
private theorem st_122_ok : ∃ st mv, certSigmaS1Tbl.get 122 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_122) (mv := MF 0 T (LS (SW 442 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def st_123 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F])] 0)
private def h340 : HereWit := (HS (SW 183 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_123 0 [F] h340 = true := rfl
private def t341 : ShortTree := (PL 0 0)
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,F] t341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_123 0 [F,T] h343 = true := rfl
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_123 0 [F,T,F] h345 = true := rfl
private def h347 : HereWit := (DF 0)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_123 0 [F,T,F,F] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,F,F] t348 = true := rfl
private def h350 : HereWit := (DF 0)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_123 0 [F,T,F,F,T] h350 = true := rfl
private def t351 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 309 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,F,T,F] t351 = true := rfl
private def t352 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,F,T,T] t352 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t353 : ShortTree := (PL 0 0)
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F,T] t353 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t353
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t353_ok
private def t354 : ShortTree := (PL 0 0)
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T,T] t354 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t354
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t354_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_123 0 T [F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t355 : ShortTree := (PL 0 0)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_123 0 T [T] t355 = true := rfl
private def t338 : ShortTree := SN none t339 t355
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_123 0 T [] t338 = true := checkShortTree_node_of rfl t339_ok t355_ok
private theorem st_123_ok : ∃ st mv, certSigmaS1Tbl.get 123 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_123) (mv := MF 0 T (LS (SW 443 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def st_124 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T,T])] 0)
private def h358 : HereWit := (DF 0)
private theorem h358_ok : checkHereWit certSigmaS1Tbl st_124 0 [F] h358 = true := rfl
private def h360 : HereWit := (HS (SW 198 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_124 0 [F,F] h360 = true := rfl
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_124 0 T [F,F,F] t361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_124 0 T [F,F,T] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_124 0 T [F,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t363 : ShortTree := (PL 0 0)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_124 0 T [F,T] t363 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t363
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_124 0 T [F] t357 = true := checkShortTree_node_of h358_ok t359_ok t363_ok
private def t364 : ShortTree := (PL 0 0)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_124 0 T [T] t364 = true := rfl
private def t356 : ShortTree := SN none t357 t364
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_124 0 T [] t356 = true := checkShortTree_node_of rfl t357_ok t364_ok
private theorem st_124_ok : ∃ st mv, certSigmaS1Tbl.get 124 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_124) (mv := MF 0 T (LS (SW 444 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t356) rfl (checkSigmaMove_freeze_of rfl rfl t356_ok)

private def st_125 : SState := (SS [(SF [0] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F] [T,F,F,T,T,F])] 0)
private def h367 : HereWit := (HS (SW 182 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_125 0 [F] h367 = true := rfl
private def t368 : ShortTree := (PL 0 0)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,F] t368 = true := rfl
private def h370 : HereWit := (DF 0)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_125 0 [F,T] h370 = true := rfl
private def h372 : HereWit := (DF 0)
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_125 0 [F,T,F] h372 = true := rfl
private def h374 : HereWit := (DF 0)
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_125 0 [F,T,F,F] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,F,F,F] t375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,F,F,T] t376 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,F,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t377 : ShortTree := (PL 0 0)
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,F,T] t377 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t377
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,F] t371 = true := checkShortTree_node_of h372_ok t373_ok t377_ok
private def t378 : ShortTree := (PL 0 0)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T,T] t378 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t378
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t378_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_125 0 T [F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t379 : ShortTree := (PL 0 0)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_125 0 T [T] t379 = true := rfl
private def t365 : ShortTree := SN none t366 t379
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_125 0 T [] t365 = true := checkShortTree_node_of rfl t366_ok t379_ok
private theorem st_125_ok : ∃ st mv, certSigmaS1Tbl.get 125 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_125) (mv := MF 0 T (LS (SW 445 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t365) rfl (checkSigmaMove_freeze_of rfl rfl t365_ok)

private def st_126 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 0)
private def t381 : ShortTree := (PL 0 0)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_126 0 T [F] t381 = true := rfl
private def h383 : HereWit := (DF 0)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_126 0 [T] h383 = true := rfl
private def h385 : HereWit := (DF 0)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_126 0 [T,F] h385 = true := rfl
private def h387 : HereWit := (DF 0)
private theorem h387_ok : checkHereWit certSigmaS1Tbl st_126 0 [T,F,F] h387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,F,F] t388 = true := rfl
private def h390 : HereWit := (DF 0)
private theorem h390_ok : checkHereWit certSigmaS1Tbl st_126 0 [T,F,F,T] h390 = true := rfl
private def t391 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 430 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 441 1 2 0 0 [0,2,3,4,5,1,6])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,F,T,F] t391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,F,T,T] t392 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t392
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t392_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,F] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t393 : ShortTree := (PL 0 0)
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F,T] t393 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t393
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t393_ok
private def t394 : ShortTree := (PL 0 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T,T] t394 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t394
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_126 0 T [T] t382 = true := checkShortTree_node_of h383_ok t384_ok t394_ok
private def t380 : ShortTree := SN none t381 t382
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_126 0 T [] t380 = true := checkShortTree_node_of rfl t381_ok t382_ok
private theorem st_126_ok : ∃ st mv, certSigmaS1Tbl.get 126 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_126) (mv := MF 0 T (LS (SW 446 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t380) rfl (checkSigmaMove_freeze_of rfl rfl t380_ok)

private def st_127 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 0)
private def h397 : HereWit := (DF 0)
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_127 0 [F] h397 = true := rfl
private def h399 : HereWit := (DF 0)
private theorem h399_ok : checkHereWit certSigmaS1Tbl st_127 0 [F,F] h399 = true := rfl
private def t400 : ShortTree := PF
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,F,F] t400 = true := rfl
private def h402 : HereWit := (DF 0)
private theorem h402_ok : checkHereWit certSigmaS1Tbl st_127 0 [F,F,T] h402 = true := rfl
private def t403 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 239 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 257 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,F,T,F] t403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,F,T,T] t404 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,F,T] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t398 : ShortTree := SN (some h399) t400 t401
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,F] t398 = true := checkShortTree_node_of h399_ok t400_ok t401_ok
private def t405 : ShortTree := (PL 0 0)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F,T] t405 = true := rfl
private def t396 : ShortTree := SN (some h397) t398 t405
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_127 0 T [F] t396 = true := checkShortTree_node_of h397_ok t398_ok t405_ok
private def t406 : ShortTree := (PL 0 0)
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_127 0 T [T] t406 = true := rfl
private def t395 : ShortTree := SN none t396 t406
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_127 0 T [] t395 = true := checkShortTree_node_of rfl t396_ok t406_ok
private theorem st_127_ok : ∃ st mv, certSigmaS1Tbl.get 127 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_127) (mv := MF 0 T (LS (SW 447 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_128 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F])] 0)
private def h409 : HereWit := (DF 0)
private theorem h409_ok : checkHereWit certSigmaS1Tbl st_128 0 [F] h409 = true := rfl
private def t410 : ShortTree := (PL 0 0)
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_128 0 T [F,F] t410 = true := rfl
private def h412 : HereWit := (DF 0)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_128 0 [F,T] h412 = true := rfl
private def t413 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 329 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 344 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_128 0 T [F,T,F] t413 = true := rfl
private def t414 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_128 0 T [F,T,T] t414 = true := rfl
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_128 0 T [F,T] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_128 0 T [F] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t415 : ShortTree := (PL 0 0)
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_128 0 T [T] t415 = true := rfl
private def t407 : ShortTree := SN none t408 t415
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_128 0 T [] t407 = true := checkShortTree_node_of rfl t408_ok t415_ok
private theorem st_128_ok : ∃ st mv, certSigmaS1Tbl.get 128 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_128) (mv := MF 0 T (LS (SW 448 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t407) rfl (checkSigmaMove_freeze_of rfl rfl t407_ok)

private def st_129 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F])] 0)
private def t417 : ShortTree := (PL 0 0)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_129 0 T [F] t417 = true := rfl
private def h419 : HereWit := (DF 0)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_129 0 [T] h419 = true := rfl
private def h421 : HereWit := (DF 0)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_129 0 [T,F] h421 = true := rfl
private def t422 : ShortTree := (PL 0 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,F,F] t422 = true := rfl
private def h424 : HereWit := (HS (SW 450 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_129 0 [T,F,T] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,F,T,F] t425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 451 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,F,T,T] t426 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,F,T] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t420 : ShortTree := SN (some h421) t422 t423
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,F] t420 = true := checkShortTree_node_of h421_ok t422_ok t423_ok
private def t427 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T,T] t427 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t427
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_129 0 T [T] t418 = true := checkShortTree_node_of h419_ok t420_ok t427_ok
private def t416 : ShortTree := SN none t417 t418
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_129 0 T [] t416 = true := checkShortTree_node_of rfl t417_ok t418_ok
private theorem st_129_ok : ∃ st mv, certSigmaS1Tbl.get 129 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_129) (mv := MF 0 T (LS (SW 449 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t416) rfl (checkSigmaMove_freeze_of rfl rfl t416_ok)

private def st_130 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h430 : HereWit := (DF 0)
private theorem h430_ok : checkHereWit certSigmaS1Tbl st_130 0 [F] h430 = true := rfl
private def t431 : ShortTree := (PL 0 0)
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,F] t431 = true := rfl
private def h433 : HereWit := (HS (SW 295 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_130 0 [F,T] h433 = true := rfl
private def t434 : ShortTree := (PL 0 0)
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,T,F] t434 = true := rfl
private def h436 : HereWit := (DF 0)
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_130 0 [F,T,T] h436 = true := rfl
private def t437 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 380 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF)
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,T,T,F] t437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,T,T,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,T,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_130 0 T [F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t439 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_130 0 T [T] t439 = true := rfl
private def t428 : ShortTree := SN none t429 t439
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_130 0 T [] t428 = true := checkShortTree_node_of rfl t429_ok t439_ok
private theorem st_130_ok : ∃ st mv, certSigmaS1Tbl.get 130 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_130) (mv := MF 0 T (LS (SW 452 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t428) rfl (checkSigmaMove_freeze_of rfl rfl t428_ok)

private def st_131 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t441 : ShortTree := (PL 0 0)
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_131 0 T [F] t441 = true := rfl
private def h443 : HereWit := (DF 0)
private theorem h443_ok : checkHereWit certSigmaS1Tbl st_131 0 [T] h443 = true := rfl
private def t444 : ShortTree := (PL 0 0)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,F] t444 = true := rfl
private def h446 : HereWit := (DF 0)
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_131 0 [T,T] h446 = true := rfl
private def h448 : HereWit := (DF 0)
private theorem h448_ok : checkHereWit certSigmaS1Tbl st_131 0 [T,T,F] h448 = true := rfl
private def h450 : HereWit := (DF 0)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_131 0 [T,T,F,F] h450 = true := rfl
private def t451 : ShortTree := PF
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,F,F,F] t451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 454 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,F,F,T] t452 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,F,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,F,T] t453 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t453
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t453_ok
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T,T] t454 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t454
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T,T] t445 = true := checkShortTree_node_of h446_ok t447_ok t454_ok
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_131 0 T [T] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t440 : ShortTree := SN none t441 t442
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_131 0 T [] t440 = true := checkShortTree_node_of rfl t441_ok t442_ok
private theorem st_131_ok : ∃ st mv, certSigmaS1Tbl.get 131 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_131) (mv := MF 0 T (LS (SW 453 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t440) rfl (checkSigmaMove_freeze_of rfl rfl t440_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 455 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 132 sl5 = true := rfl

private def st_133 : SState := (SS [(SF [0] [] [T,F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T] [T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T] [T,F,T])] 0)
private def t456 : ShortTree := (PL 0 0)
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_133 0 T [F] t456 = true := rfl
private def h458 : HereWit := (DF 0)
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_133 0 [T] h458 = true := rfl
private def h460 : HereWit := (DF 0)
private theorem h460_ok : checkHereWit certSigmaS1Tbl st_133 0 [T,F] h460 = true := rfl
private def h462 : HereWit := (HS (SW 407 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h462_ok : checkHereWit certSigmaS1Tbl st_133 0 [T,F,F] h462 = true := rfl
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,F,F] t463 = true := rfl
private def h465 : HereWit := (DF 0)
private theorem h465_ok : checkHereWit certSigmaS1Tbl st_133 0 [T,F,F,T] h465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,F,T,F] t466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 450 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,F,T,T] t467 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,F,T] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t461 : ShortTree := SN (some h462) t463 t464
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,F] t461 = true := checkShortTree_node_of h462_ok t463_ok t464_ok
private def t468 : ShortTree := (PL 0 0)
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F,T] t468 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t468
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,F] t459 = true := checkShortTree_node_of h460_ok t461_ok t468_ok
private def t469 : ShortTree := (PL 0 0)
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T,T] t469 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t469
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_133 0 T [T] t457 = true := checkShortTree_node_of h458_ok t459_ok t469_ok
private def t455 : ShortTree := SN none t456 t457
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_133 0 T [] t455 = true := checkShortTree_node_of rfl t456_ok t457_ok
private theorem st_133_ok : ∃ st mv, certSigmaS1Tbl.get 133 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_133) (mv := MF 0 T (LS (SW 456 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t455) rfl (checkSigmaMove_freeze_of rfl rfl t455_ok)

private def st_134 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T] [T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T] [T,F,T,T])] 0)
private def h472 : HereWit := (DF 0)
private theorem h472_ok : checkHereWit certSigmaS1Tbl st_134 0 [F] h472 = true := rfl
private def h474 : HereWit := (HS (SW 200 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h474_ok : checkHereWit certSigmaS1Tbl st_134 0 [F,F] h474 = true := rfl
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,F,F] t475 = true := rfl
private def h477 : HereWit := (DF 0)
private theorem h477_ok : checkHereWit certSigmaS1Tbl st_134 0 [F,F,T] h477 = true := rfl
private def t478 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,F,T,F] t478 = true := rfl
private def t479 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 278 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,F,T,T] t479 = true := rfl
private def t476 : ShortTree := SN (some h477) t478 t479
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,F,T] t476 = true := checkShortTree_node_of h477_ok t478_ok t479_ok
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,F] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t480 : ShortTree := (PL 0 0)
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F,T] t480 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t480
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_134 0 T [F] t471 = true := checkShortTree_node_of h472_ok t473_ok t480_ok
private def t481 : ShortTree := (PL 0 0)
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_134 0 T [T] t481 = true := rfl
private def t470 : ShortTree := SN none t471 t481
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_134 0 T [] t470 = true := checkShortTree_node_of rfl t471_ok t481_ok
private theorem st_134_ok : ∃ st mv, certSigmaS1Tbl.get 134 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_134) (mv := MF 0 T (LS (SW 457 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t470) rfl (checkSigmaMove_freeze_of rfl rfl t470_ok)

private def st_135 : SState := (SS [(SF [0] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F] [T,F,T,T,F])] 0)
private def h484 : HereWit := (HS (SW 184 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_135 0 [F] h484 = true := rfl
private def h486 : HereWit := (DF 0)
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_135 0 [F,F] h486 = true := rfl
private def t487 : ShortTree := PF
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_135 0 F [F,F,F] t487 = true := rfl
private def h489 : HereWit := (DF 0)
private theorem h489_ok : checkHereWit certSigmaS1Tbl st_135 0 [T,F,F] h489 = true := rfl
private def t490 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 367 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_135 0 F [F,T,F,F] t490 = true := rfl
private def t491 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_135 0 F [T,T,F,F] t491 = true := rfl
private def t488 : ShortTree := SN (some h489) t490 t491
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_135 0 F [T,F,F] t488 = true := checkShortTree_node_of h489_ok t490_ok t491_ok
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_135 0 F [F,F] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t492 : ShortTree := (PR 0 0)
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_135 0 F [T,F] t492 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t492
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_135 0 F [F] t483 = true := checkShortTree_node_of h484_ok t485_ok t492_ok
private def t493 : ShortTree := (PR 0 0)
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_135 0 F [T] t493 = true := rfl
private def t482 : ShortTree := SN none t483 t493
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_135 0 F [] t482 = true := checkShortTree_node_of rfl t483_ok t493_ok
private theorem st_135_ok : ∃ st mv, certSigmaS1Tbl.get 135 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_135) (mv := MF 0 F (LS (SW 458 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t482) rfl (checkSigmaMove_freeze_of rfl rfl t482_ok)

private def st_136 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F])] 0)
private def h496 : HereWit := (DF 0)
private theorem h496_ok : checkHereWit certSigmaS1Tbl st_136 0 [F] h496 = true := rfl
private def h498 : HereWit := (DF 0)
private theorem h498_ok : checkHereWit certSigmaS1Tbl st_136 0 [F,F] h498 = true := rfl
private def t499 : ShortTree := PF
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_136 0 F [F,F,F] t499 = true := rfl
private def h501 : HereWit := (DF 0)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_136 0 [T,F,F] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 460 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_136 0 F [F,T,F,F] t502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_136 0 F [T,T,F,F] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_136 0 F [T,F,F] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_136 0 F [F,F] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t504 : ShortTree := (PR 0 0)
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_136 0 F [T,F] t504 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t504
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_136 0 F [F] t495 = true := checkShortTree_node_of h496_ok t497_ok t504_ok
private def t505 : ShortTree := (PR 0 0)
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_136 0 F [T] t505 = true := rfl
private def t494 : ShortTree := SN none t495 t505
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_136 0 F [] t494 = true := checkShortTree_node_of rfl t495_ok t505_ok
private theorem st_136_ok : ∃ st mv, certSigmaS1Tbl.get 136 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_136) (mv := MF 0 F (LS (SW 459 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t494) rfl (checkSigmaMove_freeze_of rfl rfl t494_ok)

private def st_137 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T])] 0)
private def h508 : HereWit := (DF 0)
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_137 0 [F] h508 = true := rfl
private def h510 : HereWit := (DF 0)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_137 0 [F,F] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_137 0 F [F,F,F] t511 = true := rfl
private def h513 : HereWit := (DF 0)
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_137 0 [T,F,F] h513 = true := rfl
private def t514 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 414 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 396 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) PF) PF))) PF)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_137 0 F [F,T,F,F] t514 = true := rfl
private def t515 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 423 1 2 0 0 [0,2,3,4,5,1,6])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_137 0 F [T,T,F,F] t515 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_137 0 F [T,F,F] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_137 0 F [F,F] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t516 : ShortTree := (PR 0 0)
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_137 0 F [T,F] t516 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t516
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_137 0 F [F] t507 = true := checkShortTree_node_of h508_ok t509_ok t516_ok
private def t517 : ShortTree := (PR 0 0)
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_137 0 F [T] t517 = true := rfl
private def t506 : ShortTree := SN none t507 t517
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_137 0 F [] t506 = true := checkShortTree_node_of rfl t507_ok t517_ok
private theorem st_137_ok : ∃ st mv, certSigmaS1Tbl.get 137 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_137) (mv := MF 0 F (LS (SW 461 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t506) rfl (checkSigmaMove_freeze_of rfl rfl t506_ok)

private def st_138 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F])] 0)
private def t518 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 463 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_138 0 T [] t518 = true := rfl
private theorem st_138_ok : ∃ st mv, certSigmaS1Tbl.get 138 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_138) (mv := MF 0 T (LS (SW 462 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_139 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T])] 0)
private def t519 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 451 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_139 0 T [] t519 = true := rfl
private theorem st_139_ok : ∃ st mv, certSigmaS1Tbl.get 139 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_139) (mv := MF 0 T (LS (SW 464 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t519) rfl (checkSigmaMove_freeze_of rfl rfl t519_ok)

private def st_140 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T])] 0)
private def t520 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 279 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_140 0 T [] t520 = true := rfl
private theorem st_140_ok : ∃ st mv, certSigmaS1Tbl.get 140 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_140) (mv := MF 0 T (LS (SW 465 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t520) rfl (checkSigmaMove_freeze_of rfl rfl t520_ok)

private def st_141 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t521 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 368 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_141 0 F [] t521 = true := rfl
private theorem st_141_ok : ∃ st mv, certSigmaS1Tbl.get 141 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_141) (mv := MF 0 F (LS (SW 466 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t521) rfl (checkSigmaMove_freeze_of rfl rfl t521_ok)

private def st_142 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t522 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 468 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0))
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_142 0 F [] t522 = true := rfl
private theorem st_142_ok : ∃ st mv, certSigmaS1Tbl.get 142 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_142) (mv := MF 0 F (LS (SW 467 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def st_143 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T])] 0)
private def h525 : HereWit := (DF 0)
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_143 0 [F] h525 = true := rfl
private def h527 : HereWit := (DF 0)
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_143 0 [F,F] h527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,F] t528 = true := rfl
private def h530 : HereWit := (DF 0)
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_143 0 [F,F,T] h530 = true := rfl
private def h532 : HereWit := (DF 0)
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_143 0 [F,F,T,F] h532 = true := rfl
private def t533 : ShortTree := (SN (some (HS (SW 215 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 228 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,T,F,F] t533 = true := rfl
private def t534 : ShortTree := (PL 0 0)
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,T,F,T] t534 = true := rfl
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,T,F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t535 : ShortTree := (PL 0 0)
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,T,T] t535 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t535
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F,T] t529 = true := checkShortTree_node_of h530_ok t531_ok t535_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t536 : ShortTree := (PL 0 0)
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F,T] t536 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t536
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_143 0 T [F] t524 = true := checkShortTree_node_of h525_ok t526_ok t536_ok
private def t537 : ShortTree := (PL 0 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_143 0 T [T] t537 = true := rfl
private def t523 : ShortTree := SN none t524 t537
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_143 0 T [] t523 = true := checkShortTree_node_of rfl t524_ok t537_ok
private theorem st_143_ok : ∃ st mv, certSigmaS1Tbl.get 143 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_143) (mv := MF 0 T (LS (SW 469 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_144 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F] [T,F,T,T,F,F,T,T,F])] 0)
private def h540 : HereWit := (DF 0)
private theorem h540_ok : checkHereWit certSigmaS1Tbl st_144 0 [F] h540 = true := rfl
private def t541 : ShortTree := (PL 0 0)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,F] t541 = true := rfl
private def h543 : HereWit := (DF 0)
private theorem h543_ok : checkHereWit certSigmaS1Tbl st_144 0 [F,T] h543 = true := rfl
private def h545 : HereWit := (DF 0)
private theorem h545_ok : checkHereWit certSigmaS1Tbl st_144 0 [F,T,F] h545 = true := rfl
private def h547 : HereWit := (HS (SW 303 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_144 0 [F,T,F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,F,F] t548 = true := rfl
private def h550 : HereWit := (DF 0)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_144 0 [F,T,F,F,T] h550 = true := rfl
private def t551 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 314 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,F,T,F] t551 = true := rfl
private def t552 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,F,T,T] t552 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,F,T] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t553 : ShortTree := (PL 0 0)
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F,T] t553 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t553
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t553_ok
private def t554 : ShortTree := (PL 0 0)
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T,T] t554 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t554
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F,T] t542 = true := checkShortTree_node_of h543_ok t544_ok t554_ok
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_144 0 T [F] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t555 : ShortTree := (PL 0 0)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_144 0 T [T] t555 = true := rfl
private def t538 : ShortTree := SN none t539 t555
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_144 0 T [] t538 = true := checkShortTree_node_of rfl t539_ok t555_ok
private theorem st_144_ok : ∃ st mv, certSigmaS1Tbl.get 144 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_144) (mv := MF 0 T (LS (SW 470 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t538) rfl (checkSigmaMove_freeze_of rfl rfl t538_ok)

private def st_145 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F])] 0)
private def t557 : ShortTree := (PL 0 0)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_145 0 T [F] t557 = true := rfl
private def h559 : HereWit := (DF 0)
private theorem h559_ok : checkHereWit certSigmaS1Tbl st_145 0 [T] h559 = true := rfl
private def h561 : HereWit := (DF 0)
private theorem h561_ok : checkHereWit certSigmaS1Tbl st_145 0 [T,F] h561 = true := rfl
private def h563 : HereWit := (HS (SW 408 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h563_ok : checkHereWit certSigmaS1Tbl st_145 0 [T,F,F] h563 = true := rfl
private def t564 : ShortTree := PF
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,F,F] t564 = true := rfl
private def h566 : HereWit := (DF 0)
private theorem h566_ok : checkHereWit certSigmaS1Tbl st_145 0 [T,F,F,T] h566 = true := rfl
private def t567 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 434 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,F,T,F] t567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,F,T,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t569 : ShortTree := (PL 0 0)
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F,T] t569 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t569
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,F] t560 = true := checkShortTree_node_of h561_ok t562_ok t569_ok
private def t570 : ShortTree := (PL 0 0)
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T,T] t570 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t570
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_145 0 T [T] t558 = true := checkShortTree_node_of h559_ok t560_ok t570_ok
private def t556 : ShortTree := SN none t557 t558
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_145 0 T [] t556 = true := checkShortTree_node_of rfl t557_ok t558_ok
private theorem st_145_ok : ∃ st mv, certSigmaS1Tbl.get 145 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_145) (mv := MF 0 T (LS (SW 471 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t556) rfl (checkSigmaMove_freeze_of rfl rfl t556_ok)

private def st_146 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h573 : HereWit := (DF 0)
private theorem h573_ok : checkHereWit certSigmaS1Tbl st_146 0 [F] h573 = true := rfl
private def h575 : HereWit := (HS (SW 196 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h575_ok : checkHereWit certSigmaS1Tbl st_146 0 [F,F] h575 = true := rfl
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_146 0 F [F,F,F] t576 = true := rfl
private def h578 : HereWit := (DF 0)
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_146 0 [T,F,F] h578 = true := rfl
private def t579 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_146 0 F [F,T,F,F] t579 = true := rfl
private def t580 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 247 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_146 0 F [T,T,F,F] t580 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_146 0 F [T,F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t574 : ShortTree := SN (some h575) t576 t577
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_146 0 F [F,F] t574 = true := checkShortTree_node_of h575_ok t576_ok t577_ok
private def t581 : ShortTree := (PR 0 0)
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_146 0 F [T,F] t581 = true := rfl
private def t572 : ShortTree := SN (some h573) t574 t581
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_146 0 F [F] t572 = true := checkShortTree_node_of h573_ok t574_ok t581_ok
private def t582 : ShortTree := (PR 0 0)
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_146 0 F [T] t582 = true := rfl
private def t571 : ShortTree := SN none t572 t582
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_146 0 F [] t571 = true := checkShortTree_node_of rfl t572_ok t582_ok
private theorem st_146_ok : ∃ st mv, certSigmaS1Tbl.get 146 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_146) (mv := MF 0 F (LS (SW 472 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def st_147 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def h585 : HereWit := (HS (SW 180 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h585_ok : checkHereWit certSigmaS1Tbl st_147 0 [F] h585 = true := rfl
private def h587 : HereWit := (DF 0)
private theorem h587_ok : checkHereWit certSigmaS1Tbl st_147 0 [F,F] h587 = true := rfl
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_147 0 F [F,F,F] t588 = true := rfl
private def h590 : HereWit := (DF 0)
private theorem h590_ok : checkHereWit certSigmaS1Tbl st_147 0 [T,F,F] h590 = true := rfl
private def t591 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_147 0 F [F,T,F,F] t591 = true := rfl
private def t592 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 335 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_147 0 F [T,T,F,F] t592 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t592
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_147 0 F [T,F,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t592_ok
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_147 0 F [F,F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t593 : ShortTree := (PR 0 0)
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_147 0 F [T,F] t593 = true := rfl
private def t584 : ShortTree := SN (some h585) t586 t593
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_147 0 F [F] t584 = true := checkShortTree_node_of h585_ok t586_ok t593_ok
private def t594 : ShortTree := (PR 0 0)
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_147 0 F [T] t594 = true := rfl
private def t583 : ShortTree := SN none t584 t594
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_147 0 F [] t583 = true := checkShortTree_node_of rfl t584_ok t594_ok
private theorem st_147_ok : ∃ st mv, certSigmaS1Tbl.get 147 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_147) (mv := MF 0 F (LS (SW 473 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t583) rfl (checkSigmaMove_freeze_of rfl rfl t583_ok)

private def st_148 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T] [T,T])] 0)
private def h597 : HereWit := (DF 0)
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_148 0 [F] h597 = true := rfl
private def h599 : HereWit := (HS (SW 197 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_148 0 [F,F] h599 = true := rfl
private def t600 : ShortTree := PF
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,F] t600 = true := rfl
private def h602 : HereWit := (DF 0)
private theorem h602_ok : checkHereWit certSigmaS1Tbl st_148 0 [F,F,T] h602 = true := rfl
private def h604 : HereWit := (HS (SW 210 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_148 0 [F,F,T,F] h604 = true := rfl
private def t605 : ShortTree := (SN (some (HS (SW 214 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,T,F,F] t605 = true := rfl
private def t606 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,T,F,T] t606 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,T,F] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t607 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,T,T] t607 = true := rfl
private def t601 : ShortTree := SN (some h602) t603 t607
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F,T] t601 = true := checkShortTree_node_of h602_ok t603_ok t607_ok
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t608 : ShortTree := (PL 0 0)
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F,T] t608 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t608
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_148 0 T [F] t596 = true := checkShortTree_node_of h597_ok t598_ok t608_ok
private def t609 : ShortTree := (PL 0 0)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_148 0 T [T] t609 = true := rfl
private def t595 : ShortTree := SN none t596 t609
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_148 0 T [] t595 = true := checkShortTree_node_of rfl t596_ok t609_ok
private theorem st_148_ok : ∃ st mv, certSigmaS1Tbl.get 148 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_148) (mv := MF 0 T (LS (SW 474 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t595) rfl (checkSigmaMove_freeze_of rfl rfl t595_ok)

private def st_149 : SState := (SS [(SF [0] [] [T,T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F] [T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F] [T,T,F])] 0)
private def h612 : HereWit := (HS (SW 181 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h612_ok : checkHereWit certSigmaS1Tbl st_149 0 [F] h612 = true := rfl
private def t613 : ShortTree := (PL 0 0)
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,F] t613 = true := rfl
private def h615 : HereWit := (DF 0)
private theorem h615_ok : checkHereWit certSigmaS1Tbl st_149 0 [F,T] h615 = true := rfl
private def h617 : HereWit := (HS (SW 298 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_149 0 [F,T,F] h617 = true := rfl
private def h619 : HereWit := (HS (SW 302 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h619_ok : checkHereWit certSigmaS1Tbl st_149 0 [F,T,F,F] h619 = true := rfl
private def t620 : ShortTree := PF
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,F,F,F] t620 = true := rfl
private def t621 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 1)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,F,F,T] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,F,F] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def t622 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,F,T] t622 = true := rfl
private def t616 : ShortTree := SN (some h617) t618 t622
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,F] t616 = true := checkShortTree_node_of h617_ok t618_ok t622_ok
private def t623 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T,T] t623 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t623
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F,T] t614 = true := checkShortTree_node_of h615_ok t616_ok t623_ok
private def t611 : ShortTree := SN (some h612) t613 t614
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_149 0 T [F] t611 = true := checkShortTree_node_of h612_ok t613_ok t614_ok
private def t624 : ShortTree := (PL 0 0)
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_149 0 T [T] t624 = true := rfl
private def t610 : ShortTree := SN none t611 t624
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_149 0 T [] t610 = true := checkShortTree_node_of rfl t611_ok t624_ok
private theorem st_149_ok : ∃ st mv, certSigmaS1Tbl.get 149 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_149) (mv := MF 0 T (LS (SW 475 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t610) rfl (checkSigmaMove_freeze_of rfl rfl t610_ok)

private def st_150 : SState := (SS [(SF [0] [] [T,T,F,F] [T,T,F,F]),(SF [0,0] [[T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F] [T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F] [T,T,F,F])] 0)
private def h627 : HereWit := (DF 0)
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_150 0 [F] h627 = true := rfl
private def h629 : HereWit := (DF 0)
private theorem h629_ok : checkHereWit certSigmaS1Tbl st_150 0 [F,F] h629 = true := rfl
private def t630 : ShortTree := PF
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F,F,F] t630 = true := rfl
private def h632 : HereWit := (HS (SW 409 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_150 0 [T,F,F] h632 = true := rfl
private def t633 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F,T,F,F] t633 = true := rfl
private def t634 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 435 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T,T,F,F] t634 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t634
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T,F,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t634_ok
private def t628 : ShortTree := SN (some h629) t630 t631
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F,F] t628 = true := checkShortTree_node_of h629_ok t630_ok t631_ok
private def h636 : HereWit := (HS (SW 402 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h636_ok : checkHereWit certSigmaS1Tbl st_150 0 [T,F] h636 = true := rfl
private def h638 : HereWit := (DF 0)
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_150 0 [F,T,F] h638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F,F,T,F] t639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T,F,T,F] t640 = true := rfl
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F,T,F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t641 : ShortTree := (PR 0 0)
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T,T,F] t641 = true := rfl
private def t635 : ShortTree := SN (some h636) t637 t641
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T,F] t635 = true := checkShortTree_node_of h636_ok t637_ok t641_ok
private def t626 : ShortTree := SN (some h627) t628 t635
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_150 0 F [F] t626 = true := checkShortTree_node_of h627_ok t628_ok t635_ok
private def t642 : ShortTree := (PR 0 0)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_150 0 F [T] t642 = true := rfl
private def t625 : ShortTree := SN none t626 t642
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_150 0 F [] t625 = true := checkShortTree_node_of rfl t626_ok t642_ok
private theorem st_150_ok : ∃ st mv, certSigmaS1Tbl.get 150 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_150) (mv := MF 0 F (LS (SW 476 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t625) rfl (checkSigmaMove_freeze_of rfl rfl t625_ok)

private def st_151 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F,T])] 0)
private def h645 : HereWit := (HS (SW 188 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h645_ok : checkHereWit certSigmaS1Tbl st_151 0 [F] h645 = true := rfl
private def h647 : HereWit := (HS (SW 195 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h647_ok : checkHereWit certSigmaS1Tbl st_151 0 [F,F] h647 = true := rfl
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F,F,F] t648 = true := rfl
private def h650 : HereWit := (DF 0)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_151 0 [T,F,F] h650 = true := rfl
private def t651 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F,T,F,F] t651 = true := rfl
private def t652 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 248 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T,T,F,F] t652 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T,F,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def h654 : HereWit := (DF 0)
private theorem h654_ok : checkHereWit certSigmaS1Tbl st_151 0 [T,F] h654 = true := rfl
private def h656 : HereWit := (DF 0)
private theorem h656_ok : checkHereWit certSigmaS1Tbl st_151 0 [F,T,F] h656 = true := rfl
private def t657 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF)))
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F,F,T,F] t657 = true := rfl
private def t658 : ShortTree := PF
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T,F,T,F] t658 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F,T,F] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t659 : ShortTree := (PR 0 0)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T,T,F] t659 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t659
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T,F] t653 = true := checkShortTree_node_of h654_ok t655_ok t659_ok
private def t644 : ShortTree := SN (some h645) t646 t653
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_151 0 F [F] t644 = true := checkShortTree_node_of h645_ok t646_ok t653_ok
private def t660 : ShortTree := (PR 0 0)
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_151 0 F [T] t660 = true := rfl
private def t643 : ShortTree := SN none t644 t660
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_151 0 F [] t643 = true := checkShortTree_node_of rfl t644_ok t660_ok
private theorem st_151_ok : ∃ st mv, certSigmaS1Tbl.get 151 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_151) (mv := MF 0 F (LS (SW 477 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t643) rfl (checkSigmaMove_freeze_of rfl rfl t643_ok)

private def st_152 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F])] 0)
private def h663 : HereWit := (HS (SW 179 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_152 0 [F] h663 = true := rfl
private def h665 : HereWit := (DF 0)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_152 0 [F,F] h665 = true := rfl
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_152 0 F [F,F,F] t666 = true := rfl
private def h668 : HereWit := (DF 0)
private theorem h668_ok : checkHereWit certSigmaS1Tbl st_152 0 [T,F,F] h668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_152 0 F [F,T,F,F] t669 = true := rfl
private def t670 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 334 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_152 0 F [T,T,F,F] t670 = true := rfl
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_152 0 F [T,F,F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_152 0 F [F,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t671 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_152 0 F [T,F] t671 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t671
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_152 0 F [F] t662 = true := checkShortTree_node_of h663_ok t664_ok t671_ok
private def t672 : ShortTree := (PR 0 0)
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_152 0 F [T] t672 = true := rfl
private def t661 : ShortTree := SN none t662 t672
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_152 0 F [] t661 = true := checkShortTree_node_of rfl t662_ok t672_ok
private theorem st_152_ok : ∃ st mv, certSigmaS1Tbl.get 152 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_152) (mv := MF 0 F (LS (SW 478 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t661) rfl (checkSigmaMove_freeze_of rfl rfl t661_ok)

private def st_153 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 0)
private def h675 : HereWit := (DF 0)
private theorem h675_ok : checkHereWit certSigmaS1Tbl st_153 0 [F] h675 = true := rfl
private def h677 : HereWit := (DF 0)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_153 0 [F,F] h677 = true := rfl
private def t678 : ShortTree := PF
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_153 0 F [F,F,F] t678 = true := rfl
private def h680 : HereWit := (DF 0)
private theorem h680_ok : checkHereWit certSigmaS1Tbl st_153 0 [T,F,F] h680 = true := rfl
private def t681 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_153 0 F [F,T,F,F] t681 = true := rfl
private def t682 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 460 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 468 1 2 0 0 [0,2,3,4,5,1,6])))) PF))) PF) PF)) PF)
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_153 0 F [T,T,F,F] t682 = true := rfl
private def t679 : ShortTree := SN (some h680) t681 t682
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_153 0 F [T,F,F] t679 = true := checkShortTree_node_of h680_ok t681_ok t682_ok
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_153 0 F [F,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t683 : ShortTree := (PR 0 0)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_153 0 F [T,F] t683 = true := rfl
private def t674 : ShortTree := SN (some h675) t676 t683
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_153 0 F [F] t674 = true := checkShortTree_node_of h675_ok t676_ok t683_ok
private def t684 : ShortTree := (PR 0 0)
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_153 0 F [T] t684 = true := rfl
private def t673 : ShortTree := SN none t674 t684
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_153 0 F [] t673 = true := checkShortTree_node_of rfl t674_ok t684_ok
private theorem st_153_ok : ∃ st mv, certSigmaS1Tbl.get 153 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_153) (mv := MF 0 F (LS (SW 479 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t673) rfl (checkSigmaMove_freeze_of rfl rfl t673_ok)

private def st_154 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 0)
private def h687 : HereWit := (DF 0)
private theorem h687_ok : checkHereWit certSigmaS1Tbl st_154 0 [F] h687 = true := rfl
private def h689 : HereWit := (DF 0)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_154 0 [F,F] h689 = true := rfl
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_154 0 F [F,F,F] t690 = true := rfl
private def h692 : HereWit := (DF 0)
private theorem h692_ok : checkHereWit certSigmaS1Tbl st_154 0 [T,F,F] h692 = true := rfl
private def t693 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_154 0 F [F,T,F,F] t693 = true := rfl
private def t694 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 361 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (HS (SW 384 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_154 0 F [T,T,F,F] t694 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t694
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_154 0 F [T,F,F] t691 = true := checkShortTree_node_of h692_ok t693_ok t694_ok
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_154 0 F [F,F] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t695 : ShortTree := (PR 0 0)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_154 0 F [T,F] t695 = true := rfl
private def t686 : ShortTree := SN (some h687) t688 t695
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_154 0 F [F] t686 = true := checkShortTree_node_of h687_ok t688_ok t695_ok
private def t696 : ShortTree := (PR 0 0)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_154 0 F [T] t696 = true := rfl
private def t685 : ShortTree := SN none t686 t696
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_154 0 F [] t685 = true := checkShortTree_node_of rfl t686_ok t696_ok
private theorem st_154_ok : ∃ st mv, certSigmaS1Tbl.get 154 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_154) (mv := MF 0 F (LS (SW 480 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t685) rfl (checkSigmaMove_freeze_of rfl rfl t685_ok)

private def st_155 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F] [T,T,F,F,T,F,F,T,F])] 0)
private def t698 : ShortTree := (PL 0 0)
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_155 0 T [F] t698 = true := rfl
private def h700 : HereWit := (DF 0)
private theorem h700_ok : checkHereWit certSigmaS1Tbl st_155 0 [T] h700 = true := rfl
private def t701 : ShortTree := (PL 0 0)
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,F] t701 = true := rfl
private def h703 : HereWit := (DF 0)
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_155 0 [T,T] h703 = true := rfl
private def h705 : HereWit := (DF 0)
private theorem h705_ok : checkHereWit certSigmaS1Tbl st_155 0 [T,T,F] h705 = true := rfl
private def h707 : HereWit := (DF 0)
private theorem h707_ok : checkHereWit certSigmaS1Tbl st_155 0 [T,T,F,F] h707 = true := rfl
private def t708 : ShortTree := PF
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,F,F,F] t708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 482 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,F,F,T] t709 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t709
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,F,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t709_ok
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,F,T] t710 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t710
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,F] t704 = true := checkShortTree_node_of h705_ok t706_ok t710_ok
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T,T] t711 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t711
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T,T] t702 = true := checkShortTree_node_of h703_ok t704_ok t711_ok
private def t699 : ShortTree := SN (some h700) t701 t702
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_155 0 T [T] t699 = true := checkShortTree_node_of h700_ok t701_ok t702_ok
private def t697 : ShortTree := SN none t698 t699
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_155 0 T [] t697 = true := checkShortTree_node_of rfl t698_ok t699_ok
private theorem st_155_ok : ∃ st mv, certSigmaS1Tbl.get 155 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_155) (mv := MF 0 T (LS (SW 481 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t697) rfl (checkSigmaMove_freeze_of rfl rfl t697_ok)

private def st_156 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T])] 0)
private def t713 : ShortTree := (PL 0 0)
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_156 0 T [F] t713 = true := rfl
private def h715 : HereWit := (DF 0)
private theorem h715_ok : checkHereWit certSigmaS1Tbl st_156 0 [T] h715 = true := rfl
private def h717 : HereWit := (DF 0)
private theorem h717_ok : checkHereWit certSigmaS1Tbl st_156 0 [T,F] h717 = true := rfl
private def h719 : HereWit := (DF 0)
private theorem h719_ok : checkHereWit certSigmaS1Tbl st_156 0 [T,F,F] h719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,F,F] t720 = true := rfl
private def h722 : HereWit := (DF 0)
private theorem h722_ok : checkHereWit certSigmaS1Tbl st_156 0 [T,F,F,T] h722 = true := rfl
private def t723 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 436 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,F,T,F] t723 = true := rfl
private def t724 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,F,T,T] t724 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,F,T] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,F] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t725 : ShortTree := (PL 0 0)
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F,T] t725 = true := rfl
private def t716 : ShortTree := SN (some h717) t718 t725
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,F] t716 = true := checkShortTree_node_of h717_ok t718_ok t725_ok
private def t726 : ShortTree := (PL 0 0)
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T,T] t726 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t726
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_156 0 T [T] t714 = true := checkShortTree_node_of h715_ok t716_ok t726_ok
private def t712 : ShortTree := SN none t713 t714
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_156 0 T [] t712 = true := checkShortTree_node_of rfl t713_ok t714_ok
private theorem st_156_ok : ∃ st mv, certSigmaS1Tbl.get 156 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_156) (mv := MF 0 T (LS (SW 483 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t712) rfl (checkSigmaMove_freeze_of rfl rfl t712_ok)

private def st_157 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h729 : HereWit := (DF 0)
private theorem h729_ok : checkHereWit certSigmaS1Tbl st_157 0 [F] h729 = true := rfl
private def h731 : HereWit := (DF 0)
private theorem h731_ok : checkHereWit certSigmaS1Tbl st_157 0 [F,F] h731 = true := rfl
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,F,F] t732 = true := rfl
private def h734 : HereWit := (DF 0)
private theorem h734_ok : checkHereWit certSigmaS1Tbl st_157 0 [F,F,T] h734 = true := rfl
private def t735 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 249 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,F,T,F] t735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,F,T,T] t736 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t736
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t736_ok
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t737 : ShortTree := (PL 0 0)
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F,T] t737 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t737
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_157 0 T [F] t728 = true := checkShortTree_node_of h729_ok t730_ok t737_ok
private def t738 : ShortTree := (PL 0 0)
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_157 0 T [T] t738 = true := rfl
private def t727 : ShortTree := SN none t728 t738
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_157 0 T [] t727 = true := checkShortTree_node_of rfl t728_ok t738_ok
private theorem st_157_ok : ∃ st mv, certSigmaS1Tbl.get 157 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_157) (mv := MF 0 T (LS (SW 484 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t727) rfl (checkSigmaMove_freeze_of rfl rfl t727_ok)

private def st_158 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h741 : HereWit := (DF 0)
private theorem h741_ok : checkHereWit certSigmaS1Tbl st_158 0 [F] h741 = true := rfl
private def h743 : HereWit := (DF 0)
private theorem h743_ok : checkHereWit certSigmaS1Tbl st_158 0 [F,F] h743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_158 0 F [F,F,F] t744 = true := rfl
private def h746 : HereWit := (DF 0)
private theorem h746_ok : checkHereWit certSigmaS1Tbl st_158 0 [T,F,F] h746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_158 0 F [F,T,F,F] t747 = true := rfl
private def t748 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 336 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) PF) PF)) PF)
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_158 0 F [T,T,F,F] t748 = true := rfl
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_158 0 F [T,F,F] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t742 : ShortTree := SN (some h743) t744 t745
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_158 0 F [F,F] t742 = true := checkShortTree_node_of h743_ok t744_ok t745_ok
private def t749 : ShortTree := (PR 0 0)
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_158 0 F [T,F] t749 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t749
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_158 0 F [F] t740 = true := checkShortTree_node_of h741_ok t742_ok t749_ok
private def t750 : ShortTree := (PR 0 0)
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_158 0 F [T] t750 = true := rfl
private def t739 : ShortTree := SN none t740 t750
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_158 0 F [] t739 = true := checkShortTree_node_of rfl t740_ok t750_ok
private theorem st_158_ok : ∃ st mv, certSigmaS1Tbl.get 158 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_158) (mv := MF 0 F (LS (SW 485 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t739) rfl (checkSigmaMove_freeze_of rfl rfl t739_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 486 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 159 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 487 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 160 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 488 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 161 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 489 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 162 sl9 = true := rfl

private def st_163 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T])] 0)
private def t751 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 454 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_163 0 T [] t751 = true := rfl
private theorem st_163_ok : ∃ st mv, certSigmaS1Tbl.get 163 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_163) (mv := MF 0 T (LS (SW 490 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t751) rfl (checkSigmaMove_freeze_of rfl rfl t751_ok)

private def st_164 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T])] 0)
private def t752 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 284 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_164 0 F [] t752 = true := rfl
private theorem st_164_ok : ∃ st mv, certSigmaS1Tbl.get 164 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_164) (mv := MF 0 F (LS (SW 491 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t752) rfl (checkSigmaMove_freeze_of rfl rfl t752_ok)

private def st_165 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F])] 0)
private def t753 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 372 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_165 0 F [] t753 = true := rfl
private theorem st_165_ok : ∃ st mv, certSigmaS1Tbl.get 165 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_165) (mv := MF 0 F (LS (SW 492 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t753) rfl (checkSigmaMove_freeze_of rfl rfl t753_ok)

private def st_166 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F])] 0)
private def t754 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 482 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_166 0 F [] t754 = true := rfl
private theorem st_166_ok : ∃ st mv, certSigmaS1Tbl.get 166 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_166) (mv := MF 0 F (LS (SW 493 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t754) rfl (checkSigmaMove_freeze_of rfl rfl t754_ok)

private def st_167 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t755 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 417 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_167 0 F [] t755 = true := rfl
private theorem st_167_ok : ∃ st mv, certSigmaS1Tbl.get 167 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_167) (mv := MF 0 F (LS (SW 494 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t755) rfl (checkSigmaMove_freeze_of rfl rfl t755_ok)

private def st_168 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T])] 0)
private def t756 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 220 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (PR 0 0))) PF) (PR 0 0))) (PR 0 0))
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_168 0 F [] t756 = true := rfl
private theorem st_168_ok : ∃ st mv, certSigmaS1Tbl.get 168 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_168) (mv := MF 0 F (LS (SW 495 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t756) rfl (checkSigmaMove_freeze_of rfl rfl t756_ok)

private def st_169 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T,T])] 0)
private def h759 : HereWit := (DF 0)
private theorem h759_ok : checkHereWit certSigmaS1Tbl st_169 0 [F] h759 = true := rfl
private def h761 : HereWit := (DF 0)
private theorem h761_ok : checkHereWit certSigmaS1Tbl st_169 0 [F,F] h761 = true := rfl
private def t762 : ShortTree := PF
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_169 0 T [F,F,F] t762 = true := rfl
private def t763 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_169 0 T [F,F,T] t763 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_169 0 T [F,F] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def t764 : ShortTree := (PL 0 0)
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_169 0 T [F,T] t764 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t764
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_169 0 T [F] t758 = true := checkShortTree_node_of h759_ok t760_ok t764_ok
private def t765 : ShortTree := (PL 0 0)
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_169 0 T [T] t765 = true := rfl
private def t757 : ShortTree := SN none t758 t765
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_169 0 T [] t757 = true := checkShortTree_node_of rfl t758_ok t765_ok
private theorem st_169_ok : ∃ st mv, certSigmaS1Tbl.get 169 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_169) (mv := MF 0 T (LS (SW 496 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t757) rfl (checkSigmaMove_freeze_of rfl rfl t757_ok)

private def st_170 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [0,0] [[T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F] [T,T,F,F,T,T,F])] 0)
private def h768 : HereWit := (DF 0)
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_170 0 [F] h768 = true := rfl
private def t769 : ShortTree := (PL 0 0)
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,F] t769 = true := rfl
private def h771 : HereWit := (DF 0)
private theorem h771_ok : checkHereWit certSigmaS1Tbl st_170 0 [F,T] h771 = true := rfl
private def h773 : HereWit := (DF 0)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_170 0 [F,T,F] h773 = true := rfl
private def h775 : HereWit := (DF 0)
private theorem h775_ok : checkHereWit certSigmaS1Tbl st_170 0 [F,T,F,F] h775 = true := rfl
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,F,F] t776 = true := rfl
private def h778 : HereWit := (DF 0)
private theorem h778_ok : checkHereWit certSigmaS1Tbl st_170 0 [F,T,F,F,T] h778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 318 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)))) PF) PF)))
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,F,T,F] t779 = true := rfl
private def t780 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,F,T,T] t780 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,F] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t781 : ShortTree := (PL 0 0)
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F,T] t781 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t781
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,F] t772 = true := checkShortTree_node_of h773_ok t774_ok t781_ok
private def t782 : ShortTree := (PL 0 0)
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T,T] t782 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t782
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F,T] t770 = true := checkShortTree_node_of h771_ok t772_ok t782_ok
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_170 0 T [F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t783 : ShortTree := (PL 0 0)
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_170 0 T [T] t783 = true := rfl
private def t766 : ShortTree := SN none t767 t783
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_170 0 T [] t766 = true := checkShortTree_node_of rfl t767_ok t783_ok
private theorem st_170_ok : ∃ st mv, certSigmaS1Tbl.get 170 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_170) (mv := MF 0 T (LS (SW 497 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t766) rfl (checkSigmaMove_freeze_of rfl rfl t766_ok)

private def st_171 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 0)
private def h786 : HereWit := (DF 0)
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_171 0 [F] h786 = true := rfl
private def t787 : ShortTree := (PR 0 0)
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F,F] t787 = true := rfl
private def h789 : HereWit := (DF 0)
private theorem h789_ok : checkHereWit certSigmaS1Tbl st_171 0 [T,F] h789 = true := rfl
private def h791 : HereWit := (DF 0)
private theorem h791_ok : checkHereWit certSigmaS1Tbl st_171 0 [F,T,F] h791 = true := rfl
private def h793 : HereWit := (DF 0)
private theorem h793_ok : checkHereWit certSigmaS1Tbl st_171 0 [F,F,T,F] h793 = true := rfl
private def t794 : ShortTree := PF
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F,F,F,T,F] t794 = true := rfl
private def h796 : HereWit := (HS (SW 412 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h796_ok : checkHereWit certSigmaS1Tbl st_171 0 [T,F,F,T,F] h796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F,T,F,F,T,F] t797 = true := rfl
private def t798 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 439 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) PF)) PF) PF)) PF)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T,T,F,F,T,F] t798 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t798
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T,F,F,T,F] t795 = true := checkShortTree_node_of h796_ok t797_ok t798_ok
private def t792 : ShortTree := SN (some h793) t794 t795
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F,F,T,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t795_ok
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T,F,T,F] t799 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t799
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F,T,F] t790 = true := checkShortTree_node_of h791_ok t792_ok t799_ok
private def t800 : ShortTree := (PR 0 0)
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T,T,F] t800 = true := rfl
private def t788 : ShortTree := SN (some h789) t790 t800
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T,F] t788 = true := checkShortTree_node_of h789_ok t790_ok t800_ok
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_171 0 F [F] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t801 : ShortTree := (PR 0 0)
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_171 0 F [T] t801 = true := rfl
private def t784 : ShortTree := SN none t785 t801
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_171 0 F [] t784 = true := checkShortTree_node_of rfl t785_ok t801_ok
private theorem st_171_ok : ∃ st mv, certSigmaS1Tbl.get 171 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_171) (mv := MF 0 F (LS (SW 498 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t784) rfl (checkSigmaMove_freeze_of rfl rfl t784_ok)

private def st_172 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T])] 0)
private def h804 : HereWit := (DF 0)
private theorem h804_ok : checkHereWit certSigmaS1Tbl st_172 0 [F] h804 = true := rfl
private def t805 : ShortTree := (PR 0 0)
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_172 0 F [F,F] t805 = true := rfl
private def h807 : HereWit := (DF 0)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_172 0 [T,F] h807 = true := rfl
private def h809 : HereWit := (DF 0)
private theorem h809_ok : checkHereWit certSigmaS1Tbl st_172 0 [F,T,F] h809 = true := rfl
private def h811 : HereWit := (HS (SW 209 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h811_ok : checkHereWit certSigmaS1Tbl st_172 0 [F,F,T,F] h811 = true := rfl
private def t812 : ShortTree := PF
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_172 0 F [F,F,F,T,F] t812 = true := rfl
private def t813 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 255 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_172 0 F [T,F,F,T,F] t813 = true := rfl
private def t810 : ShortTree := SN (some h811) t812 t813
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_172 0 F [F,F,T,F] t810 = true := checkShortTree_node_of h811_ok t812_ok t813_ok
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_172 0 F [T,F,T,F] t814 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t814
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_172 0 F [F,T,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t814_ok
private def t815 : ShortTree := (PR 0 0)
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_172 0 F [T,T,F] t815 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t815
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_172 0 F [T,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t815_ok
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_172 0 F [F] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t816 : ShortTree := (PR 0 0)
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_172 0 F [T] t816 = true := rfl
private def t802 : ShortTree := SN none t803 t816
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_172 0 F [] t802 = true := checkShortTree_node_of rfl t803_ok t816_ok
private theorem st_172_ok : ∃ st mv, certSigmaS1Tbl.get 172 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_172) (mv := MF 0 F (LS (SW 499 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t802) rfl (checkSigmaMove_freeze_of rfl rfl t802_ok)

private def st_173 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F])] 0)
private def h819 : HereWit := (DF 0)
private theorem h819_ok : checkHereWit certSigmaS1Tbl st_173 0 [F] h819 = true := rfl
private def t820 : ShortTree := (PR 0 0)
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_173 0 F [F,F] t820 = true := rfl
private def h822 : HereWit := (DF 0)
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_173 0 [T,F] h822 = true := rfl
private def h824 : HereWit := (HS (SW 297 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_173 0 [F,T,F] h824 = true := rfl
private def h826 : HereWit := (DF 0)
private theorem h826_ok : checkHereWit certSigmaS1Tbl st_173 0 [F,F,T,F] h826 = true := rfl
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_173 0 F [F,F,F,T,F] t827 = true := rfl
private def t828 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 342 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_173 0 F [T,F,F,T,F] t828 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t828
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_173 0 F [F,F,T,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t828_ok
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_173 0 F [T,F,T,F] t829 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t829
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_173 0 F [F,T,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t829_ok
private def t830 : ShortTree := (PR 0 0)
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_173 0 F [T,T,F] t830 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t830
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_173 0 F [T,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t830_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_173 0 F [F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t831 : ShortTree := (PR 0 0)
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_173 0 F [T] t831 = true := rfl
private def t817 : ShortTree := SN none t818 t831
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_173 0 F [] t817 = true := checkShortTree_node_of rfl t818_ok t831_ok
private theorem st_173_ok : ∃ st mv, certSigmaS1Tbl.get 173 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_173) (mv := MF 0 F (LS (SW 500 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t817) rfl (checkSigmaMove_freeze_of rfl rfl t817_ok)

private def st_174 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h834 : HereWit := (DF 0)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_174 0 [F] h834 = true := rfl
private def t835 : ShortTree := (PR 0 0)
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_174 0 F [F,F] t835 = true := rfl
private def h837 : HereWit := (HS (SW 403 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h837_ok : checkHereWit certSigmaS1Tbl st_174 0 [T,F] h837 = true := rfl
private def h839 : HereWit := (DF 0)
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_174 0 [F,T,F] h839 = true := rfl
private def h841 : HereWit := (DF 0)
private theorem h841_ok : checkHereWit certSigmaS1Tbl st_174 0 [F,F,T,F] h841 = true := rfl
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_174 0 F [F,F,F,T,F] t842 = true := rfl
private def t843 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 463 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_174 0 F [T,F,F,T,F] t843 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_174 0 F [F,F,T,F] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t844 : ShortTree := PF
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_174 0 F [T,F,T,F] t844 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t844
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_174 0 F [F,T,F] t838 = true := checkShortTree_node_of h839_ok t840_ok t844_ok
private def t845 : ShortTree := (PR 0 0)
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_174 0 F [T,T,F] t845 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t845
private theorem t836_ok : checkShortTree certSigmaS1Tbl st_174 0 F [T,F] t836 = true := checkShortTree_node_of h837_ok t838_ok t845_ok
private def t833 : ShortTree := SN (some h834) t835 t836
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_174 0 F [F] t833 = true := checkShortTree_node_of h834_ok t835_ok t836_ok
private def t846 : ShortTree := (PR 0 0)
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_174 0 F [T] t846 = true := rfl
private def t832 : ShortTree := SN none t833 t846
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_174 0 F [] t832 = true := checkShortTree_node_of rfl t833_ok t846_ok
private theorem st_174_ok : ∃ st mv, certSigmaS1Tbl.get 174 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_174) (mv := MF 0 F (LS (SW 501 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t832) rfl (checkSigmaMove_freeze_of rfl rfl t832_ok)

private def st_175 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h849 : HereWit := (HS (SW 187 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h849_ok : checkHereWit certSigmaS1Tbl st_175 0 [F] h849 = true := rfl
private def t850 : ShortTree := (PR 0 0)
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_175 0 F [F,F] t850 = true := rfl
private def h852 : HereWit := (DF 0)
private theorem h852_ok : checkHereWit certSigmaS1Tbl st_175 0 [T,F] h852 = true := rfl
private def h854 : HereWit := (DF 0)
private theorem h854_ok : checkHereWit certSigmaS1Tbl st_175 0 [F,T,F] h854 = true := rfl
private def h856 : HereWit := (DF 0)
private theorem h856_ok : checkHereWit certSigmaS1Tbl st_175 0 [F,F,T,F] h856 = true := rfl
private def t857 : ShortTree := PF
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_175 0 F [F,F,F,T,F] t857 = true := rfl
private def t858 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 365 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)) PF))
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_175 0 F [T,F,F,T,F] t858 = true := rfl
private def t855 : ShortTree := SN (some h856) t857 t858
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_175 0 F [F,F,T,F] t855 = true := checkShortTree_node_of h856_ok t857_ok t858_ok
private def t859 : ShortTree := PF
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_175 0 F [T,F,T,F] t859 = true := rfl
private def t853 : ShortTree := SN (some h854) t855 t859
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_175 0 F [F,T,F] t853 = true := checkShortTree_node_of h854_ok t855_ok t859_ok
private def t860 : ShortTree := (PR 0 0)
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_175 0 F [T,T,F] t860 = true := rfl
private def t851 : ShortTree := SN (some h852) t853 t860
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_175 0 F [T,F] t851 = true := checkShortTree_node_of h852_ok t853_ok t860_ok
private def t848 : ShortTree := SN (some h849) t850 t851
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_175 0 F [F] t848 = true := checkShortTree_node_of h849_ok t850_ok t851_ok
private def t861 : ShortTree := (PR 0 0)
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_175 0 F [T] t861 = true := rfl
private def t847 : ShortTree := SN none t848 t861
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_175 0 F [] t847 = true := checkShortTree_node_of rfl t848_ok t861_ok
private theorem st_175_ok : ∃ st mv, certSigmaS1Tbl.get 175 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_175) (mv := MF 0 F (LS (SW 502 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t847) rfl (checkSigmaMove_freeze_of rfl rfl t847_ok)

private def st_176 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] [])] 3)
private def h864 : HereWit := (HS (SW 2 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h864_ok : checkHereWit certSigmaS1Tbl st_176 2 [F] h864 = true := rfl
private def h866 : HereWit := (HS (SW 3 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h866_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F] h866 = true := rfl
private def t867 : ShortTree := PF
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,F] t867 = true := rfl
private def h869 : HereWit := (HS (SW 4 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h869_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T] h869 = true := rfl
private def h871 : HereWit := (HS (SW 5 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h871_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F] h871 = true := rfl
private def h873 : HereWit := (HS (SW 6 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h873_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F,F] h873 = true := rfl
private def t874 : ShortTree := PF
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,F,F] t874 = true := rfl
private def h876 : HereWit := (HS (SW 7 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h876_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F,F,T] h876 = true := rfl
private def t877 : ShortTree := (SN (some (HS (SW 8 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 9 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 10 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 11 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 12 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 13 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)))
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,F,T,F] t877 = true := rfl
private def t878 : ShortTree := (SN (some (HS (SW 14 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 15 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 16 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 17 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 18 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 19 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,F,T,T] t878 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t878
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,F,T] t875 = true := checkShortTree_node_of h876_ok t877_ok t878_ok
private def t872 : ShortTree := SN (some h873) t874 t875
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,F] t872 = true := checkShortTree_node_of h873_ok t874_ok t875_ok
private def h880 : HereWit := (HS (SW 20 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h880_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F,T] h880 = true := rfl
private def t881 : ShortTree := PF
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,F] t881 = true := rfl
private def h883 : HereWit := (HS (SW 21 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h883_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F,T,T] h883 = true := rfl
private def h885 : HereWit := (HS (SW 22 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h885_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,F,T,T,F] h885 = true := rfl
private def t886 : ShortTree := (SN (some (HS (SW 23 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 24 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 25 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 26 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 27 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) (SN (some (HS (SW 28 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 29 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 30 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)))
private theorem t886_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,T,F,F] t886 = true := rfl
private def t887 : ShortTree := PF
private theorem t887_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,T,F,T] t887 = true := rfl
private def t884 : ShortTree := SN (some h885) t886 t887
private theorem t884_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,T,F] t884 = true := checkShortTree_node_of h885_ok t886_ok t887_ok
private def t888 : ShortTree := PF
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,T,T] t888 = true := rfl
private def t882 : ShortTree := SN (some h883) t884 t888
private theorem t882_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T,T] t882 = true := checkShortTree_node_of h883_ok t884_ok t888_ok
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F,T] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t870 : ShortTree := SN (some h871) t872 t879
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,F] t870 = true := checkShortTree_node_of h871_ok t872_ok t879_ok
private def h890 : HereWit := (HS (SW 31 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h890_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,T] h890 = true := rfl
private def h892 : HereWit := (HS (SW 32 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h892_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,T,F] h892 = true := rfl
private def h894 : HereWit := (HS (SW 33 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h894_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,F,T,T,F,F] h894 = true := rfl
private def t895 : ShortTree := PF
private theorem t895_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,F,F,F] t895 = true := rfl
private def t896 : ShortTree := (SN (some (HS (SW 34 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 35 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 36 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 37 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 38 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 39 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) (SN (some (HS (SW 40 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 41 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF))) PF) PF)
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,F,F,T] t896 = true := rfl
private def t893 : ShortTree := SN (some h894) t895 t896
private theorem t893_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,F,F] t893 = true := checkShortTree_node_of h894_ok t895_ok t896_ok
private def t897 : ShortTree := PF
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,F,T] t897 = true := rfl
private def t891 : ShortTree := SN (some h892) t893 t897
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,F] t891 = true := checkShortTree_node_of h892_ok t893_ok t897_ok
private def t898 : ShortTree := PF
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T,T] t898 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t898
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T,T] t889 = true := checkShortTree_node_of h890_ok t891_ok t898_ok
private def t868 : ShortTree := SN (some h869) t870 t889
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F,T] t868 = true := checkShortTree_node_of h869_ok t870_ok t889_ok
private def t865 : ShortTree := SN (some h866) t867 t868
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,F] t865 = true := checkShortTree_node_of h866_ok t867_ok t868_ok
private def h900 : HereWit := (HS (SW 42 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h900_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T] h900 = true := rfl
private def h902 : HereWit := (HS (SW 43 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h902_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F] h902 = true := rfl
private def h904 : HereWit := (HS (SW 44 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h904_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,F] h904 = true := rfl
private def t905 : ShortTree := PF
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,F,F] t905 = true := rfl
private def h907 : HereWit := (HS (SW 45 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h907_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,F,T] h907 = true := rfl
private def t908 : ShortTree := (SN (some (HS (SW 46 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 47 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 48 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 49 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 50 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 51 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 52 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 53 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF)))
private theorem t908_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,F,T,F] t908 = true := rfl
private def t909 : ShortTree := (SN (some (HS (SW 54 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 55 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 56 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 57 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 58 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 59 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 60 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)) PF) PF)
private theorem t909_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,F,T,T] t909 = true := rfl
private def t906 : ShortTree := SN (some h907) t908 t909
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,F,T] t906 = true := checkShortTree_node_of h907_ok t908_ok t909_ok
private def t903 : ShortTree := SN (some h904) t905 t906
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,F] t903 = true := checkShortTree_node_of h904_ok t905_ok t906_ok
private def h911 : HereWit := (HS (SW 61 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h911_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,T] h911 = true := rfl
private def t912 : ShortTree := PF
private theorem t912_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,F] t912 = true := rfl
private def h914 : HereWit := (HS (SW 62 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h914_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,T,T] h914 = true := rfl
private def h916 : HereWit := (HS (SW 63 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h916_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,T,T,F] h916 = true := rfl
private def h918 : HereWit := (HS (SW 64 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h918_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,T,T,F,F] h918 = true := rfl
private def t919 : ShortTree := PF
private theorem t919_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,F,F] t919 = true := rfl
private def h921 : HereWit := (HS (SW 65 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h921_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,F,T,T,F,F,T] h921 = true := rfl
private def t922 : ShortTree := (SN (some (HS (SW 66 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 67 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 68 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 69 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)))
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,F,T,F] t922 = true := rfl
private def t923 : ShortTree := (SN (some (HS (SW 70 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 71 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 72 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 73 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,F,T,T] t923 = true := rfl
private def t920 : ShortTree := SN (some h921) t922 t923
private theorem t920_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,F,T] t920 = true := checkShortTree_node_of h921_ok t922_ok t923_ok
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,F] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t924 : ShortTree := PF
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F,T] t924 = true := rfl
private def t915 : ShortTree := SN (some h916) t917 t924
private theorem t915_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,F] t915 = true := checkShortTree_node_of h916_ok t917_ok t924_ok
private def t925 : ShortTree := PF
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T,T] t925 = true := rfl
private def t913 : ShortTree := SN (some h914) t915 t925
private theorem t913_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T,T] t913 = true := checkShortTree_node_of h914_ok t915_ok t925_ok
private def t910 : ShortTree := SN (some h911) t912 t913
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F,T] t910 = true := checkShortTree_node_of h911_ok t912_ok t913_ok
private def t901 : ShortTree := SN (some h902) t903 t910
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,F] t901 = true := checkShortTree_node_of h902_ok t903_ok t910_ok
private def h927 : HereWit := (HS (SW 74 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h927_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,T] h927 = true := rfl
private def h929 : HereWit := (HS (SW 75 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h929_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,T,F] h929 = true := rfl
private def h931 : HereWit := (HS (SW 76 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h931_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,T,F,F] h931 = true := rfl
private def t932 : ShortTree := PF
private theorem t932_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,F] t932 = true := rfl
private def h934 : HereWit := (HS (SW 77 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h934_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,T,F,F,T] h934 = true := rfl
private def h936 : HereWit := (HS (SW 78 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h936_ok : checkHereWit certSigmaS1Tbl st_176 2 [F,T,T,F,F,T,F] h936 = true := rfl
private def t937 : ShortTree := (SN (some (HS (SW 79 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 80 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 81 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 82 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 83 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) (SN (some (HS (SW 84 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 85 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 86 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)))
private theorem t937_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,T,F,F] t937 = true := rfl
private def t938 : ShortTree := (SN (some (HS (SW 87 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 88 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 89 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 90 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 91 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF))
private theorem t938_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,T,F,T] t938 = true := rfl
private def t935 : ShortTree := SN (some h936) t937 t938
private theorem t935_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,T,F] t935 = true := checkShortTree_node_of h936_ok t937_ok t938_ok
private def t939 : ShortTree := (SN (some (HS (SW 92 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 93 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 94 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 95 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 96 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 97 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t939_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,T,T] t939 = true := rfl
private def t933 : ShortTree := SN (some h934) t935 t939
private theorem t933_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F,T] t933 = true := checkShortTree_node_of h934_ok t935_ok t939_ok
private def t930 : ShortTree := SN (some h931) t932 t933
private theorem t930_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,F] t930 = true := checkShortTree_node_of h931_ok t932_ok t933_ok
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F,T] t940 = true := rfl
private def t928 : ShortTree := SN (some h929) t930 t940
private theorem t928_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,F] t928 = true := checkShortTree_node_of h929_ok t930_ok t940_ok
private def t941 : ShortTree := PF
private theorem t941_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T,T] t941 = true := rfl
private def t926 : ShortTree := SN (some h927) t928 t941
private theorem t926_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T,T] t926 = true := checkShortTree_node_of h927_ok t928_ok t941_ok
private def t899 : ShortTree := SN (some h900) t901 t926
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F,T] t899 = true := checkShortTree_node_of h900_ok t901_ok t926_ok
private def t863 : ShortTree := SN (some h864) t865 t899
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_176 2 T [F] t863 = true := checkShortTree_node_of h864_ok t865_ok t899_ok
private def h943 : HereWit := (HS (SW 98 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h943_ok : checkHereWit certSigmaS1Tbl st_176 2 [T] h943 = true := rfl
private def h945 : HereWit := (HS (SW 99 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h945_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F] h945 = true := rfl
private def h947 : HereWit := (HS (SW 100 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h947_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F] h947 = true := rfl
private def t948 : ShortTree := PF
private theorem t948_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,F] t948 = true := rfl
private def h950 : HereWit := (HS (SW 101 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h950_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T] h950 = true := rfl
private def h952 : HereWit := (HS (SW 102 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h952_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T,F] h952 = true := rfl
private def h954 : HereWit := (HS (SW 103 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h954_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T,F,F] h954 = true := rfl
private def t955 : ShortTree := PF
private theorem t955_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,F,F] t955 = true := rfl
private def h957 : HereWit := (HS (SW 104 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h957_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T,F,F,T] h957 = true := rfl
private def t958 : ShortTree := (SN (some (HS (SW 105 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 106 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 107 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 108 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 109 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)))
private theorem t958_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,F,T,F] t958 = true := rfl
private def t959 : ShortTree := (SN (some (HS (SW 110 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 111 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 112 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 113 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 114 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF) PF)
private theorem t959_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,F,T,T] t959 = true := rfl
private def t956 : ShortTree := SN (some h957) t958 t959
private theorem t956_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,F,T] t956 = true := checkShortTree_node_of h957_ok t958_ok t959_ok
private def t953 : ShortTree := SN (some h954) t955 t956
private theorem t953_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,F] t953 = true := checkShortTree_node_of h954_ok t955_ok t956_ok
private def h961 : HereWit := (HS (SW 115 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h961_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T,F,T] h961 = true := rfl
private def t962 : ShortTree := PF
private theorem t962_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,T,F] t962 = true := rfl
private def t963 : ShortTree := (SN (some (HS (SW 116 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 117 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 118 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 119 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 120 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 121 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) (SN (some (HS (SW 122 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 123 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF))) PF) PF)
private theorem t963_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,T,T] t963 = true := rfl
private def t960 : ShortTree := SN (some h961) t962 t963
private theorem t960_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F,T] t960 = true := checkShortTree_node_of h961_ok t962_ok t963_ok
private def t951 : ShortTree := SN (some h952) t953 t960
private theorem t951_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,F] t951 = true := checkShortTree_node_of h952_ok t953_ok t960_ok
private def h965 : HereWit := (HS (SW 124 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h965_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,F,T,T] h965 = true := rfl
private def t966 : ShortTree := (SN (some (HS (SW 125 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 126 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 127 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 128 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 129 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 130 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 131 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 132 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF)) PF)
private theorem t966_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,T,F] t966 = true := rfl
private def t967 : ShortTree := PF
private theorem t967_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,T,T] t967 = true := rfl
private def t964 : ShortTree := SN (some h965) t966 t967
private theorem t964_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T,T] t964 = true := checkShortTree_node_of h965_ok t966_ok t967_ok
private def t949 : ShortTree := SN (some h950) t951 t964
private theorem t949_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F,T] t949 = true := checkShortTree_node_of h950_ok t951_ok t964_ok
private def t946 : ShortTree := SN (some h947) t948 t949
private theorem t946_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,F] t946 = true := checkShortTree_node_of h947_ok t948_ok t949_ok
private def h969 : HereWit := (HS (SW 133 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h969_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,T] h969 = true := rfl
private def t970 : ShortTree := PF
private theorem t970_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,F] t970 = true := rfl
private def h972 : HereWit := (HS (SW 134 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h972_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,T,T] h972 = true := rfl
private def h974 : HereWit := (HS (SW 135 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h974_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,T,T,F] h974 = true := rfl
private def h976 : HereWit := (HS (SW 136 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h976_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,T,T,F,F] h976 = true := rfl
private def t977 : ShortTree := PF
private theorem t977_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,F,F] t977 = true := rfl
private def h979 : HereWit := (HS (SW 137 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h979_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,F,T,T,F,F,T] h979 = true := rfl
private def t980 : ShortTree := (SN (some (HS (SW 138 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 139 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 140 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 141 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 142 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)))
private theorem t980_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,F,T,F] t980 = true := rfl
private def t981 : ShortTree := (SN (some (HS (SW 143 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 144 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 145 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 146 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 147 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF) PF)
private theorem t981_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,F,T,T] t981 = true := rfl
private def t978 : ShortTree := SN (some h979) t980 t981
private theorem t978_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,F,T] t978 = true := checkShortTree_node_of h979_ok t980_ok t981_ok
private def t975 : ShortTree := SN (some h976) t977 t978
private theorem t975_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,F] t975 = true := checkShortTree_node_of h976_ok t977_ok t978_ok
private def t982 : ShortTree := PF
private theorem t982_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F,T] t982 = true := rfl
private def t973 : ShortTree := SN (some h974) t975 t982
private theorem t973_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,F] t973 = true := checkShortTree_node_of h974_ok t975_ok t982_ok
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T,T] t983 = true := rfl
private def t971 : ShortTree := SN (some h972) t973 t983
private theorem t971_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T,T] t971 = true := checkShortTree_node_of h972_ok t973_ok t983_ok
private def t968 : ShortTree := SN (some h969) t970 t971
private theorem t968_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F,T] t968 = true := checkShortTree_node_of h969_ok t970_ok t971_ok
private def t944 : ShortTree := SN (some h945) t946 t968
private theorem t944_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,F] t944 = true := checkShortTree_node_of h945_ok t946_ok t968_ok
private def h985 : HereWit := (HS (SW 148 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h985_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T] h985 = true := rfl
private def h987 : HereWit := (HS (SW 149 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h987_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F] h987 = true := rfl
private def h989 : HereWit := (HS (SW 150 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h989_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F,F] h989 = true := rfl
private def t990 : ShortTree := PF
private theorem t990_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,F] t990 = true := rfl
private def h992 : HereWit := (HS (SW 151 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h992_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F,F,T] h992 = true := rfl
private def h994 : HereWit := (HS (SW 152 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h994_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F,F,T,F] h994 = true := rfl
private def h996 : HereWit := (HS (SW 153 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h996_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F,F,T,F,F] h996 = true := rfl
private def t997 : ShortTree := PF
private theorem t997_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,F,F] t997 = true := rfl
private def h999 : HereWit := (HS (SW 154 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h999_ok : checkHereWit certSigmaS1Tbl st_176 2 [T,T,F,F,T,F,F,T] h999 = true := rfl
private def t1000 : ShortTree := (SN (some (HS (SW 155 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 156 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 157 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 158 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)))
private theorem t1000_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,F,T,F] t1000 = true := rfl
private def t1001 : ShortTree := (SN (some (HS (SW 159 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 160 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 161 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 162 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)
private theorem t1001_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,F,T,T] t1001 = true := rfl
private def t998 : ShortTree := SN (some h999) t1000 t1001
private theorem t998_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,F,T] t998 = true := checkShortTree_node_of h999_ok t1000_ok t1001_ok
private def t995 : ShortTree := SN (some h996) t997 t998
private theorem t995_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,F] t995 = true := checkShortTree_node_of h996_ok t997_ok t998_ok
private def t1002 : ShortTree := (SN (some (HS (SW 163 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 164 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 165 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 166 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 167 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 168 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF))
private theorem t1002_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F,T] t1002 = true := rfl
private def t993 : ShortTree := SN (some h994) t995 t1002
private theorem t993_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,F] t993 = true := checkShortTree_node_of h994_ok t995_ok t1002_ok
private def t1003 : ShortTree := (SN (some (HS (SW 169 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 170 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 171 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 172 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 173 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 174 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 175 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)) PF) PF)
private theorem t1003_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T,T] t1003 = true := rfl
private def t991 : ShortTree := SN (some h992) t993 t1003
private theorem t991_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F,T] t991 = true := checkShortTree_node_of h992_ok t993_ok t1003_ok
private def t988 : ShortTree := SN (some h989) t990 t991
private theorem t988_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,F] t988 = true := checkShortTree_node_of h989_ok t990_ok t991_ok
private def t1004 : ShortTree := PF
private theorem t1004_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F,T] t1004 = true := rfl
private def t986 : ShortTree := SN (some h987) t988 t1004
private theorem t986_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,F] t986 = true := checkShortTree_node_of h987_ok t988_ok t1004_ok
private def t1005 : ShortTree := PF
private theorem t1005_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T,T] t1005 = true := rfl
private def t984 : ShortTree := SN (some h985) t986 t1005
private theorem t984_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T,T] t984 = true := checkShortTree_node_of h985_ok t986_ok t1005_ok
private def t942 : ShortTree := SN (some h943) t944 t984
private theorem t942_ok : checkShortTree certSigmaS1Tbl st_176 2 T [T] t942 = true := checkShortTree_node_of h943_ok t944_ok t984_ok
private def t862 : ShortTree := SN none t863 t942
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_176 2 T [] t862 = true := checkShortTree_node_of rfl t863_ok t942_ok
private theorem st_176_ok : ∃ st mv, certSigmaS1Tbl.get 176 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_176) (mv := MF 2 T (LS (SW 503 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t862) rfl (checkSigmaMove_freeze_of rfl rfl t862_ok)

private def st_177 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F] [F])] 1)
private def lst_177 : SState := ⟨st_177.frags, setBit4 st_177.lmask 1⟩
private def d1006_tl : List DesubTree := [(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BS 1 [(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 1),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d1006_tl_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 6 d1006_tl = true := rfl
private def d1007 : DesubTree := (DR 0)
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 5) d1007 = true := rfl
private def d1006_l5 : List DesubTree := d1007 :: d1006_tl
private theorem d1006_l5_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 5 d1006_l5 = true := checkDesubChildren_cons_of d1007_ok d1006_tl_ok
private def d1008 : DesubTree := (DR 0)
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 4) d1008 = true := rfl
private def d1006_l4 : List DesubTree := d1008 :: d1006_l5
private theorem d1006_l4_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 4 d1006_l4 = true := checkDesubChildren_cons_of d1008_ok d1006_l5_ok
private def d1009 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 3) d1009 = true := rfl
private def d1006_l3 : List DesubTree := d1009 :: d1006_l4
private theorem d1006_l3_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 3 d1006_l3 = true := checkDesubChildren_cons_of d1009_ok d1006_l4_ok
private def d1010 : DesubTree := (DR 0)
private theorem d1010_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 2) d1010 = true := rfl
private def d1006_l2 : List DesubTree := d1010 :: d1006_l3
private theorem d1006_l2_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 2 d1006_l2 = true := checkDesubChildren_cons_of d1010_ok d1006_l3_ok
private def d1011_tl : List DesubTree := [(DG 2 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DG 2 1)]),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1011_tl_ok : checkDesubChildren certSigmaS1Tbl lst_177 (A0.setP 0 1) 1 T 4 d1011_tl = true := rfl
private def d1012 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DG 2 1)]),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)])
private theorem d1012_ok : checkDesubTree certSigmaS1Tbl lst_177 ((A0.setP 0 1).setS 1 3) d1012 = true := rfl
private def d1011_l3 : List DesubTree := d1012 :: d1011_tl
private theorem d1011_l3_ok : checkDesubChildren certSigmaS1Tbl lst_177 (A0.setP 0 1) 1 T 3 d1011_l3 = true := checkDesubChildren_cons_of d1012_ok d1011_tl_ok
private def d1013 : DesubTree := (DG 2 0)
private theorem d1013_ok : checkDesubTree certSigmaS1Tbl lst_177 ((A0.setP 0 1).setS 1 2) d1013 = true := rfl
private def d1011_l2 : List DesubTree := d1013 :: d1011_l3
private theorem d1011_l2_ok : checkDesubChildren certSigmaS1Tbl lst_177 (A0.setP 0 1) 1 T 2 d1011_l2 = true := checkDesubChildren_cons_of d1013_ok d1011_l3_ok
private def d1014 : DesubTree := (DG 2 0)
private theorem d1014_ok : checkDesubTree certSigmaS1Tbl lst_177 ((A0.setP 0 1).setS 1 1) d1014 = true := rfl
private def d1011_l1 : List DesubTree := d1014 :: d1011_l2
private theorem d1011_l1_ok : checkDesubChildren certSigmaS1Tbl lst_177 (A0.setP 0 1) 1 T 1 d1011_l1 = true := checkDesubChildren_cons_of d1014_ok d1011_l2_ok
private def d1015 : DesubTree := (DG 2 0)
private theorem d1015_ok : checkDesubTree certSigmaS1Tbl lst_177 ((A0.setP 0 1).setS 1 0) d1015 = true := rfl
private def d1011_l0 : List DesubTree := d1015 :: d1011_l1
private theorem d1011_l0_ok : checkDesubChildren certSigmaS1Tbl lst_177 (A0.setP 0 1) 1 T 0 d1011_l0 = true := checkDesubChildren_cons_of d1015_ok d1011_l1_ok
private def d1011 : DesubTree := BS 1 d1011_l0
private theorem d1011_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 1) d1011 = true := checkDesubTree_branchS_of rfl d1011_l0_ok
private def d1006_l1 : List DesubTree := d1011 :: d1006_l2
private theorem d1006_l1_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 1 d1006_l1 = true := checkDesubChildren_cons_of d1011_ok d1006_l2_ok
private def d1016 : DesubTree := (BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d1016_ok : checkDesubTree certSigmaS1Tbl lst_177 (A0.setP 0 0) d1016 = true := rfl
private def d1006_l0 : List DesubTree := d1016 :: d1006_l1
private theorem d1006_l0_ok : checkDesubChildren certSigmaS1Tbl lst_177 A0 0 F 0 d1006_l0 = true := checkDesubChildren_cons_of d1016_ok d1006_l1_ok
private def d1006 : DesubTree := BP 0 d1006_l0
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl lst_177 A0 d1006 = true := checkDesubTree_branchP_of rfl d1006_l0_ok
private def h1019 : HereWit := (DF 4)
private theorem h1019_ok : checkHereWit certSigmaS1Tbl st_177 1 [F] h1019 = true := rfl
private def t1020 : ShortTree := (PR 4 0)
private theorem t1020_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F] t1020 = true := rfl
private def h1022 : HereWit := (HS (SW 178 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1022_ok : checkHereWit certSigmaS1Tbl st_177 1 [T,F] h1022 = true := rfl
private def t1023 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 179 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 180 0 2 0 0 [0,4,1,2,3,6,5])))) PF))) (PR 4 0)) PF))) PF)
private theorem t1023_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T,F] t1023 = true := rfl
private def h1025 : HereWit := (HS (SW 181 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1025_ok : checkHereWit certSigmaS1Tbl st_177 1 [T,T,F] h1025 = true := rfl
private def h1027 : HereWit := (DF 6)
private theorem h1027_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,T,T,F] h1027 = true := rfl
private def t1028 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 182 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 183 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF)))
private theorem t1028_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,T,T,F] t1028 = true := rfl
private def t1029 : ShortTree := (SN (some (HS (SW 184 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 6)) PF)) PF))) PF) PF)
private theorem t1029_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,T,T,F] t1029 = true := rfl
private def t1026 : ShortTree := SN (some h1027) t1028 t1029
private theorem t1026_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T,T,F] t1026 = true := checkShortTree_node_of h1027_ok t1028_ok t1029_ok
private def t1030 : ShortTree := PF
private theorem t1030_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T,T,F] t1030 = true := rfl
private def t1024 : ShortTree := SN (some h1025) t1026 t1030
private theorem t1024_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T,F] t1024 = true := checkShortTree_node_of h1025_ok t1026_ok t1030_ok
private def t1021 : ShortTree := SN (some h1022) t1023 t1024
private theorem t1021_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F] t1021 = true := checkShortTree_node_of h1022_ok t1023_ok t1024_ok
private def t1018 : ShortTree := SN (some h1019) t1020 t1021
private theorem t1018_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F] t1018 = true := checkShortTree_node_of h1019_ok t1020_ok t1021_ok
private def h1032 : HereWit := (HS (SW 185 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1032_ok : checkHereWit certSigmaS1Tbl st_177 1 [T] h1032 = true := rfl
private def h1034 : HereWit := (HS (SW 186 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1034_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,T] h1034 = true := rfl
private def h1036 : HereWit := (DF 4)
private theorem h1036_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,F,T] h1036 = true := rfl
private def t1037 : ShortTree := PF
private theorem t1037_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,F,T] t1037 = true := rfl
private def h1039 : HereWit := (DF 6)
private theorem h1039_ok : checkHereWit certSigmaS1Tbl st_177 1 [T,F,F,T] h1039 = true := rfl
private def t1040 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 6)) (SL (HS (SW 187 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) PF)
private theorem t1040_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T,F,F,T] t1040 = true := rfl
private def h1042 : HereWit := (HS (SW 188 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1042_ok : checkHereWit certSigmaS1Tbl st_177 1 [T,T,F,F,T] h1042 = true := rfl
private def h1044 : HereWit := (HS (SW 189 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1044_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,T,T,F,F,T] h1044 = true := rfl
private def t1045 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (HS (SW 190 0 2 0 0 [0,4,1,2,3,6,5]))) PF)) PF)))
private theorem t1045_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,T,T,F,F,T] t1045 = true := rfl
private def t1046 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)
private theorem t1046_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,T,T,F,F,T] t1046 = true := rfl
private def t1043 : ShortTree := SN (some h1044) t1045 t1046
private theorem t1043_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T,T,F,F,T] t1043 = true := checkShortTree_node_of h1044_ok t1045_ok t1046_ok
private def t1047 : ShortTree := PF
private theorem t1047_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T,T,F,F,T] t1047 = true := rfl
private def t1041 : ShortTree := SN (some h1042) t1043 t1047
private theorem t1041_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T,F,F,T] t1041 = true := checkShortTree_node_of h1042_ok t1043_ok t1047_ok
private def t1038 : ShortTree := SN (some h1039) t1040 t1041
private theorem t1038_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,F,T] t1038 = true := checkShortTree_node_of h1039_ok t1040_ok t1041_ok
private def t1035 : ShortTree := SN (some h1036) t1037 t1038
private theorem t1035_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,T] t1035 = true := checkShortTree_node_of h1036_ok t1037_ok t1038_ok
private def t1048 : ShortTree := (PR 4 0)
private theorem t1048_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,T] t1048 = true := rfl
private def t1033 : ShortTree := SN (some h1034) t1035 t1048
private theorem t1033_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T] t1033 = true := checkShortTree_node_of h1034_ok t1035_ok t1048_ok
private def h1050 : HereWit := (DF 6)
private theorem h1050_ok : checkHereWit certSigmaS1Tbl st_177 1 [T,T] h1050 = true := rfl
private def h1052 : HereWit := (HS (SW 191 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1052_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,T,T] h1052 = true := rfl
private def h1054 : HereWit := (DF 4)
private theorem h1054_ok : checkHereWit certSigmaS1Tbl st_177 1 [F,F,T,T] h1054 = true := rfl
private def t1055 : ShortTree := PF
private theorem t1055_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,F,T,T] t1055 = true := rfl
private def t1056 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 6)) (SL (DF 6)))) PF) PF)) PF))
private theorem t1056_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,F,T,T] t1056 = true := rfl
private def t1053 : ShortTree := SN (some h1054) t1055 t1056
private theorem t1053_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,F,T,T] t1053 = true := checkShortTree_node_of h1054_ok t1055_ok t1056_ok
private def t1057 : ShortTree := (SN (some (DF 6)) (SN (some (HS (SW 192 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 6)) PF))) PF) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 4)) PF) PF)) PF))) PF) PF)
private theorem t1057_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,F,T,T] t1057 = true := rfl
private def t1051 : ShortTree := SN (some h1052) t1053 t1057
private theorem t1051_ok : checkShortTree certSigmaS1Tbl st_177 1 F [F,T,T] t1051 = true := checkShortTree_node_of h1052_ok t1053_ok t1057_ok
private def t1058 : ShortTree := PF
private theorem t1058_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T,T] t1058 = true := rfl
private def t1049 : ShortTree := SN (some h1050) t1051 t1058
private theorem t1049_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T,T] t1049 = true := checkShortTree_node_of h1050_ok t1051_ok t1058_ok
private def t1031 : ShortTree := SN (some h1032) t1033 t1049
private theorem t1031_ok : checkShortTree certSigmaS1Tbl st_177 1 F [T] t1031 = true := checkShortTree_node_of h1032_ok t1033_ok t1049_ok
private def t1017 : ShortTree := SN none t1018 t1031
private theorem t1017_ok : checkShortTree certSigmaS1Tbl st_177 1 F [] t1017 = true := checkShortTree_node_of rfl t1018_ok t1031_ok
private theorem st_177_ok : ∃ st mv, certSigmaS1Tbl.get 177 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_177) (mv := MF 1 F (LD d1006) t1017) rfl (checkSigmaMove_freeze_of rfl d1006_ok t1017_ok)

private def st_178 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T,F] [T,F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T,F] [T,F])] 0)
private def t1060 : ShortTree := (SN (some (DF 0)) (PR 0 0) (PR 1 0))
private theorem t1060_ok : checkShortTree certSigmaS1Tbl st_178 0 F [F] t1060 = true := rfl
private def h1062 : HereWit := (DF 3)
private theorem h1062_ok : checkHereWit certSigmaS1Tbl st_178 0 [T] h1062 = true := rfl
private def h1064 : HereWit := (HS (SW 504 1 0 0 0 [1,0,2]))
private theorem h1064_ok : checkHereWit certSigmaS1Tbl st_178 0 [F,T] h1064 = true := rfl
private def h1066 : HereWit := (DF 0)
private theorem h1066_ok : checkHereWit certSigmaS1Tbl st_178 0 [F,F,T] h1066 = true := rfl
private def t1067 : ShortTree := PF
private theorem t1067_ok : checkShortTree certSigmaS1Tbl st_178 0 F [F,F,F,T] t1067 = true := rfl
private def h1069 : HereWit := (DF 1)
private theorem h1069_ok : checkHereWit certSigmaS1Tbl st_178 0 [T,F,F,T] h1069 = true := rfl
private def t1070 : ShortTree := (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 0) (SL (DF 3)))) PF) PF))) PF)
private theorem t1070_ok : checkShortTree certSigmaS1Tbl st_178 0 F [F,T,F,F,T] t1070 = true := rfl
private def t1071 : ShortTree := (SN (some (DF 3)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t1071_ok : checkShortTree certSigmaS1Tbl st_178 0 F [T,T,F,F,T] t1071 = true := rfl
private def t1068 : ShortTree := SN (some h1069) t1070 t1071
private theorem t1068_ok : checkShortTree certSigmaS1Tbl st_178 0 F [T,F,F,T] t1068 = true := checkShortTree_node_of h1069_ok t1070_ok t1071_ok
private def t1065 : ShortTree := SN (some h1066) t1067 t1068
private theorem t1065_ok : checkShortTree certSigmaS1Tbl st_178 0 F [F,F,T] t1065 = true := checkShortTree_node_of h1066_ok t1067_ok t1068_ok
private def t1072 : ShortTree := (PR 0 0)
private theorem t1072_ok : checkShortTree certSigmaS1Tbl st_178 0 F [T,F,T] t1072 = true := rfl
private def t1063 : ShortTree := SN (some h1064) t1065 t1072
private theorem t1063_ok : checkShortTree certSigmaS1Tbl st_178 0 F [F,T] t1063 = true := checkShortTree_node_of h1064_ok t1065_ok t1072_ok
private def t1073 : ShortTree := (PR 1 0)
private theorem t1073_ok : checkShortTree certSigmaS1Tbl st_178 0 F [T,T] t1073 = true := rfl
private def t1061 : ShortTree := SN (some h1062) t1063 t1073
private theorem t1061_ok : checkShortTree certSigmaS1Tbl st_178 0 F [T] t1061 = true := checkShortTree_node_of h1062_ok t1063_ok t1073_ok
private def t1059 : ShortTree := SN none t1060 t1061
private theorem t1059_ok : checkShortTree certSigmaS1Tbl st_178 0 F [] t1059 = true := checkShortTree_node_of rfl t1060_ok t1061_ok
private theorem st_178_ok : ∃ st mv, certSigmaS1Tbl.get 178 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_178) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t1059) rfl (checkSigmaMove_freeze_of rfl rfl t1059_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 179 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 181 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 183 sl12 = true := rfl

private def st_185 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T] [T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [T] [T])] 0)
private def t1075 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t1075_ok : checkShortTree certSigmaS1Tbl st_185 0 T [F] t1075 = true := rfl
private def h1077 : HereWit := (DF 1)
private theorem h1077_ok : checkHereWit certSigmaS1Tbl st_185 0 [T] h1077 = true := rfl
private def h1079 : HereWit := (DF 1)
private theorem h1079_ok : checkHereWit certSigmaS1Tbl st_185 0 [T,F] h1079 = true := rfl
private def h1081 : HereWit := (DF 0)
private theorem h1081_ok : checkHereWit certSigmaS1Tbl st_185 0 [T,F,F] h1081 = true := rfl
private def t1082 : ShortTree := PF
private theorem t1082_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,F,F] t1082 = true := rfl
private def h1084 : HereWit := (DF 2)
private theorem h1084_ok : checkHereWit certSigmaS1Tbl st_185 0 [T,F,F,T] h1084 = true := rfl
private def t1085 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 1 0) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t1085_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,F,T,F] t1085 = true := rfl
private def t1086 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t1086_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,F,T,T] t1086 = true := rfl
private def t1083 : ShortTree := SN (some h1084) t1085 t1086
private theorem t1083_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,F,T] t1083 = true := checkShortTree_node_of h1084_ok t1085_ok t1086_ok
private def t1080 : ShortTree := SN (some h1081) t1082 t1083
private theorem t1080_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,F] t1080 = true := checkShortTree_node_of h1081_ok t1082_ok t1083_ok
private def t1087 : ShortTree := (PL 1 0)
private theorem t1087_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F,T] t1087 = true := rfl
private def t1078 : ShortTree := SN (some h1079) t1080 t1087
private theorem t1078_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,F] t1078 = true := checkShortTree_node_of h1079_ok t1080_ok t1087_ok
private def t1088 : ShortTree := (PL 1 0)
private theorem t1088_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T,T] t1088 = true := rfl
private def t1076 : ShortTree := SN (some h1077) t1078 t1088
private theorem t1076_ok : checkShortTree certSigmaS1Tbl st_185 0 T [T] t1076 = true := checkShortTree_node_of h1077_ok t1078_ok t1088_ok
private def t1074 : ShortTree := SN none t1075 t1076
private theorem t1074_ok : checkShortTree certSigmaS1Tbl st_185 0 T [] t1074 = true := checkShortTree_node_of rfl t1075_ok t1076_ok
private theorem st_185_ok : ∃ st mv, certSigmaS1Tbl.get 185 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_185) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t1074) rfl (checkSigmaMove_freeze_of rfl rfl t1074_ok)

private def st_186 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [F,T] [F,T])] 0)
private def t1090 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t1090_ok : checkShortTree certSigmaS1Tbl st_186 0 T [F] t1090 = true := rfl
private def h1092 : HereWit := (DF 1)
private theorem h1092_ok : checkHereWit certSigmaS1Tbl st_186 0 [T] h1092 = true := rfl
private def h1094 : HereWit := (HS (SW 504 1 0 0 0 [1,2,0]))
private theorem h1094_ok : checkHereWit certSigmaS1Tbl st_186 0 [T,F] h1094 = true := rfl
private def h1096 : HereWit := (DF 0)
private theorem h1096_ok : checkHereWit certSigmaS1Tbl st_186 0 [T,F,F] h1096 = true := rfl
private def t1097 : ShortTree := PF
private theorem t1097_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,F,F] t1097 = true := rfl
private def h1099 : HereWit := (DF 2)
private theorem h1099_ok : checkHereWit certSigmaS1Tbl st_186 0 [T,F,F,T] h1099 = true := rfl
private def t1100 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SL (DF 3)) PF))) PF) PF)))
private theorem t1100_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,F,T,F] t1100 = true := rfl
private def t1101 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t1101_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,F,T,T] t1101 = true := rfl
private def t1098 : ShortTree := SN (some h1099) t1100 t1101
private theorem t1098_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,F,T] t1098 = true := checkShortTree_node_of h1099_ok t1100_ok t1101_ok
private def t1095 : ShortTree := SN (some h1096) t1097 t1098
private theorem t1095_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,F] t1095 = true := checkShortTree_node_of h1096_ok t1097_ok t1098_ok
private def t1102 : ShortTree := (PL 1 0)
private theorem t1102_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F,T] t1102 = true := rfl
private def t1093 : ShortTree := SN (some h1094) t1095 t1102
private theorem t1093_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,F] t1093 = true := checkShortTree_node_of h1094_ok t1095_ok t1102_ok
private def t1103 : ShortTree := (PL 1 0)
private theorem t1103_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T,T] t1103 = true := rfl
private def t1091 : ShortTree := SN (some h1092) t1093 t1103
private theorem t1091_ok : checkShortTree certSigmaS1Tbl st_186 0 T [T] t1091 = true := checkShortTree_node_of h1092_ok t1093_ok t1103_ok
private def t1089 : ShortTree := SN none t1090 t1091
private theorem t1089_ok : checkShortTree certSigmaS1Tbl st_186 0 T [] t1089 = true := checkShortTree_node_of rfl t1090_ok t1091_ok
private theorem st_186_ok : ∃ st mv, certSigmaS1Tbl.get 186 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_186) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t1089) rfl (checkSigmaMove_freeze_of rfl rfl t1089_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 187 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 188 sl14 = true := rfl

private def st_189 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 0)
private def t1104 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
private theorem t1104_ok : checkShortTree certSigmaS1Tbl st_189 0 T [] t1104 = true := rfl
private theorem st_189_ok : ∃ st mv, certSigmaS1Tbl.get 189 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_189) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) t1104) rfl (checkSigmaMove_freeze_of rfl rfl t1104_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 190 sl15 = true := rfl

private def st_193 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F] [F,F])] 1)
private def t1106 : ShortTree := (PR 4 0)
private theorem t1106_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F] t1106 = true := rfl
private def h1108 : HereWit := (HS (SW 194 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1108_ok : checkHereWit certSigmaS1Tbl st_193 1 [T] h1108 = true := rfl
private def h1110 : HereWit := (DF 4)
private theorem h1110_ok : checkHereWit certSigmaS1Tbl st_193 1 [F,T] h1110 = true := rfl
private def t1111 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 195 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 196 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF)))
private theorem t1111_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,F,T] t1111 = true := rfl
private def t1112 : ShortTree := (PR 4 0)
private theorem t1112_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,F,T] t1112 = true := rfl
private def t1109 : ShortTree := SN (some h1110) t1111 t1112
private theorem t1109_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,T] t1109 = true := checkShortTree_node_of h1110_ok t1111_ok t1112_ok
private def h1114 : HereWit := (HS (SW 197 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1114_ok : checkHereWit certSigmaS1Tbl st_193 1 [T,T] h1114 = true := rfl
private def h1116 : HereWit := (DF 4)
private theorem h1116_ok : checkHereWit certSigmaS1Tbl st_193 1 [F,T,T] h1116 = true := rfl
private def h1118 : HereWit := (DF 4)
private theorem h1118_ok : checkHereWit certSigmaS1Tbl st_193 1 [F,F,T,T] h1118 = true := rfl
private def t1119 : ShortTree := PF
private theorem t1119_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,F,F,T,T] t1119 = true := rfl
private def h1121 : HereWit := (HS (SW 198 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1121_ok : checkHereWit certSigmaS1Tbl st_193 1 [T,F,F,T,T] h1121 = true := rfl
private def t1122 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t1122_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,T,F,F,T,T] t1122 = true := rfl
private def t1123 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 199 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t1123_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,T,F,F,T,T] t1123 = true := rfl
private def t1120 : ShortTree := SN (some h1121) t1122 t1123
private theorem t1120_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,F,F,T,T] t1120 = true := checkShortTree_node_of h1121_ok t1122_ok t1123_ok
private def t1117 : ShortTree := SN (some h1118) t1119 t1120
private theorem t1117_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,F,T,T] t1117 = true := checkShortTree_node_of h1118_ok t1119_ok t1120_ok
private def t1124 : ShortTree := (SN (some (HS (SW 200 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 6)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 4)) PF) PF)) PF))) PF) PF)
private theorem t1124_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,F,T,T] t1124 = true := rfl
private def t1115 : ShortTree := SN (some h1116) t1117 t1124
private theorem t1115_ok : checkShortTree certSigmaS1Tbl st_193 1 F [F,T,T] t1115 = true := checkShortTree_node_of h1116_ok t1117_ok t1124_ok
private def t1125 : ShortTree := PF
private theorem t1125_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,T,T] t1125 = true := rfl
private def t1113 : ShortTree := SN (some h1114) t1115 t1125
private theorem t1113_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T,T] t1113 = true := checkShortTree_node_of h1114_ok t1115_ok t1125_ok
private def t1107 : ShortTree := SN (some h1108) t1109 t1113
private theorem t1107_ok : checkShortTree certSigmaS1Tbl st_193 1 F [T] t1107 = true := checkShortTree_node_of h1108_ok t1109_ok t1113_ok
private def t1105 : ShortTree := SN none t1106 t1107
private theorem t1105_ok : checkShortTree certSigmaS1Tbl st_193 1 F [] t1105 = true := checkShortTree_node_of rfl t1106_ok t1107_ok
private theorem st_193_ok : ∃ st mv, certSigmaS1Tbl.get 193 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_193) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t1105) rfl (checkSigmaMove_freeze_of rfl rfl t1105_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 194 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 196 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 199 sl18 = true := rfl

private def st_201 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T] [F,F,T])] 1)
private def lst_201 : SState := ⟨st_201.frags, setBit4 st_201.lmask 1⟩
private def d1126_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d1126_tl_ok : checkDesubChildren certSigmaS1Tbl lst_201 A0 0 F 1 d1126_tl = true := rfl
private def d1127 : DesubTree := (BS 1 [(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d1127_ok : checkDesubTree certSigmaS1Tbl lst_201 (A0.setP 0 0) d1127 = true := rfl
private def d1126_l0 : List DesubTree := d1127 :: d1126_tl
private theorem d1126_l0_ok : checkDesubChildren certSigmaS1Tbl lst_201 A0 0 F 0 d1126_l0 = true := checkDesubChildren_cons_of d1127_ok d1126_tl_ok
private def d1126 : DesubTree := BP 0 d1126_l0
private theorem d1126_ok : checkDesubTree certSigmaS1Tbl lst_201 A0 d1126 = true := checkDesubTree_branchP_of rfl d1126_l0_ok
private def t1129 : ShortTree := (PR 4 0)
private theorem t1129_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F] t1129 = true := rfl
private def h1131 : HereWit := (HS (SW 202 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1131_ok : checkHereWit certSigmaS1Tbl st_201 1 [T] h1131 = true := rfl
private def h1133 : HereWit := (DF 4)
private theorem h1133_ok : checkHereWit certSigmaS1Tbl st_201 1 [F,T] h1133 = true := rfl
private def t1134 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 203 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (HS (SW 204 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF)))
private theorem t1134_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,F,T] t1134 = true := rfl
private def t1135 : ShortTree := (PR 4 0)
private theorem t1135_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,F,T] t1135 = true := rfl
private def t1132 : ShortTree := SN (some h1133) t1134 t1135
private theorem t1132_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,T] t1132 = true := checkShortTree_node_of h1133_ok t1134_ok t1135_ok
private def h1137 : HereWit := (DF 4)
private theorem h1137_ok : checkHereWit certSigmaS1Tbl st_201 1 [T,T] h1137 = true := rfl
private def h1139 : HereWit := (HS (SW 205 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1139_ok : checkHereWit certSigmaS1Tbl st_201 1 [F,T,T] h1139 = true := rfl
private def h1141 : HereWit := (HS (SW 206 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h1141_ok : checkHereWit certSigmaS1Tbl st_201 1 [F,F,T,T] h1141 = true := rfl
private def t1142 : ShortTree := PF
private theorem t1142_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,F,F,T,T] t1142 = true := rfl
private def h1144 : HereWit := (DF 4)
private theorem h1144_ok : checkHereWit certSigmaS1Tbl st_201 1 [T,F,F,T,T] h1144 = true := rfl
private def t1145 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t1145_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,T,F,F,T,T] t1145 = true := rfl
private def t1146 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 207 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t1146_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,T,F,F,T,T] t1146 = true := rfl
private def t1143 : ShortTree := SN (some h1144) t1145 t1146
private theorem t1143_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,F,F,T,T] t1143 = true := checkShortTree_node_of h1144_ok t1145_ok t1146_ok
private def t1140 : ShortTree := SN (some h1141) t1142 t1143
private theorem t1140_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,F,T,T] t1140 = true := checkShortTree_node_of h1141_ok t1142_ok t1143_ok
private def t1147 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF)) PF))) PF) PF)
private theorem t1147_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,F,T,T] t1147 = true := rfl
private def t1138 : ShortTree := SN (some h1139) t1140 t1147
private theorem t1138_ok : checkShortTree certSigmaS1Tbl st_201 1 F [F,T,T] t1138 = true := checkShortTree_node_of h1139_ok t1140_ok t1147_ok
private def t1148 : ShortTree := PF
private theorem t1148_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,T,T] t1148 = true := rfl
private def t1136 : ShortTree := SN (some h1137) t1138 t1148
private theorem t1136_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T,T] t1136 = true := checkShortTree_node_of h1137_ok t1138_ok t1148_ok
private def t1130 : ShortTree := SN (some h1131) t1132 t1136
private theorem t1130_ok : checkShortTree certSigmaS1Tbl st_201 1 F [T] t1130 = true := checkShortTree_node_of h1131_ok t1132_ok t1136_ok
private def t1128 : ShortTree := SN none t1129 t1130
private theorem t1128_ok : checkShortTree certSigmaS1Tbl st_201 1 F [] t1128 = true := checkShortTree_node_of rfl t1129_ok t1130_ok
private theorem st_201_ok : ∃ st mv, certSigmaS1Tbl.get 201 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_201) (mv := MF 1 F (LD d1126) t1128) rfl (checkSigmaMove_freeze_of rfl d1126_ok t1128_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 3)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 202 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 203 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 204 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 205 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 207 sl23 = true := rfl

theorem sigmaS1P1_ok :
    ∀ i, 96 ≤ i → i < 208 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 147
  · 
    by_cases h1 : i < 121
    · 
      by_cases h2 : i < 108
      · 
        by_cases h3 : i < 102
        · 
          by_cases h4 : i < 99
          · 
            by_cases h5 : i < 97
            · exact (by omega : 96 = i) ▸ st_96_ok
            · 
              by_cases h6 : i < 98
              · exact (by omega : 97 = i) ▸ st_97_ok
              · exact (by omega : 98 = i) ▸ st_98_ok
          · 
            by_cases h7 : i < 100
            · exact (by omega : 99 = i) ▸ st_99_ok
            · 
              by_cases h8 : i < 101
              · exact (by omega : 100 = i) ▸ st_100_ok
              · exact (by omega : 101 = i) ▸ st_101_ok
        · 
          by_cases h9 : i < 105
          · 
            by_cases h10 : i < 103
            · exact (by omega : 102 = i) ▸ st_102_ok
            · 
              by_cases h11 : i < 104
              · exact (by omega : 103 = i) ▸ st_103_ok
              · exact (by omega : 104 = i) ▸ st_104_ok
          · 
            by_cases h12 : i < 106
            · exact (by omega : 105 = i) ▸ st_105_ok
            · 
              by_cases h13 : i < 107
              · exact (by omega : 106 = i) ▸ st_106_ok
              · exact (by omega : 107 = i) ▸ st_107_ok
      · 
        by_cases h14 : i < 114
        · 
          by_cases h15 : i < 111
          · 
            by_cases h16 : i < 109
            · exact (by omega : 108 = i) ▸ st_108_ok
            · 
              by_cases h17 : i < 110
              · exact (by omega : 109 = i) ▸ st_109_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 111; omega)
          · 
            by_cases h18 : i < 112
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 112; omega)
            · 
              by_cases h19 : i < 113
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 113; omega)
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 114; omega)
        · 
          by_cases h20 : i < 117
          · 
            by_cases h21 : i < 115
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 115; omega)
            · 
              by_cases h22 : i < 116
              · exact (by omega : 115 = i) ▸ st_115_ok
              · exact (by omega : 116 = i) ▸ st_116_ok
          · 
            by_cases h23 : i < 119
            · 
              by_cases h24 : i < 118
              · exact (by omega : 117 = i) ▸ st_117_ok
              · exact (by omega : 118 = i) ▸ st_118_ok
            · 
              by_cases h25 : i < 120
              · exact (by omega : 119 = i) ▸ st_119_ok
              · exact (by omega : 120 = i) ▸ st_120_ok
    · 
      by_cases h26 : i < 134
      · 
        by_cases h27 : i < 127
        · 
          by_cases h28 : i < 124
          · 
            by_cases h29 : i < 122
            · exact (by omega : 121 = i) ▸ st_121_ok
            · 
              by_cases h30 : i < 123
              · exact (by omega : 122 = i) ▸ st_122_ok
              · exact (by omega : 123 = i) ▸ st_123_ok
          · 
            by_cases h31 : i < 125
            · exact (by omega : 124 = i) ▸ st_124_ok
            · 
              by_cases h32 : i < 126
              · exact (by omega : 125 = i) ▸ st_125_ok
              · exact (by omega : 126 = i) ▸ st_126_ok
        · 
          by_cases h33 : i < 130
          · 
            by_cases h34 : i < 128
            · exact (by omega : 127 = i) ▸ st_127_ok
            · 
              by_cases h35 : i < 129
              · exact (by omega : 128 = i) ▸ st_128_ok
              · exact (by omega : 129 = i) ▸ st_129_ok
          · 
            by_cases h36 : i < 132
            · 
              by_cases h37 : i < 131
              · exact (by omega : 130 = i) ▸ st_130_ok
              · exact (by omega : 131 = i) ▸ st_131_ok
            · 
              by_cases h38 : i < 133
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 133; omega)
              · exact (by omega : 133 = i) ▸ st_133_ok
      · 
        by_cases h39 : i < 140
        · 
          by_cases h40 : i < 137
          · 
            by_cases h41 : i < 135
            · exact (by omega : 134 = i) ▸ st_134_ok
            · 
              by_cases h42 : i < 136
              · exact (by omega : 135 = i) ▸ st_135_ok
              · exact (by omega : 136 = i) ▸ st_136_ok
          · 
            by_cases h43 : i < 138
            · exact (by omega : 137 = i) ▸ st_137_ok
            · 
              by_cases h44 : i < 139
              · exact (by omega : 138 = i) ▸ st_138_ok
              · exact (by omega : 139 = i) ▸ st_139_ok
        · 
          by_cases h45 : i < 143
          · 
            by_cases h46 : i < 141
            · exact (by omega : 140 = i) ▸ st_140_ok
            · 
              by_cases h47 : i < 142
              · exact (by omega : 141 = i) ▸ st_141_ok
              · exact (by omega : 142 = i) ▸ st_142_ok
          · 
            by_cases h48 : i < 145
            · 
              by_cases h49 : i < 144
              · exact (by omega : 143 = i) ▸ st_143_ok
              · exact (by omega : 144 = i) ▸ st_144_ok
            · 
              by_cases h50 : i < 146
              · exact (by omega : 145 = i) ▸ st_145_ok
              · exact (by omega : 146 = i) ▸ st_146_ok
  · 
    by_cases h51 : i < 172
    · 
      by_cases h52 : i < 159
      · 
        by_cases h53 : i < 153
        · 
          by_cases h54 : i < 150
          · 
            by_cases h55 : i < 148
            · exact (by omega : 147 = i) ▸ st_147_ok
            · 
              by_cases h56 : i < 149
              · exact (by omega : 148 = i) ▸ st_148_ok
              · exact (by omega : 149 = i) ▸ st_149_ok
          · 
            by_cases h57 : i < 151
            · exact (by omega : 150 = i) ▸ st_150_ok
            · 
              by_cases h58 : i < 152
              · exact (by omega : 151 = i) ▸ st_151_ok
              · exact (by omega : 152 = i) ▸ st_152_ok
        · 
          by_cases h59 : i < 156
          · 
            by_cases h60 : i < 154
            · exact (by omega : 153 = i) ▸ st_153_ok
            · 
              by_cases h61 : i < 155
              · exact (by omega : 154 = i) ▸ st_154_ok
              · exact (by omega : 155 = i) ▸ st_155_ok
          · 
            by_cases h62 : i < 157
            · exact (by omega : 156 = i) ▸ st_156_ok
            · 
              by_cases h63 : i < 158
              · exact (by omega : 157 = i) ▸ st_157_ok
              · exact (by omega : 158 = i) ▸ st_158_ok
      · 
        by_cases h64 : i < 165
        · 
          by_cases h65 : i < 162
          · 
            by_cases h66 : i < 160
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 160; omega)
            · 
              by_cases h67 : i < 161
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 161; omega)
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 162; omega)
          · 
            by_cases h68 : i < 163
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 163; omega)
            · 
              by_cases h69 : i < 164
              · exact (by omega : 163 = i) ▸ st_163_ok
              · exact (by omega : 164 = i) ▸ st_164_ok
        · 
          by_cases h70 : i < 168
          · 
            by_cases h71 : i < 166
            · exact (by omega : 165 = i) ▸ st_165_ok
            · 
              by_cases h72 : i < 167
              · exact (by omega : 166 = i) ▸ st_166_ok
              · exact (by omega : 167 = i) ▸ st_167_ok
          · 
            by_cases h73 : i < 170
            · 
              by_cases h74 : i < 169
              · exact (by omega : 168 = i) ▸ st_168_ok
              · exact (by omega : 169 = i) ▸ st_169_ok
            · 
              by_cases h75 : i < 171
              · exact (by omega : 170 = i) ▸ st_170_ok
              · exact (by omega : 171 = i) ▸ st_171_ok
    · 
      by_cases h76 : i < 188
      · 
        by_cases h77 : i < 178
        · 
          by_cases h78 : i < 175
          · 
            by_cases h79 : i < 173
            · exact (by omega : 172 = i) ▸ st_172_ok
            · 
              by_cases h80 : i < 174
              · exact (by omega : 173 = i) ▸ st_173_ok
              · exact (by omega : 174 = i) ▸ st_174_ok
          · 
            by_cases h81 : i < 176
            · exact (by omega : 175 = i) ▸ st_175_ok
            · 
              by_cases h82 : i < 177
              · exact (by omega : 176 = i) ▸ st_176_ok
              · exact (by omega : 177 = i) ▸ st_177_ok
        · 
          by_cases h83 : i < 183
          · 
            by_cases h84 : i < 179
            · exact (by omega : 178 = i) ▸ st_178_ok
            · 
              by_cases h85 : i < 181
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 181; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 183; omega)
          · 
            by_cases h86 : i < 186
            · 
              by_cases h87 : i < 185
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 185; omega)
              · exact (by omega : 185 = i) ▸ st_185_ok
            · 
              by_cases h88 : i < 187
              · exact (by omega : 186 = i) ▸ st_186_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 188; omega)
      · 
        by_cases h89 : i < 199
        · 
          by_cases h90 : i < 193
          · 
            by_cases h91 : i < 189
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 189; omega)
            · 
              by_cases h92 : i < 190
              · exact (by omega : 189 = i) ▸ st_189_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 193; omega)
          · 
            by_cases h93 : i < 194
            · exact (by omega : 193 = i) ▸ st_193_ok
            · 
              by_cases h94 : i < 196
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 196; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 199; omega)
        · 
          by_cases h95 : i < 203
          · 
            by_cases h96 : i < 201
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 201; omega)
            · 
              by_cases h97 : i < 202
              · exact (by omega : 201 = i) ▸ st_201_ok
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 203; omega)
          · 
            by_cases h98 : i < 205
            · 
              by_cases h99 : i < 204
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 204; omega)
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 205; omega)
            · 
              by_cases h100 : i < 207
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 207; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 208; omega)

end SigmaS1P1

end XYXAvoid
