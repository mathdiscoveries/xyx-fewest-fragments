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
# Pure-Kernel `W_sigma` Verification Part 30 for `S1` (states 2116..2139)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P30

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

private def st_2116 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T])] 3)
private def lst_2116 : SState := ⟨st_2116.frags, setBit4 st_2116.lmask 2⟩
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2116 A0 0 F 3 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 5 d1_tl = true := rfl
private def d2 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl lst_2116 ((A0.setP 0 2).setS 1 4) d2 = true := rfl
private def d1_l4 : List DesubTree := d2 :: d1_tl
private theorem d1_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 4 d1_l4 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl lst_2116 ((A0.setP 0 2).setS 1 3) d3 = true := rfl
private def d1_l3 : List DesubTree := d3 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d3_ok d1_l4_ok
private def d4 : DesubTree := (DG 2 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl lst_2116 ((A0.setP 0 2).setS 1 2) d4 = true := rfl
private def d1_l2 : List DesubTree := d4 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d4_ok d1_l3_ok
private def d5 : DesubTree := (DG 2 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl lst_2116 ((A0.setP 0 2).setS 1 1) d5 = true := rfl
private def d1_l1 : List DesubTree := d5 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d5_ok d1_l2_ok
private def d6 : DesubTree := (DG 2 0)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl lst_2116 ((A0.setP 0 2).setS 1 0) d6 = true := rfl
private def d1_l0 : List DesubTree := d6 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2116 (A0.setP 0 2) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d6_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl lst_2116 (A0.setP 0 2) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l2 : List DesubTree := d1 :: d0_tl
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2116 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d7 : DesubTree := (DR 0)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl lst_2116 (A0.setP 0 1) d7 = true := rfl
private def d0_l1 : List DesubTree := d7 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2116 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d7_ok d0_l2_ok
private def d8 : DesubTree := (DR 0)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl lst_2116 (A0.setP 0 0) d8 = true := rfl
private def d0_l0 : List DesubTree := d8 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2116 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d8_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl lst_2116 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def t10 : ShortTree := (PR 8 0)
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F] t10 = true := rfl
private def h12 : HereWit := (DF 8)
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T] h12 = true := rfl
private def h14 : HereWit := (DF 3)
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_2116 2 [F,T] h14 = true := rfl
private def h16 : HereWit := (DF 8)
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_2116 2 [F,F,T] h16 = true := rfl
private def t17 : ShortTree := PF
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,F,F,T] t17 = true := rfl
private def h19 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T,F,F,T] h19 = true := rfl
private def t20 : ShortTree := (PR 8 0)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T,F,F,T] t20 = true := rfl
private def h22 : HereWit := (DF 3)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T,T,F,F,T] h22 = true := rfl
private def t23 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF))) (PR 8 0))
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T,T,F,F,T] t23 = true := rfl
private def t24 : ShortTree := PF
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T,T,F,F,T] t24 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T,F,F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,F,F,T] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,F,T] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t25 : ShortTree := (PR 3 2)
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,F,T] t25 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t25
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t25_ok
private def h27 : HereWit := (DF 3)
private theorem h27_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T,T] h27 = true := rfl
private def h29 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_2116 2 [F,T,T] h29 = true := rfl
private def t30 : ShortTree := (PR 8 0)
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,F,T,T] t30 = true := rfl
private def h32 : HereWit := (DF 3)
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T,F,T,T] h32 = true := rfl
private def h34 : HereWit := (DF 3)
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_2116 2 [F,T,F,T,T] h34 = true := rfl
private def h36 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_2116 2 [F,F,T,F,T,T] h36 = true := rfl
private def t37 : ShortTree := PF
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,F,F,T,F,T,T] t37 = true := rfl
private def h39 : HereWit := (DF 8)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_2116 2 [T,F,F,T,F,T,T] h39 = true := rfl
private def t40 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 3)) (SL (DF 3)) PF))) PF)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T,F,F,T,F,T,T] t40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF) PF)) PF)
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T,F,F,T,F,T,T] t41 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,F,F,T,F,T,T] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,F,T,F,T,T] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,F,T,F,T,T] t42 = true := rfl
private def t33 : ShortTree := SN (some h34) t35 t42
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T,F,T,T] t33 = true := checkShortTree_node_of h34_ok t35_ok t42_ok
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T,F,T,T] t43 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t43
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,F,T,T] t31 = true := checkShortTree_node_of h32_ok t33_ok t43_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [F,T,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T,T] t44 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t44
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T,T] t26 = true := checkShortTree_node_of h27_ok t28_ok t44_ok
private def t11 : ShortTree := SN (some h12) t13 t26
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [T] t11 = true := checkShortTree_node_of h12_ok t13_ok t26_ok
private def t9 : ShortTree := SN none t10 t11
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2116 2 F [] t9 = true := checkShortTree_node_of rfl t10_ok t11_ok
private theorem st_2116_ok : ∃ st mv, certSigmaS1Tbl.get 2116 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2116) (mv := MF 2 F (LD d0) t9) rfl (checkSigmaMove_freeze_of rfl d0_ok t9_ok)

private def st_2117 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T])] 3)
private def h47 : HereWit := (DF 8)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_2117 2 [F] h47 = true := rfl
private def t48 : ShortTree := (PR 3 2)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [F,F] t48 = true := rfl
private def h50 : HereWit := (DF 8)
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_2117 2 [T,F] h50 = true := rfl
private def t51 : ShortTree := (PR 8 0)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [F,T,F] t51 = true := rfl
private def h53 : HereWit := (DF 3)
private theorem h53_ok : checkHereWit certSigmaS1Tbl st_2117 2 [T,T,F] h53 = true := rfl
private def h55 : HereWit := (DF 8)
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_2117 2 [F,T,T,F] h55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 8)) PF (SN (some (HS (SW 2578 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 8)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2579 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF)) PF)))
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [F,F,T,T,F] t56 = true := rfl
private def t57 : ShortTree := (PR 8 0)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [T,F,T,T,F] t57 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [F,T,T,F] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [T,T,T,F] t58 = true := rfl
private def t52 : ShortTree := SN (some h53) t54 t58
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [T,T,F] t52 = true := checkShortTree_node_of h53_ok t54_ok t58_ok
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t59 : ShortTree := (PR 8 0)
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [T] t59 = true := rfl
private def t45 : ShortTree := SN none t46 t59
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2117 2 F [] t45 = true := checkShortTree_node_of rfl t46_ok t59_ok
private theorem st_2117_ok : ∃ st mv, certSigmaS1Tbl.get 2117 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2117) (mv := MF 2 F (LS (SW 2577 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def st_2118 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t60 : ShortTree := (SN none (SN (some (DF 5)) (PR 4 2) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (HS (SW 2581 0 0 0 0 [0,1,2,4,3]))) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2582 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_2118 1 F [] t60 = true := rfl
private theorem st_2118_ok : ∃ st mv, certSigmaS1Tbl.get 2118 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2118) (mv := MF 1 F (LS (SW 2580 1 0 0 0 [5,6,0,1,4,2,3])) t60) rfl (checkSigmaMove_freeze_of rfl rfl t60_ok)

private def st_2119 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def t61 : ShortTree := (SN none (SN (some (DF 8)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 2584 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2585 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0))
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_2119 2 F [] t61 = true := rfl
private theorem st_2119_ok : ∃ st mv, certSigmaS1Tbl.get 2119 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2119) (mv := MF 2 F (LS (SW 2583 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t61) rfl (checkSigmaMove_freeze_of rfl rfl t61_ok)

private def st_2120 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 7)
private def h64 : HereWit := (HS (SW 2715 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F] h64 = true := rfl
private def h66_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T]] [] [T])] 7)
private def d67_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 6 d67_tl = true := rfl
private def d68 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 5) d68 = true := rfl
private def d67_l5 : List DesubTree := d68 :: d67_tl
private theorem d67_l5_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 5 d67_l5 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 4) d69 = true := rfl
private def d67_l4 : List DesubTree := d69 :: d67_l5
private theorem d67_l4_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 4 d67_l4 = true := checkDesubChildren_cons_of d69_ok d67_l5_ok
private def d70 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 3) d70 = true := rfl
private def d67_l3 : List DesubTree := d70 :: d67_l4
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 3 d67_l3 = true := checkDesubChildren_cons_of d70_ok d67_l4_ok
private def d71_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d71_tl_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 5 d71_tl = true := rfl
private def d72 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d72_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setP 0 2).setS 1 4) d72 = true := rfl
private def d71_l4 : List DesubTree := d72 :: d71_tl
private theorem d71_l4_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 4 d71_l4 = true := checkDesubChildren_cons_of d72_ok d71_tl_ok
private def d73 : DesubTree := (DG 0 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setP 0 2).setS 1 3) d73 = true := rfl
private def d71_l3 : List DesubTree := d73 :: d71_l4
private theorem d71_l3_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 3 d71_l3 = true := checkDesubChildren_cons_of d73_ok d71_l4_ok
private def d74 : DesubTree := (DG 0 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setP 0 2).setS 1 2) d74 = true := rfl
private def d71_l2 : List DesubTree := d74 :: d71_l3
private theorem d71_l2_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 2 d71_l2 = true := checkDesubChildren_cons_of d74_ok d71_l3_ok
private def d75 : DesubTree := (DG 0 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setP 0 2).setS 1 1) d75 = true := rfl
private def d71_l1 : List DesubTree := d75 :: d71_l2
private theorem d71_l1_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 1 d71_l1 = true := checkDesubChildren_cons_of d75_ok d71_l2_ok
private def d76 : DesubTree := (DG 0 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setP 0 2).setS 1 0) d76 = true := rfl
private def d71_l0 : List DesubTree := d76 :: d71_l1
private theorem d71_l0_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setP 0 2) 1 T 0 d71_l0 = true := checkDesubChildren_cons_of d76_ok d71_l1_ok
private def d71 : DesubTree := BS 1 d71_l0
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 2) d71 = true := checkDesubTree_branchS_of rfl d71_l0_ok
private def d67_l2 : List DesubTree := d71 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 2 d67_l2 = true := checkDesubChildren_cons_of d71_ok d67_l3_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 1) d77 = true := rfl
private def d67_l1 : List DesubTree := d77 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 1 d67_l1 = true := checkDesubChildren_cons_of d77_ok d67_l2_ok
private def d78 : DesubTree := (DR 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setP 0 0) d78 = true := rfl
private def d67_l0 : List DesubTree := d78 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 F 0 d67_l0 = true := checkDesubChildren_cons_of d78_ok d67_l1_ok
private def d67 : DesubTree := BP 0 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h66_st A0 d67 = true := checkDesubTree_branchP_of rfl d67_l0_ok
private def h66 : HereWit := HD d67
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F] h66 = true := checkHereWit_deadDesub_of (st' := h66_st) rfl d67_ok
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,F] t79 = true := rfl
private def h81_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T]] [] [T])] 7)
private def d82_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d82_tl_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 6 d82_tl = true := rfl
private def d83 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 5) d83 = true := rfl
private def d82_l5 : List DesubTree := d83 :: d82_tl
private theorem d82_l5_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 5 d82_l5 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d84 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 4) d84 = true := rfl
private def d82_l4 : List DesubTree := d84 :: d82_l5
private theorem d82_l4_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 4 d82_l4 = true := checkDesubChildren_cons_of d84_ok d82_l5_ok
private def d85 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 3) d85 = true := rfl
private def d82_l3 : List DesubTree := d85 :: d82_l4
private theorem d82_l3_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 3 d82_l3 = true := checkDesubChildren_cons_of d85_ok d82_l4_ok
private def d86_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 5 d86_tl = true := rfl
private def d87 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setP 0 2).setS 1 4) d87 = true := rfl
private def d86_l4 : List DesubTree := d87 :: d86_tl
private theorem d86_l4_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 4 d86_l4 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d88 : DesubTree := (DG 0 0)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setP 0 2).setS 1 3) d88 = true := rfl
private def d86_l3 : List DesubTree := d88 :: d86_l4
private theorem d86_l3_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 3 d86_l3 = true := checkDesubChildren_cons_of d88_ok d86_l4_ok
private def d89 : DesubTree := (DG 0 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setP 0 2).setS 1 2) d89 = true := rfl
private def d86_l2 : List DesubTree := d89 :: d86_l3
private theorem d86_l2_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 2 d86_l2 = true := checkDesubChildren_cons_of d89_ok d86_l3_ok
private def d90 : DesubTree := (DG 0 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setP 0 2).setS 1 1) d90 = true := rfl
private def d86_l1 : List DesubTree := d90 :: d86_l2
private theorem d86_l1_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 1 d86_l1 = true := checkDesubChildren_cons_of d90_ok d86_l2_ok
private def d91 : DesubTree := (DG 0 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setP 0 2).setS 1 0) d91 = true := rfl
private def d86_l0 : List DesubTree := d91 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setP 0 2) 1 T 0 d86_l0 = true := checkDesubChildren_cons_of d91_ok d86_l1_ok
private def d86 : DesubTree := BS 1 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 2) d86 = true := checkDesubTree_branchS_of rfl d86_l0_ok
private def d82_l2 : List DesubTree := d86 :: d82_l3
private theorem d82_l2_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 2 d82_l2 = true := checkDesubChildren_cons_of d86_ok d82_l3_ok
private def d92 : DesubTree := (DR 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 1) d92 = true := rfl
private def d82_l1 : List DesubTree := d92 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 1 d82_l1 = true := checkDesubChildren_cons_of d92_ok d82_l2_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setP 0 0) d93 = true := rfl
private def d82_l0 : List DesubTree := d93 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 F 0 d82_l0 = true := checkDesubChildren_cons_of d93_ok d82_l1_ok
private def d82 : DesubTree := BP 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h81_st A0 d82 = true := checkDesubTree_branchP_of rfl d82_l0_ok
private def h81 : HereWit := HD d82
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T] h81 = true := checkHereWit_deadDesub_of (st' := h81_st) rfl d82_ok
private def h95_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T]] [] [T])] 7)
private def d96_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d96_tl_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 6 d96_tl = true := rfl
private def d97 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 5) d97 = true := rfl
private def d96_l5 : List DesubTree := d97 :: d96_tl
private theorem d96_l5_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 5 d96_l5 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d98 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 4) d98 = true := rfl
private def d96_l4 : List DesubTree := d98 :: d96_l5
private theorem d96_l4_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 4 d96_l4 = true := checkDesubChildren_cons_of d98_ok d96_l5_ok
private def d99 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 3) d99 = true := rfl
private def d96_l3 : List DesubTree := d99 :: d96_l4
private theorem d96_l3_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 3 d96_l3 = true := checkDesubChildren_cons_of d99_ok d96_l4_ok
private def d100_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d100_tl_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 5 d100_tl = true := rfl
private def d101 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d101_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setP 0 2).setS 1 4) d101 = true := rfl
private def d100_l4 : List DesubTree := d101 :: d100_tl
private theorem d100_l4_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 4 d100_l4 = true := checkDesubChildren_cons_of d101_ok d100_tl_ok
private def d102 : DesubTree := (DG 0 0)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setP 0 2).setS 1 3) d102 = true := rfl
private def d100_l3 : List DesubTree := d102 :: d100_l4
private theorem d100_l3_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 3 d100_l3 = true := checkDesubChildren_cons_of d102_ok d100_l4_ok
private def d103 : DesubTree := (DG 0 0)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setP 0 2).setS 1 2) d103 = true := rfl
private def d100_l2 : List DesubTree := d103 :: d100_l3
private theorem d100_l2_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 2 d100_l2 = true := checkDesubChildren_cons_of d103_ok d100_l3_ok
private def d104 : DesubTree := (DG 0 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setP 0 2).setS 1 1) d104 = true := rfl
private def d100_l1 : List DesubTree := d104 :: d100_l2
private theorem d100_l1_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 1 d100_l1 = true := checkDesubChildren_cons_of d104_ok d100_l2_ok
private def d105 : DesubTree := (DG 0 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setP 0 2).setS 1 0) d105 = true := rfl
private def d100_l0 : List DesubTree := d105 :: d100_l1
private theorem d100_l0_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setP 0 2) 1 T 0 d100_l0 = true := checkDesubChildren_cons_of d105_ok d100_l1_ok
private def d100 : DesubTree := BS 1 d100_l0
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 2) d100 = true := checkDesubTree_branchS_of rfl d100_l0_ok
private def d96_l2 : List DesubTree := d100 :: d96_l3
private theorem d96_l2_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 2 d96_l2 = true := checkDesubChildren_cons_of d100_ok d96_l3_ok
private def d106 : DesubTree := (DR 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 1) d106 = true := rfl
private def d96_l1 : List DesubTree := d106 :: d96_l2
private theorem d96_l1_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 1 d96_l1 = true := checkDesubChildren_cons_of d106_ok d96_l2_ok
private def d107 : DesubTree := (DR 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setP 0 0) d107 = true := rfl
private def d96_l0 : List DesubTree := d107 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 F 0 d96_l0 = true := checkDesubChildren_cons_of d107_ok d96_l1_ok
private def d96 : DesubTree := BP 0 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h95_st A0 d96 = true := checkDesubTree_branchP_of rfl d96_l0_ok
private def h95 : HereWit := HD d96
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F] h95 = true := checkHereWit_deadDesub_of (st' := h95_st) rfl d96_ok
private def h109_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T]] [] [T])] 7)
private def d110_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 6 d110_tl = true := rfl
private def d111 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 5) d111 = true := rfl
private def d110_l5 : List DesubTree := d111 :: d110_tl
private theorem d110_l5_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 5 d110_l5 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 4) d112 = true := rfl
private def d110_l4 : List DesubTree := d112 :: d110_l5
private theorem d110_l4_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 4 d110_l4 = true := checkDesubChildren_cons_of d112_ok d110_l5_ok
private def d113 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 3) d113 = true := rfl
private def d110_l3 : List DesubTree := d113 :: d110_l4
private theorem d110_l3_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 3 d110_l3 = true := checkDesubChildren_cons_of d113_ok d110_l4_ok
private def d114_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 5 d114_tl = true := rfl
private def d115 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d115_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setP 0 2).setS 1 4) d115 = true := rfl
private def d114_l4 : List DesubTree := d115 :: d114_tl
private theorem d114_l4_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 4 d114_l4 = true := checkDesubChildren_cons_of d115_ok d114_tl_ok
private def d116 : DesubTree := (DG 0 0)
private theorem d116_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setP 0 2).setS 1 3) d116 = true := rfl
private def d114_l3 : List DesubTree := d116 :: d114_l4
private theorem d114_l3_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 3 d114_l3 = true := checkDesubChildren_cons_of d116_ok d114_l4_ok
private def d117 : DesubTree := (DG 0 0)
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setP 0 2).setS 1 2) d117 = true := rfl
private def d114_l2 : List DesubTree := d117 :: d114_l3
private theorem d114_l2_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 2 d114_l2 = true := checkDesubChildren_cons_of d117_ok d114_l3_ok
private def d118 : DesubTree := (DG 0 0)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setP 0 2).setS 1 1) d118 = true := rfl
private def d114_l1 : List DesubTree := d118 :: d114_l2
private theorem d114_l1_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 1 d114_l1 = true := checkDesubChildren_cons_of d118_ok d114_l2_ok
private def d119 : DesubTree := (DG 0 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setP 0 2).setS 1 0) d119 = true := rfl
private def d114_l0 : List DesubTree := d119 :: d114_l1
private theorem d114_l0_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setP 0 2) 1 T 0 d114_l0 = true := checkDesubChildren_cons_of d119_ok d114_l1_ok
private def d114 : DesubTree := BS 1 d114_l0
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 2) d114 = true := checkDesubTree_branchS_of rfl d114_l0_ok
private def d110_l2 : List DesubTree := d114 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 2 d110_l2 = true := checkDesubChildren_cons_of d114_ok d110_l3_ok
private def d120 : DesubTree := (DR 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 1) d120 = true := rfl
private def d110_l1 : List DesubTree := d120 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 1 d110_l1 = true := checkDesubChildren_cons_of d120_ok d110_l2_ok
private def d121 : DesubTree := (DR 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setP 0 0) d121 = true := rfl
private def d110_l0 : List DesubTree := d121 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 F 0 d110_l0 = true := checkDesubChildren_cons_of d121_ok d110_l1_ok
private def d110 : DesubTree := BP 0 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h109_st A0 d110 = true := checkDesubTree_branchP_of rfl d110_l0_ok
private def h109 : HereWit := HD d110
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F] h109 = true := checkHereWit_deadDesub_of (st' := h109_st) rfl d110_ok
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,F] t122 = true := rfl
private def h124 : HereWit := (HS (SW 2587 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T] h124 = true := rfl
private def h126_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d127_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d127_tl_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 6 d127_tl = true := rfl
private def d128 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 5) d128 = true := rfl
private def d127_l5 : List DesubTree := d128 :: d127_tl
private theorem d127_l5_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 5 d127_l5 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d129 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 4) d129 = true := rfl
private def d127_l4 : List DesubTree := d129 :: d127_l5
private theorem d127_l4_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 4 d127_l4 = true := checkDesubChildren_cons_of d129_ok d127_l5_ok
private def d130 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 3) d130 = true := rfl
private def d127_l3 : List DesubTree := d130 :: d127_l4
private theorem d127_l3_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 3 d127_l3 = true := checkDesubChildren_cons_of d130_ok d127_l4_ok
private def d131_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d131_tl_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 5 d131_tl = true := rfl
private def d132 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setP 0 2).setS 1 4) d132 = true := rfl
private def d131_l4 : List DesubTree := d132 :: d131_tl
private theorem d131_l4_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 4 d131_l4 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d133 : DesubTree := (DG 0 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setP 0 2).setS 1 3) d133 = true := rfl
private def d131_l3 : List DesubTree := d133 :: d131_l4
private theorem d131_l3_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 3 d131_l3 = true := checkDesubChildren_cons_of d133_ok d131_l4_ok
private def d134 : DesubTree := (DG 0 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setP 0 2).setS 1 2) d134 = true := rfl
private def d131_l2 : List DesubTree := d134 :: d131_l3
private theorem d131_l2_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 2 d131_l2 = true := checkDesubChildren_cons_of d134_ok d131_l3_ok
private def d135 : DesubTree := (DG 0 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setP 0 2).setS 1 1) d135 = true := rfl
private def d131_l1 : List DesubTree := d135 :: d131_l2
private theorem d131_l1_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 1 d131_l1 = true := checkDesubChildren_cons_of d135_ok d131_l2_ok
private def d136 : DesubTree := (DG 0 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setP 0 2).setS 1 0) d136 = true := rfl
private def d131_l0 : List DesubTree := d136 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setP 0 2) 1 T 0 d131_l0 = true := checkDesubChildren_cons_of d136_ok d131_l1_ok
private def d131 : DesubTree := BS 1 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 2) d131 = true := checkDesubTree_branchS_of rfl d131_l0_ok
private def d127_l2 : List DesubTree := d131 :: d127_l3
private theorem d127_l2_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 2 d127_l2 = true := checkDesubChildren_cons_of d131_ok d127_l3_ok
private def d137 : DesubTree := (DR 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 1) d137 = true := rfl
private def d127_l1 : List DesubTree := d137 :: d127_l2
private theorem d127_l1_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 1 d127_l1 = true := checkDesubChildren_cons_of d137_ok d127_l2_ok
private def d138 : DesubTree := (DR 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setP 0 0) d138 = true := rfl
private def d127_l0 : List DesubTree := d138 :: d127_l1
private theorem d127_l0_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 F 0 d127_l0 = true := checkDesubChildren_cons_of d138_ok d127_l1_ok
private def d127 : DesubTree := BP 0 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h126_st A0 d127 = true := checkDesubTree_branchP_of rfl d127_l0_ok
private def h126 : HereWit := HD d127
private theorem h126_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,F] h126 = true := checkHereWit_deadDesub_of (st' := h126_st) rfl d127_ok
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,F] t139 = true := rfl
private def h141_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [T])] 7)
private def d142_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d142_tl_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 6 d142_tl = true := rfl
private def d143 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 5) d143 = true := rfl
private def d142_l5 : List DesubTree := d143 :: d142_tl
private theorem d142_l5_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 5 d142_l5 = true := checkDesubChildren_cons_of d143_ok d142_tl_ok
private def d144 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 4) d144 = true := rfl
private def d142_l4 : List DesubTree := d144 :: d142_l5
private theorem d142_l4_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 4 d142_l4 = true := checkDesubChildren_cons_of d144_ok d142_l5_ok
private def d145 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 3) d145 = true := rfl
private def d142_l3 : List DesubTree := d145 :: d142_l4
private theorem d142_l3_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 3 d142_l3 = true := checkDesubChildren_cons_of d145_ok d142_l4_ok
private def d146_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 5 d146_tl = true := rfl
private def d147 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setP 0 2).setS 1 4) d147 = true := rfl
private def d146_l4 : List DesubTree := d147 :: d146_tl
private theorem d146_l4_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 4 d146_l4 = true := checkDesubChildren_cons_of d147_ok d146_tl_ok
private def d148 : DesubTree := (DG 0 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setP 0 2).setS 1 3) d148 = true := rfl
private def d146_l3 : List DesubTree := d148 :: d146_l4
private theorem d146_l3_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 3 d146_l3 = true := checkDesubChildren_cons_of d148_ok d146_l4_ok
private def d149 : DesubTree := (DG 0 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setP 0 2).setS 1 2) d149 = true := rfl
private def d146_l2 : List DesubTree := d149 :: d146_l3
private theorem d146_l2_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 2 d146_l2 = true := checkDesubChildren_cons_of d149_ok d146_l3_ok
private def d150 : DesubTree := (DG 0 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setP 0 2).setS 1 1) d150 = true := rfl
private def d146_l1 : List DesubTree := d150 :: d146_l2
private theorem d146_l1_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 1 d146_l1 = true := checkDesubChildren_cons_of d150_ok d146_l2_ok
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setP 0 2).setS 1 0) d151 = true := rfl
private def d146_l0 : List DesubTree := d151 :: d146_l1
private theorem d146_l0_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setP 0 2) 1 T 0 d146_l0 = true := checkDesubChildren_cons_of d151_ok d146_l1_ok
private def d146 : DesubTree := BS 1 d146_l0
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 2) d146 = true := checkDesubTree_branchS_of rfl d146_l0_ok
private def d142_l2 : List DesubTree := d146 :: d142_l3
private theorem d142_l2_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 2 d142_l2 = true := checkDesubChildren_cons_of d146_ok d142_l3_ok
private def d152 : DesubTree := (DR 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 1) d152 = true := rfl
private def d142_l1 : List DesubTree := d152 :: d142_l2
private theorem d142_l1_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 1 d142_l1 = true := checkDesubChildren_cons_of d152_ok d142_l2_ok
private def d153 : DesubTree := (DR 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setP 0 0) d153 = true := rfl
private def d142_l0 : List DesubTree := d153 :: d142_l1
private theorem d142_l0_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 F 0 d142_l0 = true := checkDesubChildren_cons_of d153_ok d142_l1_ok
private def d142 : DesubTree := BP 0 d142_l0
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h141_st A0 d142 = true := checkDesubTree_branchP_of rfl d142_l0_ok
private def h141 : HereWit := HD d142
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,F,T] h141 = true := checkHereWit_deadDesub_of (st' := h141_st) rfl d142_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,F] t154 = true := rfl
private def h156 : HereWit := (DF 2)
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,F,T,T] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,F,T,T,F] h158 = true := rfl
private def h160_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d161_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d161_tl_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 6 d161_tl = true := rfl
private def d162 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 5) d162 = true := rfl
private def d161_l5 : List DesubTree := d162 :: d161_tl
private theorem d161_l5_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 5 d161_l5 = true := checkDesubChildren_cons_of d162_ok d161_tl_ok
private def d163 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d163_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 4) d163 = true := rfl
private def d161_l4 : List DesubTree := d163 :: d161_l5
private theorem d161_l4_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 4 d161_l4 = true := checkDesubChildren_cons_of d163_ok d161_l5_ok
private def d164 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d164_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 3) d164 = true := rfl
private def d161_l3 : List DesubTree := d164 :: d161_l4
private theorem d161_l3_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 3 d161_l3 = true := checkDesubChildren_cons_of d164_ok d161_l4_ok
private def d165_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 5 d165_tl = true := rfl
private def d166 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setP 0 2).setS 1 4) d166 = true := rfl
private def d165_l4 : List DesubTree := d166 :: d165_tl
private theorem d165_l4_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 4 d165_l4 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d167 : DesubTree := (DG 0 0)
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setP 0 2).setS 1 3) d167 = true := rfl
private def d165_l3 : List DesubTree := d167 :: d165_l4
private theorem d165_l3_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 3 d165_l3 = true := checkDesubChildren_cons_of d167_ok d165_l4_ok
private def d168 : DesubTree := (DG 0 0)
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setP 0 2).setS 1 2) d168 = true := rfl
private def d165_l2 : List DesubTree := d168 :: d165_l3
private theorem d165_l2_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 2 d165_l2 = true := checkDesubChildren_cons_of d168_ok d165_l3_ok
private def d169 : DesubTree := (DG 0 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setP 0 2).setS 1 1) d169 = true := rfl
private def d165_l1 : List DesubTree := d169 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 1 d165_l1 = true := checkDesubChildren_cons_of d169_ok d165_l2_ok
private def d170 : DesubTree := (DG 0 0)
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setP 0 2).setS 1 0) d170 = true := rfl
private def d165_l0 : List DesubTree := d170 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setP 0 2) 1 T 0 d165_l0 = true := checkDesubChildren_cons_of d170_ok d165_l1_ok
private def d165 : DesubTree := BS 1 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 2) d165 = true := checkDesubTree_branchS_of rfl d165_l0_ok
private def d161_l2 : List DesubTree := d165 :: d161_l3
private theorem d161_l2_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 2 d161_l2 = true := checkDesubChildren_cons_of d165_ok d161_l3_ok
private def d171 : DesubTree := (DR 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 1) d171 = true := rfl
private def d161_l1 : List DesubTree := d171 :: d161_l2
private theorem d161_l1_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 1 d161_l1 = true := checkDesubChildren_cons_of d171_ok d161_l2_ok
private def d172 : DesubTree := (DR 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setP 0 0) d172 = true := rfl
private def d161_l0 : List DesubTree := d172 :: d161_l1
private theorem d161_l0_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 F 0 d161_l0 = true := checkDesubChildren_cons_of d172_ok d161_l1_ok
private def d161 : DesubTree := BP 0 d161_l0
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h160_st A0 d161 = true := checkDesubTree_branchP_of rfl d161_l0_ok
private def h160 : HereWit := HD d161
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,F,T,T,F,F] h160 = true := checkHereWit_deadDesub_of (st' := h160_st) rfl d161_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t173 = true := rfl
private def t174 : ShortTree := (SL (HS (SW 2588 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t174 = true := rfl
private def t159 : ShortTree := SN (some h160) t173 t174
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,F,F] t159 = true := checkShortTree_node_of h160_ok t173_ok t174_ok
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,F,T] t175 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t175
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t175_ok
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T,T] t176 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t176
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t176_ok
private def t140 : ShortTree := SN (some h141) t154 t155
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F,T] t140 = true := checkShortTree_node_of h141_ok t154_ok t155_ok
private def t125 : ShortTree := SN (some h126) t139 t140
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,F] t125 = true := checkShortTree_node_of h126_ok t139_ok t140_ok
private def h178 : HereWit := (DF 2)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T] h178 = true := rfl
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T,F] h180 = true := rfl
private def h182_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d183_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d183_tl_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 6 d183_tl = true := rfl
private def d184 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 5) d184 = true := rfl
private def d183_l5 : List DesubTree := d184 :: d183_tl
private theorem d183_l5_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 5 d183_l5 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d185 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 4) d185 = true := rfl
private def d183_l4 : List DesubTree := d185 :: d183_l5
private theorem d183_l4_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 4 d183_l4 = true := checkDesubChildren_cons_of d185_ok d183_l5_ok
private def d186 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 3) d186 = true := rfl
private def d183_l3 : List DesubTree := d186 :: d183_l4
private theorem d183_l3_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 3 d183_l3 = true := checkDesubChildren_cons_of d186_ok d183_l4_ok
private def d187_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 5 d187_tl = true := rfl
private def d188 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setP 0 2).setS 1 4) d188 = true := rfl
private def d187_l4 : List DesubTree := d188 :: d187_tl
private theorem d187_l4_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 4 d187_l4 = true := checkDesubChildren_cons_of d188_ok d187_tl_ok
private def d189 : DesubTree := (DG 0 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setP 0 2).setS 1 3) d189 = true := rfl
private def d187_l3 : List DesubTree := d189 :: d187_l4
private theorem d187_l3_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 3 d187_l3 = true := checkDesubChildren_cons_of d189_ok d187_l4_ok
private def d190 : DesubTree := (DG 0 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setP 0 2).setS 1 2) d190 = true := rfl
private def d187_l2 : List DesubTree := d190 :: d187_l3
private theorem d187_l2_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 2 d187_l2 = true := checkDesubChildren_cons_of d190_ok d187_l3_ok
private def d191 : DesubTree := (DG 0 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setP 0 2).setS 1 1) d191 = true := rfl
private def d187_l1 : List DesubTree := d191 :: d187_l2
private theorem d187_l1_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 1 d187_l1 = true := checkDesubChildren_cons_of d191_ok d187_l2_ok
private def d192 : DesubTree := (DG 0 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setP 0 2).setS 1 0) d192 = true := rfl
private def d187_l0 : List DesubTree := d192 :: d187_l1
private theorem d187_l0_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setP 0 2) 1 T 0 d187_l0 = true := checkDesubChildren_cons_of d192_ok d187_l1_ok
private def d187 : DesubTree := BS 1 d187_l0
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 2) d187 = true := checkDesubTree_branchS_of rfl d187_l0_ok
private def d183_l2 : List DesubTree := d187 :: d183_l3
private theorem d183_l2_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 2 d183_l2 = true := checkDesubChildren_cons_of d187_ok d183_l3_ok
private def d193 : DesubTree := (DR 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 1) d193 = true := rfl
private def d183_l1 : List DesubTree := d193 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 1 d183_l1 = true := checkDesubChildren_cons_of d193_ok d183_l2_ok
private def d194 : DesubTree := (DR 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setP 0 0) d194 = true := rfl
private def d183_l0 : List DesubTree := d194 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 F 0 d183_l0 = true := checkDesubChildren_cons_of d194_ok d183_l1_ok
private def d183 : DesubTree := BP 0 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS1Tbl h182_st A0 d183 = true := checkDesubTree_branchP_of rfl d183_l0_ok
private def h182 : HereWit := HD d183
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T,F,F] h182 = true := checkHereWit_deadDesub_of (st' := h182_st) rfl d183_ok
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,F] t195 = true := rfl
private def h197 : HereWit := (DF 2)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T,F,F,T] h197 = true := rfl
private def h199 : HereWit := (DF 2)
private theorem h199_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T,F,F,T,F] h199 = true := rfl
private def h201_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d202_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 6 d202_tl = true := rfl
private def d203 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 5) d203 = true := rfl
private def d202_l5 : List DesubTree := d203 :: d202_tl
private theorem d202_l5_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 5 d202_l5 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d204 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 4) d204 = true := rfl
private def d202_l4 : List DesubTree := d204 :: d202_l5
private theorem d202_l4_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 4 d202_l4 = true := checkDesubChildren_cons_of d204_ok d202_l5_ok
private def d205 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 3) d205 = true := rfl
private def d202_l3 : List DesubTree := d205 :: d202_l4
private theorem d202_l3_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 3 d202_l3 = true := checkDesubChildren_cons_of d205_ok d202_l4_ok
private def d206_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d206_tl_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 5 d206_tl = true := rfl
private def d207 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setP 0 2).setS 1 4) d207 = true := rfl
private def d206_l4 : List DesubTree := d207 :: d206_tl
private theorem d206_l4_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 4 d206_l4 = true := checkDesubChildren_cons_of d207_ok d206_tl_ok
private def d208 : DesubTree := (DG 0 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setP 0 2).setS 1 3) d208 = true := rfl
private def d206_l3 : List DesubTree := d208 :: d206_l4
private theorem d206_l3_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 3 d206_l3 = true := checkDesubChildren_cons_of d208_ok d206_l4_ok
private def d209 : DesubTree := (DG 0 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setP 0 2).setS 1 2) d209 = true := rfl
private def d206_l2 : List DesubTree := d209 :: d206_l3
private theorem d206_l2_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 2 d206_l2 = true := checkDesubChildren_cons_of d209_ok d206_l3_ok
private def d210 : DesubTree := (DG 0 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setP 0 2).setS 1 1) d210 = true := rfl
private def d206_l1 : List DesubTree := d210 :: d206_l2
private theorem d206_l1_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 1 d206_l1 = true := checkDesubChildren_cons_of d210_ok d206_l2_ok
private def d211 : DesubTree := (DG 0 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setP 0 2).setS 1 0) d211 = true := rfl
private def d206_l0 : List DesubTree := d211 :: d206_l1
private theorem d206_l0_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setP 0 2) 1 T 0 d206_l0 = true := checkDesubChildren_cons_of d211_ok d206_l1_ok
private def d206 : DesubTree := BS 1 d206_l0
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 2) d206 = true := checkDesubTree_branchS_of rfl d206_l0_ok
private def d202_l2 : List DesubTree := d206 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 2 d202_l2 = true := checkDesubChildren_cons_of d206_ok d202_l3_ok
private def d212 : DesubTree := (DR 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 1) d212 = true := rfl
private def d202_l1 : List DesubTree := d212 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 1 d202_l1 = true := checkDesubChildren_cons_of d212_ok d202_l2_ok
private def d213 : DesubTree := (DR 0)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setP 0 0) d213 = true := rfl
private def d202_l0 : List DesubTree := d213 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 F 0 d202_l0 = true := checkDesubChildren_cons_of d213_ok d202_l1_ok
private def d202 : DesubTree := BP 0 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h201_st A0 d202 = true := checkDesubTree_branchP_of rfl d202_l0_ok
private def h201 : HereWit := HD d202
private theorem h201_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,F,T,T,F,F,T,F,F] h201 = true := checkHereWit_deadDesub_of (st' := h201_st) rfl d202_ok
private def t200 : ShortTree := SL h201
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t200 = true := checkShortTree_leaf_of rfl h201_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t214 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t214
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,T,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t214_ok
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,T,T] t215 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t215
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t215_ok
private def t181 : ShortTree := SN (some h182) t195 t196
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,F] t181 = true := checkShortTree_node_of h182_ok t195_ok t196_ok
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F,T] t216 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t216
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t216_ok
private def t217 : ShortTree := PF
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T,T] t217 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t217
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t217_ok
private def t123 : ShortTree := SN (some h124) t125 t177
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t177_ok
private def t108 : ShortTree := SN (some h109) t122 t123
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,F] t108 = true := checkShortTree_node_of h109_ok t122_ok t123_ok
private def h219 : HereWit := (HS (SW 2589 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h219_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T] h219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,F] t220 = true := rfl
private def h222 : HereWit := (DF 2)
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T,T] h222 = true := rfl
private def h224 : HereWit := (DF 2)
private theorem h224_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T,T,F] h224 = true := rfl
private def h226_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d227_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d227_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 6 d227_tl = true := rfl
private def d228 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 5) d228 = true := rfl
private def d227_l5 : List DesubTree := d228 :: d227_tl
private theorem d227_l5_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 5 d227_l5 = true := checkDesubChildren_cons_of d228_ok d227_tl_ok
private def d229 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 4) d229 = true := rfl
private def d227_l4 : List DesubTree := d229 :: d227_l5
private theorem d227_l4_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 4 d227_l4 = true := checkDesubChildren_cons_of d229_ok d227_l5_ok
private def d230 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 3) d230 = true := rfl
private def d227_l3 : List DesubTree := d230 :: d227_l4
private theorem d227_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 3 d227_l3 = true := checkDesubChildren_cons_of d230_ok d227_l4_ok
private def d231_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d231_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 5 d231_tl = true := rfl
private def d232 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 2).setS 1 4) d232 = true := rfl
private def d231_l4 : List DesubTree := d232 :: d231_tl
private theorem d231_l4_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 4 d231_l4 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 2).setS 1 3) d233 = true := rfl
private def d231_l3 : List DesubTree := d233 :: d231_l4
private theorem d231_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 3 d231_l3 = true := checkDesubChildren_cons_of d233_ok d231_l4_ok
private def d234 : DesubTree := (DG 0 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 2).setS 1 2) d234 = true := rfl
private def d231_l2 : List DesubTree := d234 :: d231_l3
private theorem d231_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 2 d231_l2 = true := checkDesubChildren_cons_of d234_ok d231_l3_ok
private def d235 : DesubTree := (DG 0 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 2).setS 1 1) d235 = true := rfl
private def d231_l1 : List DesubTree := d235 :: d231_l2
private theorem d231_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 1 d231_l1 = true := checkDesubChildren_cons_of d235_ok d231_l2_ok
private def d236 : DesubTree := (DG 0 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 2).setS 1 0) d236 = true := rfl
private def d231_l0 : List DesubTree := d236 :: d231_l1
private theorem d231_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 2) 1 T 0 d231_l0 = true := checkDesubChildren_cons_of d236_ok d231_l1_ok
private def d231 : DesubTree := BS 1 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 2) d231 = true := checkDesubTree_branchS_of rfl d231_l0_ok
private def d227_l2 : List DesubTree := d231 :: d227_l3
private theorem d227_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 2 d227_l2 = true := checkDesubChildren_cons_of d231_ok d227_l3_ok
private def d237 : DesubTree := (DR 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 1) d237 = true := rfl
private def d227_l1 : List DesubTree := d237 :: d227_l2
private theorem d227_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 1 d227_l1 = true := checkDesubChildren_cons_of d237_ok d227_l2_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 0) d238 = true := rfl
private def d227_l0 : List DesubTree := d238 :: d227_l1
private theorem d227_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 0 d227_l0 = true := checkDesubChildren_cons_of d238_ok d227_l1_ok
private def d227 : DesubTree := BP 0 d227_l0
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h226_st A0 d227 = true := checkDesubTree_branchP_of rfl d227_l0_ok
private def h226 : HereWit := HD d227
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T,T,F,F] h226 = true := checkHereWit_deadDesub_of (st' := h226_st) rfl d227_ok
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,F] t239 = true := rfl
private def h241_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d242_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 6 d242_tl = true := rfl
private def d243 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 5) d243 = true := rfl
private def d242_l5 : List DesubTree := d243 :: d242_tl
private theorem d242_l5_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 5 d242_l5 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d244 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 4) d244 = true := rfl
private def d242_l4 : List DesubTree := d244 :: d242_l5
private theorem d242_l4_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 4 d242_l4 = true := checkDesubChildren_cons_of d244_ok d242_l5_ok
private def d245 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 3) d245 = true := rfl
private def d242_l3 : List DesubTree := d245 :: d242_l4
private theorem d242_l3_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 3 d242_l3 = true := checkDesubChildren_cons_of d245_ok d242_l4_ok
private def d246_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 5 d246_tl = true := rfl
private def d247 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setP 0 2).setS 1 4) d247 = true := rfl
private def d246_l4 : List DesubTree := d247 :: d246_tl
private theorem d246_l4_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 4 d246_l4 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d248 : DesubTree := (DG 0 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setP 0 2).setS 1 3) d248 = true := rfl
private def d246_l3 : List DesubTree := d248 :: d246_l4
private theorem d246_l3_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 3 d246_l3 = true := checkDesubChildren_cons_of d248_ok d246_l4_ok
private def d249 : DesubTree := (DG 0 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setP 0 2).setS 1 2) d249 = true := rfl
private def d246_l2 : List DesubTree := d249 :: d246_l3
private theorem d246_l2_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 2 d246_l2 = true := checkDesubChildren_cons_of d249_ok d246_l3_ok
private def d250 : DesubTree := (DG 0 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setP 0 2).setS 1 1) d250 = true := rfl
private def d246_l1 : List DesubTree := d250 :: d246_l2
private theorem d246_l1_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 1 d246_l1 = true := checkDesubChildren_cons_of d250_ok d246_l2_ok
private def d251 : DesubTree := (DG 0 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setP 0 2).setS 1 0) d251 = true := rfl
private def d246_l0 : List DesubTree := d251 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setP 0 2) 1 T 0 d246_l0 = true := checkDesubChildren_cons_of d251_ok d246_l1_ok
private def d246 : DesubTree := BS 1 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 2) d246 = true := checkDesubTree_branchS_of rfl d246_l0_ok
private def d242_l2 : List DesubTree := d246 :: d242_l3
private theorem d242_l2_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 2 d242_l2 = true := checkDesubChildren_cons_of d246_ok d242_l3_ok
private def d252 : DesubTree := (DR 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 1) d252 = true := rfl
private def d242_l1 : List DesubTree := d252 :: d242_l2
private theorem d242_l1_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 1 d242_l1 = true := checkDesubChildren_cons_of d252_ok d242_l2_ok
private def d253 : DesubTree := (DR 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setP 0 0) d253 = true := rfl
private def d242_l0 : List DesubTree := d253 :: d242_l1
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 F 0 d242_l0 = true := checkDesubChildren_cons_of d253_ok d242_l1_ok
private def d242 : DesubTree := BP 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h241_st A0 d242 = true := checkDesubTree_branchP_of rfl d242_l0_ok
private def h241 : HereWit := HD d242
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T,T,F,F,T] h241 = true := checkHereWit_deadDesub_of (st' := h241_st) rfl d242_ok
private def h255_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T])] 7)
private def d256_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d256_tl_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 6 d256_tl = true := rfl
private def d257 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 5) d257 = true := rfl
private def d256_l5 : List DesubTree := d257 :: d256_tl
private theorem d256_l5_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 5 d256_l5 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d258 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 4) d258 = true := rfl
private def d256_l4 : List DesubTree := d258 :: d256_l5
private theorem d256_l4_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 4 d256_l4 = true := checkDesubChildren_cons_of d258_ok d256_l5_ok
private def d259 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 3) d259 = true := rfl
private def d256_l3 : List DesubTree := d259 :: d256_l4
private theorem d256_l3_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 3 d256_l3 = true := checkDesubChildren_cons_of d259_ok d256_l4_ok
private def d260_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 5 d260_tl = true := rfl
private def d261 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setP 0 2).setS 1 4) d261 = true := rfl
private def d260_l4 : List DesubTree := d261 :: d260_tl
private theorem d260_l4_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 4 d260_l4 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d262 : DesubTree := (DG 0 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setP 0 2).setS 1 3) d262 = true := rfl
private def d260_l3 : List DesubTree := d262 :: d260_l4
private theorem d260_l3_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 3 d260_l3 = true := checkDesubChildren_cons_of d262_ok d260_l4_ok
private def d263 : DesubTree := (DG 0 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setP 0 2).setS 1 2) d263 = true := rfl
private def d260_l2 : List DesubTree := d263 :: d260_l3
private theorem d260_l2_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 2 d260_l2 = true := checkDesubChildren_cons_of d263_ok d260_l3_ok
private def d264 : DesubTree := (DG 0 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setP 0 2).setS 1 1) d264 = true := rfl
private def d260_l1 : List DesubTree := d264 :: d260_l2
private theorem d260_l1_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 1 d260_l1 = true := checkDesubChildren_cons_of d264_ok d260_l2_ok
private def d265 : DesubTree := (DG 0 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setP 0 2).setS 1 0) d265 = true := rfl
private def d260_l0 : List DesubTree := d265 :: d260_l1
private theorem d260_l0_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setP 0 2) 1 T 0 d260_l0 = true := checkDesubChildren_cons_of d265_ok d260_l1_ok
private def d260 : DesubTree := BS 1 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 2) d260 = true := checkDesubTree_branchS_of rfl d260_l0_ok
private def d256_l2 : List DesubTree := d260 :: d256_l3
private theorem d256_l2_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 2 d256_l2 = true := checkDesubChildren_cons_of d260_ok d256_l3_ok
private def d266 : DesubTree := (DR 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 1) d266 = true := rfl
private def d256_l1 : List DesubTree := d266 :: d256_l2
private theorem d256_l1_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 1 d256_l1 = true := checkDesubChildren_cons_of d266_ok d256_l2_ok
private def d267 : DesubTree := (DR 0)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setP 0 0) d267 = true := rfl
private def d256_l0 : List DesubTree := d267 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 F 0 d256_l0 = true := checkDesubChildren_cons_of d267_ok d256_l1_ok
private def d256 : DesubTree := BP 0 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h255_st A0 d256 = true := checkDesubTree_branchP_of rfl d256_l0_ok
private def h255 : HereWit := HD d256
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,F,T,T,F,F,T,F] h255 = true := checkHereWit_deadDesub_of (st' := h255_st) rfl d256_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,T,F,F] t268 = true := rfl
private def t269 : ShortTree := (SN (some (HS (SW 2590 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SL (DF 2)))
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,T,F,T] t269 = true := rfl
private def t254 : ShortTree := SN (some h255) t268 t269
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,T,F] t254 = true := checkShortTree_node_of h255_ok t268_ok t269_ok
private def t270 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2591 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,T,T] t270 = true := rfl
private def t240 : ShortTree := SN (some h241) t254 t270
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F,T] t240 = true := checkShortTree_node_of h241_ok t254_ok t270_ok
private def t225 : ShortTree := SN (some h226) t239 t240
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,F] t225 = true := checkShortTree_node_of h226_ok t239_ok t240_ok
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F,T] t271 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t271
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t271_ok
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T,T] t272 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t272
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t272_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F,T] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t94 : ShortTree := SN (some h95) t108 t218
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,F] t94 = true := checkShortTree_node_of h95_ok t108_ok t218_ok
private def h274 : HereWit := (DF 2)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T] h274 = true := rfl
private def h276 : HereWit := (DF 2)
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F] h276 = true := rfl
private def h278 : HereWit := (HS (SW 2592 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,F] t279 = true := rfl
private def h281 : HereWit := (DF 2)
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F,T] h281 = true := rfl
private def h283 : HereWit := (DF 2)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F,T,F] h283 = true := rfl
private def h285_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d286_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 6 d286_tl = true := rfl
private def d287 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 5) d287 = true := rfl
private def d286_l5 : List DesubTree := d287 :: d286_tl
private theorem d286_l5_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 5 d286_l5 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d288 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 4) d288 = true := rfl
private def d286_l4 : List DesubTree := d288 :: d286_l5
private theorem d286_l4_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 4 d286_l4 = true := checkDesubChildren_cons_of d288_ok d286_l5_ok
private def d289 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 3) d289 = true := rfl
private def d286_l3 : List DesubTree := d289 :: d286_l4
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 3 d286_l3 = true := checkDesubChildren_cons_of d289_ok d286_l4_ok
private def d290_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d290_tl_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 5 d290_tl = true := rfl
private def d291 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setP 0 2).setS 1 4) d291 = true := rfl
private def d290_l4 : List DesubTree := d291 :: d290_tl
private theorem d290_l4_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 4 d290_l4 = true := checkDesubChildren_cons_of d291_ok d290_tl_ok
private def d292 : DesubTree := (DG 0 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setP 0 2).setS 1 3) d292 = true := rfl
private def d290_l3 : List DesubTree := d292 :: d290_l4
private theorem d290_l3_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 3 d290_l3 = true := checkDesubChildren_cons_of d292_ok d290_l4_ok
private def d293 : DesubTree := (DG 0 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setP 0 2).setS 1 2) d293 = true := rfl
private def d290_l2 : List DesubTree := d293 :: d290_l3
private theorem d290_l2_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 2 d290_l2 = true := checkDesubChildren_cons_of d293_ok d290_l3_ok
private def d294 : DesubTree := (DG 0 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setP 0 2).setS 1 1) d294 = true := rfl
private def d290_l1 : List DesubTree := d294 :: d290_l2
private theorem d290_l1_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 1 d290_l1 = true := checkDesubChildren_cons_of d294_ok d290_l2_ok
private def d295 : DesubTree := (DG 0 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setP 0 2).setS 1 0) d295 = true := rfl
private def d290_l0 : List DesubTree := d295 :: d290_l1
private theorem d290_l0_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setP 0 2) 1 T 0 d290_l0 = true := checkDesubChildren_cons_of d295_ok d290_l1_ok
private def d290 : DesubTree := BS 1 d290_l0
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 2) d290 = true := checkDesubTree_branchS_of rfl d290_l0_ok
private def d286_l2 : List DesubTree := d290 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 2 d286_l2 = true := checkDesubChildren_cons_of d290_ok d286_l3_ok
private def d296 : DesubTree := (DR 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 1) d296 = true := rfl
private def d286_l1 : List DesubTree := d296 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 1 d286_l1 = true := checkDesubChildren_cons_of d296_ok d286_l2_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setP 0 0) d297 = true := rfl
private def d286_l0 : List DesubTree := d297 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 F 0 d286_l0 = true := checkDesubChildren_cons_of d297_ok d286_l1_ok
private def d286 : DesubTree := BP 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h285_st A0 d286 = true := checkDesubTree_branchP_of rfl d286_l0_ok
private def h285 : HereWit := HD d286
private theorem h285_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F,T,F,F] h285 = true := checkHereWit_deadDesub_of (st' := h285_st) rfl d286_ok
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,F] t298 = true := rfl
private def h300_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d301_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d301_tl_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 6 d301_tl = true := rfl
private def d302 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 5) d302 = true := rfl
private def d301_l5 : List DesubTree := d302 :: d301_tl
private theorem d301_l5_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 5 d301_l5 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 4) d303 = true := rfl
private def d301_l4 : List DesubTree := d303 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 4 d301_l4 = true := checkDesubChildren_cons_of d303_ok d301_l5_ok
private def d304 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 3) d304 = true := rfl
private def d301_l3 : List DesubTree := d304 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 3 d301_l3 = true := checkDesubChildren_cons_of d304_ok d301_l4_ok
private def d305_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d305_tl_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 5 d305_tl = true := rfl
private def d306 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setP 0 2).setS 1 4) d306 = true := rfl
private def d305_l4 : List DesubTree := d306 :: d305_tl
private theorem d305_l4_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 4 d305_l4 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d307 : DesubTree := (DG 0 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setP 0 2).setS 1 3) d307 = true := rfl
private def d305_l3 : List DesubTree := d307 :: d305_l4
private theorem d305_l3_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 3 d305_l3 = true := checkDesubChildren_cons_of d307_ok d305_l4_ok
private def d308 : DesubTree := (DG 0 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setP 0 2).setS 1 2) d308 = true := rfl
private def d305_l2 : List DesubTree := d308 :: d305_l3
private theorem d305_l2_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 2 d305_l2 = true := checkDesubChildren_cons_of d308_ok d305_l3_ok
private def d309 : DesubTree := (DG 0 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setP 0 2).setS 1 1) d309 = true := rfl
private def d305_l1 : List DesubTree := d309 :: d305_l2
private theorem d305_l1_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 1 d305_l1 = true := checkDesubChildren_cons_of d309_ok d305_l2_ok
private def d310 : DesubTree := (DG 0 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setP 0 2).setS 1 0) d310 = true := rfl
private def d305_l0 : List DesubTree := d310 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setP 0 2) 1 T 0 d305_l0 = true := checkDesubChildren_cons_of d310_ok d305_l1_ok
private def d305 : DesubTree := BS 1 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 2) d305 = true := checkDesubTree_branchS_of rfl d305_l0_ok
private def d301_l2 : List DesubTree := d305 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 2 d301_l2 = true := checkDesubChildren_cons_of d305_ok d301_l3_ok
private def d311 : DesubTree := (DR 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 1) d311 = true := rfl
private def d301_l1 : List DesubTree := d311 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 1 d301_l1 = true := checkDesubChildren_cons_of d311_ok d301_l2_ok
private def d312 : DesubTree := (DR 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setP 0 0) d312 = true := rfl
private def d301_l0 : List DesubTree := d312 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 F 0 d301_l0 = true := checkDesubChildren_cons_of d312_ok d301_l1_ok
private def d301 : DesubTree := BP 0 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h300_st A0 d301 = true := checkDesubTree_branchP_of rfl d301_l0_ok
private def h300 : HereWit := HD d301
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F,T,F,F,T] h300 = true := checkHereWit_deadDesub_of (st' := h300_st) rfl d301_ok
private def h314_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d315_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 6 d315_tl = true := rfl
private def d316 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 5) d316 = true := rfl
private def d315_l5 : List DesubTree := d316 :: d315_tl
private theorem d315_l5_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 5 d315_l5 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 4) d317 = true := rfl
private def d315_l4 : List DesubTree := d317 :: d315_l5
private theorem d315_l4_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 4 d315_l4 = true := checkDesubChildren_cons_of d317_ok d315_l5_ok
private def d318 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 3) d318 = true := rfl
private def d315_l3 : List DesubTree := d318 :: d315_l4
private theorem d315_l3_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 3 d315_l3 = true := checkDesubChildren_cons_of d318_ok d315_l4_ok
private def d319_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d319_tl_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 5 d319_tl = true := rfl
private def d320 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setP 0 2).setS 1 4) d320 = true := rfl
private def d319_l4 : List DesubTree := d320 :: d319_tl
private theorem d319_l4_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 4 d319_l4 = true := checkDesubChildren_cons_of d320_ok d319_tl_ok
private def d321 : DesubTree := (DG 0 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setP 0 2).setS 1 3) d321 = true := rfl
private def d319_l3 : List DesubTree := d321 :: d319_l4
private theorem d319_l3_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 3 d319_l3 = true := checkDesubChildren_cons_of d321_ok d319_l4_ok
private def d322 : DesubTree := (DG 0 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setP 0 2).setS 1 2) d322 = true := rfl
private def d319_l2 : List DesubTree := d322 :: d319_l3
private theorem d319_l2_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 2 d319_l2 = true := checkDesubChildren_cons_of d322_ok d319_l3_ok
private def d323 : DesubTree := (DG 0 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setP 0 2).setS 1 1) d323 = true := rfl
private def d319_l1 : List DesubTree := d323 :: d319_l2
private theorem d319_l1_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 1 d319_l1 = true := checkDesubChildren_cons_of d323_ok d319_l2_ok
private def d324 : DesubTree := (DG 0 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setP 0 2).setS 1 0) d324 = true := rfl
private def d319_l0 : List DesubTree := d324 :: d319_l1
private theorem d319_l0_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setP 0 2) 1 T 0 d319_l0 = true := checkDesubChildren_cons_of d324_ok d319_l1_ok
private def d319 : DesubTree := BS 1 d319_l0
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 2) d319 = true := checkDesubTree_branchS_of rfl d319_l0_ok
private def d315_l2 : List DesubTree := d319 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 2 d315_l2 = true := checkDesubChildren_cons_of d319_ok d315_l3_ok
private def d325 : DesubTree := (DR 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 1) d325 = true := rfl
private def d315_l1 : List DesubTree := d325 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 1 d315_l1 = true := checkDesubChildren_cons_of d325_ok d315_l2_ok
private def d326 : DesubTree := (DR 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setP 0 0) d326 = true := rfl
private def d315_l0 : List DesubTree := d326 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 F 0 d315_l0 = true := checkDesubChildren_cons_of d326_ok d315_l1_ok
private def d315 : DesubTree := BP 0 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h314_st A0 d315 = true := checkDesubTree_branchP_of rfl d315_l0_ok
private def h314 : HereWit := HD d315
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,F,T,T,F,F,T,F,F,T,F] h314 = true := checkHereWit_deadDesub_of (st' := h314_st) rfl d315_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,T,F,F] t327 = true := rfl
private def t328 : ShortTree := (SL (HS (SW 2593 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,T,F,T] t328 = true := rfl
private def t313 : ShortTree := SN (some h314) t327 t328
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,T,F] t313 = true := checkShortTree_node_of h314_ok t327_ok t328_ok
private def t329 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,T,T] t329 = true := rfl
private def t299 : ShortTree := SN (some h300) t313 t329
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t313_ok t329_ok
private def t284 : ShortTree := SN (some h285) t298 t299
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,F] t284 = true := checkShortTree_node_of h285_ok t298_ok t299_ok
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F,T] t330 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t330
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t330_ok
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T,T] t331 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t331
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t331_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F,T] t332 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t332
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t332_ok
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T,T] t333 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t333
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t333_ok
private def t80 : ShortTree := SN (some h81) t94 t273
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F,T] t80 = true := checkShortTree_node_of h81_ok t94_ok t273_ok
private def t65 : ShortTree := SN (some h66) t79 t80
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,F] t65 = true := checkShortTree_node_of h66_ok t79_ok t80_ok
private def h335_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 7)
private def d336_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d336_tl_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 6 d336_tl = true := rfl
private def d337 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 5) d337 = true := rfl
private def d336_l5 : List DesubTree := d337 :: d336_tl
private theorem d336_l5_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 5 d336_l5 = true := checkDesubChildren_cons_of d337_ok d336_tl_ok
private def d338 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 4) d338 = true := rfl
private def d336_l4 : List DesubTree := d338 :: d336_l5
private theorem d336_l4_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 4 d336_l4 = true := checkDesubChildren_cons_of d338_ok d336_l5_ok
private def d339 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 3) d339 = true := rfl
private def d336_l3 : List DesubTree := d339 :: d336_l4
private theorem d336_l3_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 3 d336_l3 = true := checkDesubChildren_cons_of d339_ok d336_l4_ok
private def d340_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d340_tl_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 5 d340_tl = true := rfl
private def d341 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setP 0 2).setS 1 4) d341 = true := rfl
private def d340_l4 : List DesubTree := d341 :: d340_tl
private theorem d340_l4_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 4 d340_l4 = true := checkDesubChildren_cons_of d341_ok d340_tl_ok
private def d342 : DesubTree := (DG 0 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setP 0 2).setS 1 3) d342 = true := rfl
private def d340_l3 : List DesubTree := d342 :: d340_l4
private theorem d340_l3_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 3 d340_l3 = true := checkDesubChildren_cons_of d342_ok d340_l4_ok
private def d343 : DesubTree := (DG 0 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setP 0 2).setS 1 2) d343 = true := rfl
private def d340_l2 : List DesubTree := d343 :: d340_l3
private theorem d340_l2_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 2 d340_l2 = true := checkDesubChildren_cons_of d343_ok d340_l3_ok
private def d344 : DesubTree := (DG 0 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setP 0 2).setS 1 1) d344 = true := rfl
private def d340_l1 : List DesubTree := d344 :: d340_l2
private theorem d340_l1_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 1 d340_l1 = true := checkDesubChildren_cons_of d344_ok d340_l2_ok
private def d345 : DesubTree := (DG 0 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setP 0 2).setS 1 0) d345 = true := rfl
private def d340_l0 : List DesubTree := d345 :: d340_l1
private theorem d340_l0_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setP 0 2) 1 T 0 d340_l0 = true := checkDesubChildren_cons_of d345_ok d340_l1_ok
private def d340 : DesubTree := BS 1 d340_l0
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 2) d340 = true := checkDesubTree_branchS_of rfl d340_l0_ok
private def d336_l2 : List DesubTree := d340 :: d336_l3
private theorem d336_l2_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 2 d336_l2 = true := checkDesubChildren_cons_of d340_ok d336_l3_ok
private def d346 : DesubTree := (DR 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 1) d346 = true := rfl
private def d336_l1 : List DesubTree := d346 :: d336_l2
private theorem d336_l1_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 1 d336_l1 = true := checkDesubChildren_cons_of d346_ok d336_l2_ok
private def d347 : DesubTree := (DR 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setP 0 0) d347 = true := rfl
private def d336_l0 : List DesubTree := d347 :: d336_l1
private theorem d336_l0_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 F 0 d336_l0 = true := checkDesubChildren_cons_of d347_ok d336_l1_ok
private def d336 : DesubTree := BP 0 d336_l0
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h335_st A0 d336 = true := checkDesubTree_branchP_of rfl d336_l0_ok
private def h335 : HereWit := HD d336
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T] h335 = true := checkHereWit_deadDesub_of (st' := h335_st) rfl d336_ok
private def t348 : ShortTree := (PL 2 1)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,F] t348 = true := rfl
private def h350 : HereWit := (DF 2)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T] h350 = true := rfl
private def h352 : HereWit := (DF 2)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F] h352 = true := rfl
private def h354 : HereWit := (HS (SW 2594 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F] h354 = true := rfl
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,F] t355 = true := rfl
private def h357_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d358_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 6 d358_tl = true := rfl
private def d359 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d359_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 5) d359 = true := rfl
private def d358_l5 : List DesubTree := d359 :: d358_tl
private theorem d358_l5_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 5 d358_l5 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d360 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d360_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 4) d360 = true := rfl
private def d358_l4 : List DesubTree := d360 :: d358_l5
private theorem d358_l4_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 4 d358_l4 = true := checkDesubChildren_cons_of d360_ok d358_l5_ok
private def d361 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d361_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 3) d361 = true := rfl
private def d358_l3 : List DesubTree := d361 :: d358_l4
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 3 d358_l3 = true := checkDesubChildren_cons_of d361_ok d358_l4_ok
private def d362_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 5 d362_tl = true := rfl
private def d363 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setP 0 2).setS 1 4) d363 = true := rfl
private def d362_l4 : List DesubTree := d363 :: d362_tl
private theorem d362_l4_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 4 d362_l4 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d364 : DesubTree := (DG 0 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setP 0 2).setS 1 3) d364 = true := rfl
private def d362_l3 : List DesubTree := d364 :: d362_l4
private theorem d362_l3_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 3 d362_l3 = true := checkDesubChildren_cons_of d364_ok d362_l4_ok
private def d365 : DesubTree := (DG 0 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setP 0 2).setS 1 2) d365 = true := rfl
private def d362_l2 : List DesubTree := d365 :: d362_l3
private theorem d362_l2_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 2 d362_l2 = true := checkDesubChildren_cons_of d365_ok d362_l3_ok
private def d366 : DesubTree := (DG 0 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setP 0 2).setS 1 1) d366 = true := rfl
private def d362_l1 : List DesubTree := d366 :: d362_l2
private theorem d362_l1_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 1 d362_l1 = true := checkDesubChildren_cons_of d366_ok d362_l2_ok
private def d367 : DesubTree := (DG 0 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setP 0 2).setS 1 0) d367 = true := rfl
private def d362_l0 : List DesubTree := d367 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setP 0 2) 1 T 0 d362_l0 = true := checkDesubChildren_cons_of d367_ok d362_l1_ok
private def d362 : DesubTree := BS 1 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 2) d362 = true := checkDesubTree_branchS_of rfl d362_l0_ok
private def d358_l2 : List DesubTree := d362 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 2 d358_l2 = true := checkDesubChildren_cons_of d362_ok d358_l3_ok
private def d368 : DesubTree := (DR 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 1) d368 = true := rfl
private def d358_l1 : List DesubTree := d368 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 1 d358_l1 = true := checkDesubChildren_cons_of d368_ok d358_l2_ok
private def d369 : DesubTree := (DR 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setP 0 0) d369 = true := rfl
private def d358_l0 : List DesubTree := d369 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 F 0 d358_l0 = true := checkDesubChildren_cons_of d369_ok d358_l1_ok
private def d358 : DesubTree := BP 0 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl h357_st A0 d358 = true := checkDesubTree_branchP_of rfl d358_l0_ok
private def h357 : HereWit := HD d358
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T] h357 = true := checkHereWit_deadDesub_of (st' := h357_st) rfl d358_ok
private def h371_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] [T])] 7)
private def d372_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d372_tl_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 6 d372_tl = true := rfl
private def d373 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 5) d373 = true := rfl
private def d372_l5 : List DesubTree := d373 :: d372_tl
private theorem d372_l5_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 5 d372_l5 = true := checkDesubChildren_cons_of d373_ok d372_tl_ok
private def d374 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 4) d374 = true := rfl
private def d372_l4 : List DesubTree := d374 :: d372_l5
private theorem d372_l4_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 4 d372_l4 = true := checkDesubChildren_cons_of d374_ok d372_l5_ok
private def d375 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 3) d375 = true := rfl
private def d372_l3 : List DesubTree := d375 :: d372_l4
private theorem d372_l3_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 3 d372_l3 = true := checkDesubChildren_cons_of d375_ok d372_l4_ok
private def d376_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 5 d376_tl = true := rfl
private def d377 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setP 0 2).setS 1 4) d377 = true := rfl
private def d376_l4 : List DesubTree := d377 :: d376_tl
private theorem d376_l4_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 4 d376_l4 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d378 : DesubTree := (DG 0 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setP 0 2).setS 1 3) d378 = true := rfl
private def d376_l3 : List DesubTree := d378 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 3 d376_l3 = true := checkDesubChildren_cons_of d378_ok d376_l4_ok
private def d379 : DesubTree := (DG 0 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setP 0 2).setS 1 2) d379 = true := rfl
private def d376_l2 : List DesubTree := d379 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 2 d376_l2 = true := checkDesubChildren_cons_of d379_ok d376_l3_ok
private def d380 : DesubTree := (DG 0 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setP 0 2).setS 1 1) d380 = true := rfl
private def d376_l1 : List DesubTree := d380 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 1 d376_l1 = true := checkDesubChildren_cons_of d380_ok d376_l2_ok
private def d381 : DesubTree := (DG 0 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setP 0 2).setS 1 0) d381 = true := rfl
private def d376_l0 : List DesubTree := d381 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setP 0 2) 1 T 0 d376_l0 = true := checkDesubChildren_cons_of d381_ok d376_l1_ok
private def d376 : DesubTree := BS 1 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 2) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d372_l2 : List DesubTree := d376 :: d372_l3
private theorem d372_l2_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 2 d372_l2 = true := checkDesubChildren_cons_of d376_ok d372_l3_ok
private def d382 : DesubTree := (DR 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 1) d382 = true := rfl
private def d372_l1 : List DesubTree := d382 :: d372_l2
private theorem d372_l1_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 1 d372_l1 = true := checkDesubChildren_cons_of d382_ok d372_l2_ok
private def d383 : DesubTree := (DR 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setP 0 0) d383 = true := rfl
private def d372_l0 : List DesubTree := d383 :: d372_l1
private theorem d372_l0_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 F 0 d372_l0 = true := checkDesubChildren_cons_of d383_ok d372_l1_ok
private def d372 : DesubTree := BP 0 d372_l0
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h371_st A0 d372 = true := checkDesubTree_branchP_of rfl d372_l0_ok
private def h371 : HereWit := HD d372
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F] h371 = true := checkHereWit_deadDesub_of (st' := h371_st) rfl d372_ok
private def t384 : ShortTree := (PL 2 1)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,F] t384 = true := rfl
private def h386_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [T])] 7)
private def d387_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d387_tl_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 6 d387_tl = true := rfl
private def d388 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 5) d388 = true := rfl
private def d387_l5 : List DesubTree := d388 :: d387_tl
private theorem d387_l5_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 5 d387_l5 = true := checkDesubChildren_cons_of d388_ok d387_tl_ok
private def d389 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 4) d389 = true := rfl
private def d387_l4 : List DesubTree := d389 :: d387_l5
private theorem d387_l4_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 4 d387_l4 = true := checkDesubChildren_cons_of d389_ok d387_l5_ok
private def d390 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 3) d390 = true := rfl
private def d387_l3 : List DesubTree := d390 :: d387_l4
private theorem d387_l3_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 3 d387_l3 = true := checkDesubChildren_cons_of d390_ok d387_l4_ok
private def d391_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 5 d391_tl = true := rfl
private def d392 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setP 0 2).setS 1 4) d392 = true := rfl
private def d391_l4 : List DesubTree := d392 :: d391_tl
private theorem d391_l4_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 4 d391_l4 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d393 : DesubTree := (DG 0 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setP 0 2).setS 1 3) d393 = true := rfl
private def d391_l3 : List DesubTree := d393 :: d391_l4
private theorem d391_l3_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 3 d391_l3 = true := checkDesubChildren_cons_of d393_ok d391_l4_ok
private def d394 : DesubTree := (DG 0 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setP 0 2).setS 1 2) d394 = true := rfl
private def d391_l2 : List DesubTree := d394 :: d391_l3
private theorem d391_l2_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 2 d391_l2 = true := checkDesubChildren_cons_of d394_ok d391_l3_ok
private def d395 : DesubTree := (DG 0 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setP 0 2).setS 1 1) d395 = true := rfl
private def d391_l1 : List DesubTree := d395 :: d391_l2
private theorem d391_l1_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 1 d391_l1 = true := checkDesubChildren_cons_of d395_ok d391_l2_ok
private def d396 : DesubTree := (DG 0 0)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setP 0 2).setS 1 0) d396 = true := rfl
private def d391_l0 : List DesubTree := d396 :: d391_l1
private theorem d391_l0_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setP 0 2) 1 T 0 d391_l0 = true := checkDesubChildren_cons_of d396_ok d391_l1_ok
private def d391 : DesubTree := BS 1 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 2) d391 = true := checkDesubTree_branchS_of rfl d391_l0_ok
private def d387_l2 : List DesubTree := d391 :: d387_l3
private theorem d387_l2_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 2 d387_l2 = true := checkDesubChildren_cons_of d391_ok d387_l3_ok
private def d397 : DesubTree := (DR 0)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 1) d397 = true := rfl
private def d387_l1 : List DesubTree := d397 :: d387_l2
private theorem d387_l1_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 1 d387_l1 = true := checkDesubChildren_cons_of d397_ok d387_l2_ok
private def d398 : DesubTree := (DR 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setP 0 0) d398 = true := rfl
private def d387_l0 : List DesubTree := d398 :: d387_l1
private theorem d387_l0_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 F 0 d387_l0 = true := checkDesubChildren_cons_of d398_ok d387_l1_ok
private def d387 : DesubTree := BP 0 d387_l0
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h386_st A0 d387 = true := checkDesubTree_branchP_of rfl d387_l0_ok
private def h386 : HereWit := HD d387
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F,T] h386 = true := checkHereWit_deadDesub_of (st' := h386_st) rfl d387_ok
private def t399 : ShortTree := PF
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,F] t399 = true := rfl
private def h401 : HereWit := (DF 2)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F,T,T] h401 = true := rfl
private def h403 : HereWit := (DF 2)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F,T,T,F] h403 = true := rfl
private def h405 : HereWit := (HS (SW 2595 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h405_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F,T,T,F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,F,F,F] t406 = true := rfl
private def h408_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d409_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d409_tl_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 6 d409_tl = true := rfl
private def d410 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 5) d410 = true := rfl
private def d409_l5 : List DesubTree := d410 :: d409_tl
private theorem d409_l5_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 5 d409_l5 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d411 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d411_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 4) d411 = true := rfl
private def d409_l4 : List DesubTree := d411 :: d409_l5
private theorem d409_l4_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 4 d409_l4 = true := checkDesubChildren_cons_of d411_ok d409_l5_ok
private def d412 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 3) d412 = true := rfl
private def d409_l3 : List DesubTree := d412 :: d409_l4
private theorem d409_l3_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 3 d409_l3 = true := checkDesubChildren_cons_of d412_ok d409_l4_ok
private def d413_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d413_tl_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 5 d413_tl = true := rfl
private def d414 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d414_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setP 0 2).setS 1 4) d414 = true := rfl
private def d413_l4 : List DesubTree := d414 :: d413_tl
private theorem d413_l4_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 4 d413_l4 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d415 : DesubTree := (DG 0 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setP 0 2).setS 1 3) d415 = true := rfl
private def d413_l3 : List DesubTree := d415 :: d413_l4
private theorem d413_l3_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 3 d413_l3 = true := checkDesubChildren_cons_of d415_ok d413_l4_ok
private def d416 : DesubTree := (DG 0 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setP 0 2).setS 1 2) d416 = true := rfl
private def d413_l2 : List DesubTree := d416 :: d413_l3
private theorem d413_l2_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 2 d413_l2 = true := checkDesubChildren_cons_of d416_ok d413_l3_ok
private def d417 : DesubTree := (DG 0 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setP 0 2).setS 1 1) d417 = true := rfl
private def d413_l1 : List DesubTree := d417 :: d413_l2
private theorem d413_l1_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 1 d413_l1 = true := checkDesubChildren_cons_of d417_ok d413_l2_ok
private def d418 : DesubTree := (DG 0 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setP 0 2).setS 1 0) d418 = true := rfl
private def d413_l0 : List DesubTree := d418 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setP 0 2) 1 T 0 d413_l0 = true := checkDesubChildren_cons_of d418_ok d413_l1_ok
private def d413 : DesubTree := BS 1 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 2) d413 = true := checkDesubTree_branchS_of rfl d413_l0_ok
private def d409_l2 : List DesubTree := d413 :: d409_l3
private theorem d409_l2_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 2 d409_l2 = true := checkDesubChildren_cons_of d413_ok d409_l3_ok
private def d419 : DesubTree := (DR 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 1) d419 = true := rfl
private def d409_l1 : List DesubTree := d419 :: d409_l2
private theorem d409_l1_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 1 d409_l1 = true := checkDesubChildren_cons_of d419_ok d409_l2_ok
private def d420 : DesubTree := (DR 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setP 0 0) d420 = true := rfl
private def d409_l0 : List DesubTree := d420 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 F 0 d409_l0 = true := checkDesubChildren_cons_of d420_ok d409_l1_ok
private def d409 : DesubTree := BP 0 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h408_st A0 d409 = true := checkDesubTree_branchP_of rfl d409_l0_ok
private def h408 : HereWit := HD d409
private theorem h408_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,F,T,T,F,F,T] h408 = true := checkHereWit_deadDesub_of (st' := h408_st) rfl d409_ok
private def t407 : ShortTree := SL h408
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,F,F,T] t407 = true := checkShortTree_leaf_of rfl h408_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t421 : ShortTree := PF
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,F,T] t421 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t421
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t421_ok
private def t422 : ShortTree := PF
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T,T] t422 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t422
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t422_ok
private def t385 : ShortTree := SN (some h386) t399 t400
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F,T] t385 = true := checkShortTree_node_of h386_ok t399_ok t400_ok
private def t370 : ShortTree := SN (some h371) t384 t385
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,F] t370 = true := checkShortTree_node_of h371_ok t384_ok t385_ok
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,T] h424 = true := rfl
private def h426 : HereWit := (DF 2)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,T,F] h426 = true := rfl
private def h428_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d429_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d429_tl_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 6 d429_tl = true := rfl
private def d430 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 5) d430 = true := rfl
private def d429_l5 : List DesubTree := d430 :: d429_tl
private theorem d429_l5_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 5 d429_l5 = true := checkDesubChildren_cons_of d430_ok d429_tl_ok
private def d431 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 4) d431 = true := rfl
private def d429_l4 : List DesubTree := d431 :: d429_l5
private theorem d429_l4_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 4 d429_l4 = true := checkDesubChildren_cons_of d431_ok d429_l5_ok
private def d432 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 3) d432 = true := rfl
private def d429_l3 : List DesubTree := d432 :: d429_l4
private theorem d429_l3_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 3 d429_l3 = true := checkDesubChildren_cons_of d432_ok d429_l4_ok
private def d433_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 5 d433_tl = true := rfl
private def d434 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setP 0 2).setS 1 4) d434 = true := rfl
private def d433_l4 : List DesubTree := d434 :: d433_tl
private theorem d433_l4_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 4 d433_l4 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d435 : DesubTree := (DG 0 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setP 0 2).setS 1 3) d435 = true := rfl
private def d433_l3 : List DesubTree := d435 :: d433_l4
private theorem d433_l3_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 3 d433_l3 = true := checkDesubChildren_cons_of d435_ok d433_l4_ok
private def d436 : DesubTree := (DG 0 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setP 0 2).setS 1 2) d436 = true := rfl
private def d433_l2 : List DesubTree := d436 :: d433_l3
private theorem d433_l2_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 2 d433_l2 = true := checkDesubChildren_cons_of d436_ok d433_l3_ok
private def d437 : DesubTree := (DG 0 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setP 0 2).setS 1 1) d437 = true := rfl
private def d433_l1 : List DesubTree := d437 :: d433_l2
private theorem d433_l1_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 1 d433_l1 = true := checkDesubChildren_cons_of d437_ok d433_l2_ok
private def d438 : DesubTree := (DG 0 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setP 0 2).setS 1 0) d438 = true := rfl
private def d433_l0 : List DesubTree := d438 :: d433_l1
private theorem d433_l0_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setP 0 2) 1 T 0 d433_l0 = true := checkDesubChildren_cons_of d438_ok d433_l1_ok
private def d433 : DesubTree := BS 1 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 2) d433 = true := checkDesubTree_branchS_of rfl d433_l0_ok
private def d429_l2 : List DesubTree := d433 :: d429_l3
private theorem d429_l2_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 2 d429_l2 = true := checkDesubChildren_cons_of d433_ok d429_l3_ok
private def d439 : DesubTree := (DR 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 1) d439 = true := rfl
private def d429_l1 : List DesubTree := d439 :: d429_l2
private theorem d429_l1_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 1 d429_l1 = true := checkDesubChildren_cons_of d439_ok d429_l2_ok
private def d440 : DesubTree := (DR 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setP 0 0) d440 = true := rfl
private def d429_l0 : List DesubTree := d440 :: d429_l1
private theorem d429_l0_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 F 0 d429_l0 = true := checkDesubChildren_cons_of d440_ok d429_l1_ok
private def d429 : DesubTree := BP 0 d429_l0
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h428_st A0 d429 = true := checkDesubTree_branchP_of rfl d429_l0_ok
private def h428 : HereWit := HD d429
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_2120 3 [F,T,T,F,F,T,T,F,F] h428 = true := checkHereWit_deadDesub_of (st' := h428_st) rfl d429_ok
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,F,F,F] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2596 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,F,F,T] t442 = true := rfl
private def t427 : ShortTree := SN (some h428) t441 t442
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,F,F] t427 = true := checkShortTree_node_of h428_ok t441_ok t442_ok
private def t443 : ShortTree := PF
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,F,T] t443 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t443
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,F] t425 = true := checkShortTree_node_of h426_ok t427_ok t443_ok
private def t444 : ShortTree := PF
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T,T] t444 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t444
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T,T] t423 = true := checkShortTree_node_of h424_ok t425_ok t444_ok
private def t356 : ShortTree := SN (some h357) t370 t423
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F,T] t356 = true := checkShortTree_node_of h357_ok t370_ok t423_ok
private def t353 : ShortTree := SN (some h354) t355 t356
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,F] t353 = true := checkShortTree_node_of h354_ok t355_ok t356_ok
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F,T] t445 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t445
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t445_ok
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T,T] t446 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t446
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t446_ok
private def t334 : ShortTree := SN (some h335) t348 t349
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F,T] t334 = true := checkShortTree_node_of h335_ok t348_ok t349_ok
private def t63 : ShortTree := SN (some h64) t65 t334
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [F] t63 = true := checkShortTree_node_of h64_ok t65_ok t334_ok
private def h448 : HereWit := (DF 2)
private theorem h448_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T] h448 = true := rfl
private def h450 : HereWit := (DF 2)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F] h450 = true := rfl
private def h452_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 7)
private def d453_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 6 d453_tl = true := rfl
private def d454 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 5) d454 = true := rfl
private def d453_l5 : List DesubTree := d454 :: d453_tl
private theorem d453_l5_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 5 d453_l5 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 4) d455 = true := rfl
private def d453_l4 : List DesubTree := d455 :: d453_l5
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 4 d453_l4 = true := checkDesubChildren_cons_of d455_ok d453_l5_ok
private def d456 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 3) d456 = true := rfl
private def d453_l3 : List DesubTree := d456 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 3 d453_l3 = true := checkDesubChildren_cons_of d456_ok d453_l4_ok
private def d457_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d457_tl_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 5 d457_tl = true := rfl
private def d458 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setP 0 2).setS 1 4) d458 = true := rfl
private def d457_l4 : List DesubTree := d458 :: d457_tl
private theorem d457_l4_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 4 d457_l4 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 0 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setP 0 2).setS 1 3) d459 = true := rfl
private def d457_l3 : List DesubTree := d459 :: d457_l4
private theorem d457_l3_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 3 d457_l3 = true := checkDesubChildren_cons_of d459_ok d457_l4_ok
private def d460 : DesubTree := (DG 0 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setP 0 2).setS 1 2) d460 = true := rfl
private def d457_l2 : List DesubTree := d460 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 2 d457_l2 = true := checkDesubChildren_cons_of d460_ok d457_l3_ok
private def d461 : DesubTree := (DG 0 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setP 0 2).setS 1 1) d461 = true := rfl
private def d457_l1 : List DesubTree := d461 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 1 d457_l1 = true := checkDesubChildren_cons_of d461_ok d457_l2_ok
private def d462 : DesubTree := (DG 0 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setP 0 2).setS 1 0) d462 = true := rfl
private def d457_l0 : List DesubTree := d462 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setP 0 2) 1 T 0 d457_l0 = true := checkDesubChildren_cons_of d462_ok d457_l1_ok
private def d457 : DesubTree := BS 1 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 2) d457 = true := checkDesubTree_branchS_of rfl d457_l0_ok
private def d453_l2 : List DesubTree := d457 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 2 d453_l2 = true := checkDesubChildren_cons_of d457_ok d453_l3_ok
private def d463 : DesubTree := (DR 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 1) d463 = true := rfl
private def d453_l1 : List DesubTree := d463 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 1 d453_l1 = true := checkDesubChildren_cons_of d463_ok d453_l2_ok
private def d464 : DesubTree := (DR 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setP 0 0) d464 = true := rfl
private def d453_l0 : List DesubTree := d464 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 F 0 d453_l0 = true := checkDesubChildren_cons_of d464_ok d453_l1_ok
private def d453 : DesubTree := BP 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h452_st A0 d453 = true := checkDesubTree_branchP_of rfl d453_l0_ok
private def h452 : HereWit := HD d453
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F] h452 = true := checkHereWit_deadDesub_of (st' := h452_st) rfl d453_ok
private def t465 : ShortTree := PF
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,F] t465 = true := rfl
private def h467_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T]] [] [T])] 7)
private def d468_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 6 d468_tl = true := rfl
private def d469 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 5) d469 = true := rfl
private def d468_l5 : List DesubTree := d469 :: d468_tl
private theorem d468_l5_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 5 d468_l5 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 4) d470 = true := rfl
private def d468_l4 : List DesubTree := d470 :: d468_l5
private theorem d468_l4_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 4 d468_l4 = true := checkDesubChildren_cons_of d470_ok d468_l5_ok
private def d471 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 3) d471 = true := rfl
private def d468_l3 : List DesubTree := d471 :: d468_l4
private theorem d468_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 3 d468_l3 = true := checkDesubChildren_cons_of d471_ok d468_l4_ok
private def d472_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d472_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 5 d472_tl = true := rfl
private def d473 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 2).setS 1 4) d473 = true := rfl
private def d472_l4 : List DesubTree := d473 :: d472_tl
private theorem d472_l4_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 4 d472_l4 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d474 : DesubTree := (DG 0 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 2).setS 1 3) d474 = true := rfl
private def d472_l3 : List DesubTree := d474 :: d472_l4
private theorem d472_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 3 d472_l3 = true := checkDesubChildren_cons_of d474_ok d472_l4_ok
private def d475 : DesubTree := (DG 0 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 2).setS 1 2) d475 = true := rfl
private def d472_l2 : List DesubTree := d475 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 2 d472_l2 = true := checkDesubChildren_cons_of d475_ok d472_l3_ok
private def d476 : DesubTree := (DG 0 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 2).setS 1 1) d476 = true := rfl
private def d472_l1 : List DesubTree := d476 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 1 d472_l1 = true := checkDesubChildren_cons_of d476_ok d472_l2_ok
private def d477 : DesubTree := (DG 0 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 2).setS 1 0) d477 = true := rfl
private def d472_l0 : List DesubTree := d477 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 2) 1 T 0 d472_l0 = true := checkDesubChildren_cons_of d477_ok d472_l1_ok
private def d472 : DesubTree := BS 1 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 2) d472 = true := checkDesubTree_branchS_of rfl d472_l0_ok
private def d468_l2 : List DesubTree := d472 :: d468_l3
private theorem d468_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 2 d468_l2 = true := checkDesubChildren_cons_of d472_ok d468_l3_ok
private def d478 : DesubTree := (DR 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 1) d478 = true := rfl
private def d468_l1 : List DesubTree := d478 :: d468_l2
private theorem d468_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 1 d468_l1 = true := checkDesubChildren_cons_of d478_ok d468_l2_ok
private def d479 : DesubTree := (DR 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 0) d479 = true := rfl
private def d468_l0 : List DesubTree := d479 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 0 d468_l0 = true := checkDesubChildren_cons_of d479_ok d468_l1_ok
private def d468 : DesubTree := BP 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h467_st A0 d468 = true := checkDesubTree_branchP_of rfl d468_l0_ok
private def h467 : HereWit := HD d468
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T] h467 = true := checkHereWit_deadDesub_of (st' := h467_st) rfl d468_ok
private def h481 : HereWit := (HS (SW 2597 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F] h481 = true := rfl
private def h483 : HereWit := (HS (SW 2598 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h483_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F] h483 = true := rfl
private def t484 : ShortTree := PF
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,F] t484 = true := rfl
private def h486_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d487_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 6 d487_tl = true := rfl
private def d488 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 5) d488 = true := rfl
private def d487_l5 : List DesubTree := d488 :: d487_tl
private theorem d487_l5_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 5 d487_l5 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 4) d489 = true := rfl
private def d487_l4 : List DesubTree := d489 :: d487_l5
private theorem d487_l4_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 4 d487_l4 = true := checkDesubChildren_cons_of d489_ok d487_l5_ok
private def d490 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 3) d490 = true := rfl
private def d487_l3 : List DesubTree := d490 :: d487_l4
private theorem d487_l3_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 3 d487_l3 = true := checkDesubChildren_cons_of d490_ok d487_l4_ok
private def d491_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d491_tl_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 5 d491_tl = true := rfl
private def d492 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setP 0 2).setS 1 4) d492 = true := rfl
private def d491_l4 : List DesubTree := d492 :: d491_tl
private theorem d491_l4_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 4 d491_l4 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d493 : DesubTree := (DG 0 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setP 0 2).setS 1 3) d493 = true := rfl
private def d491_l3 : List DesubTree := d493 :: d491_l4
private theorem d491_l3_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 3 d491_l3 = true := checkDesubChildren_cons_of d493_ok d491_l4_ok
private def d494 : DesubTree := (DG 0 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setP 0 2).setS 1 2) d494 = true := rfl
private def d491_l2 : List DesubTree := d494 :: d491_l3
private theorem d491_l2_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 2 d491_l2 = true := checkDesubChildren_cons_of d494_ok d491_l3_ok
private def d495 : DesubTree := (DG 0 0)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setP 0 2).setS 1 1) d495 = true := rfl
private def d491_l1 : List DesubTree := d495 :: d491_l2
private theorem d491_l1_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 1 d491_l1 = true := checkDesubChildren_cons_of d495_ok d491_l2_ok
private def d496 : DesubTree := (DG 0 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setP 0 2).setS 1 0) d496 = true := rfl
private def d491_l0 : List DesubTree := d496 :: d491_l1
private theorem d491_l0_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setP 0 2) 1 T 0 d491_l0 = true := checkDesubChildren_cons_of d496_ok d491_l1_ok
private def d491 : DesubTree := BS 1 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 2) d491 = true := checkDesubTree_branchS_of rfl d491_l0_ok
private def d487_l2 : List DesubTree := d491 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 2 d487_l2 = true := checkDesubChildren_cons_of d491_ok d487_l3_ok
private def d497 : DesubTree := (DR 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 1) d497 = true := rfl
private def d487_l1 : List DesubTree := d497 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 1 d487_l1 = true := checkDesubChildren_cons_of d497_ok d487_l2_ok
private def d498 : DesubTree := (DR 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setP 0 0) d498 = true := rfl
private def d487_l0 : List DesubTree := d498 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 F 0 d487_l0 = true := checkDesubChildren_cons_of d498_ok d487_l1_ok
private def d487 : DesubTree := BP 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h486_st A0 d487 = true := checkDesubTree_branchP_of rfl d487_l0_ok
private def h486 : HereWit := HD d487
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T] h486 = true := checkHereWit_deadDesub_of (st' := h486_st) rfl d487_ok
private def h500_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d501_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 6 d501_tl = true := rfl
private def d502 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 5) d502 = true := rfl
private def d501_l5 : List DesubTree := d502 :: d501_tl
private theorem d501_l5_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 5 d501_l5 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 4) d503 = true := rfl
private def d501_l4 : List DesubTree := d503 :: d501_l5
private theorem d501_l4_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 4 d501_l4 = true := checkDesubChildren_cons_of d503_ok d501_l5_ok
private def d504 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 3) d504 = true := rfl
private def d501_l3 : List DesubTree := d504 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 3 d501_l3 = true := checkDesubChildren_cons_of d504_ok d501_l4_ok
private def d505_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d505_tl_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 5 d505_tl = true := rfl
private def d506 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setP 0 2).setS 1 4) d506 = true := rfl
private def d505_l4 : List DesubTree := d506 :: d505_tl
private theorem d505_l4_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 4 d505_l4 = true := checkDesubChildren_cons_of d506_ok d505_tl_ok
private def d507 : DesubTree := (DG 0 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setP 0 2).setS 1 3) d507 = true := rfl
private def d505_l3 : List DesubTree := d507 :: d505_l4
private theorem d505_l3_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 3 d505_l3 = true := checkDesubChildren_cons_of d507_ok d505_l4_ok
private def d508 : DesubTree := (DG 0 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setP 0 2).setS 1 2) d508 = true := rfl
private def d505_l2 : List DesubTree := d508 :: d505_l3
private theorem d505_l2_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 2 d505_l2 = true := checkDesubChildren_cons_of d508_ok d505_l3_ok
private def d509 : DesubTree := (DG 0 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setP 0 2).setS 1 1) d509 = true := rfl
private def d505_l1 : List DesubTree := d509 :: d505_l2
private theorem d505_l1_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 1 d505_l1 = true := checkDesubChildren_cons_of d509_ok d505_l2_ok
private def d510 : DesubTree := (DG 0 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setP 0 2).setS 1 0) d510 = true := rfl
private def d505_l0 : List DesubTree := d510 :: d505_l1
private theorem d505_l0_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setP 0 2) 1 T 0 d505_l0 = true := checkDesubChildren_cons_of d510_ok d505_l1_ok
private def d505 : DesubTree := BS 1 d505_l0
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 2) d505 = true := checkDesubTree_branchS_of rfl d505_l0_ok
private def d501_l2 : List DesubTree := d505 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 2 d501_l2 = true := checkDesubChildren_cons_of d505_ok d501_l3_ok
private def d511 : DesubTree := (DR 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 1) d511 = true := rfl
private def d501_l1 : List DesubTree := d511 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 1 d501_l1 = true := checkDesubChildren_cons_of d511_ok d501_l2_ok
private def d512 : DesubTree := (DR 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setP 0 0) d512 = true := rfl
private def d501_l0 : List DesubTree := d512 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 F 0 d501_l0 = true := checkDesubChildren_cons_of d512_ok d501_l1_ok
private def d501 : DesubTree := BP 0 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h500_st A0 d501 = true := checkDesubTree_branchP_of rfl d501_l0_ok
private def h500 : HereWit := HD d501
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T,F] h500 = true := checkHereWit_deadDesub_of (st' := h500_st) rfl d501_ok
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,F,F] t513 = true := rfl
private def h515_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 7)
private def d516_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d516_tl_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 6 d516_tl = true := rfl
private def d517 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 5) d517 = true := rfl
private def d516_l5 : List DesubTree := d517 :: d516_tl
private theorem d516_l5_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 5 d516_l5 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 4) d518 = true := rfl
private def d516_l4 : List DesubTree := d518 :: d516_l5
private theorem d516_l4_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 4 d516_l4 = true := checkDesubChildren_cons_of d518_ok d516_l5_ok
private def d519 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 3) d519 = true := rfl
private def d516_l3 : List DesubTree := d519 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 3 d516_l3 = true := checkDesubChildren_cons_of d519_ok d516_l4_ok
private def d520_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 5 d520_tl = true := rfl
private def d521 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setP 0 2).setS 1 4) d521 = true := rfl
private def d520_l4 : List DesubTree := d521 :: d520_tl
private theorem d520_l4_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 4 d520_l4 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d522 : DesubTree := (DG 0 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setP 0 2).setS 1 3) d522 = true := rfl
private def d520_l3 : List DesubTree := d522 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 3 d520_l3 = true := checkDesubChildren_cons_of d522_ok d520_l4_ok
private def d523 : DesubTree := (DG 0 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setP 0 2).setS 1 2) d523 = true := rfl
private def d520_l2 : List DesubTree := d523 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 2 d520_l2 = true := checkDesubChildren_cons_of d523_ok d520_l3_ok
private def d524 : DesubTree := (DG 0 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setP 0 2).setS 1 1) d524 = true := rfl
private def d520_l1 : List DesubTree := d524 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 1 d520_l1 = true := checkDesubChildren_cons_of d524_ok d520_l2_ok
private def d525 : DesubTree := (DG 0 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setP 0 2).setS 1 0) d525 = true := rfl
private def d520_l0 : List DesubTree := d525 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setP 0 2) 1 T 0 d520_l0 = true := checkDesubChildren_cons_of d525_ok d520_l1_ok
private def d520 : DesubTree := BS 1 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 2) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d516_l2 : List DesubTree := d520 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 2 d516_l2 = true := checkDesubChildren_cons_of d520_ok d516_l3_ok
private def d526 : DesubTree := (DR 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 1) d526 = true := rfl
private def d516_l1 : List DesubTree := d526 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 1 d516_l1 = true := checkDesubChildren_cons_of d526_ok d516_l2_ok
private def d527 : DesubTree := (DR 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setP 0 0) d527 = true := rfl
private def d516_l0 : List DesubTree := d527 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 F 0 d516_l0 = true := checkDesubChildren_cons_of d527_ok d516_l1_ok
private def d516 : DesubTree := BP 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h515_st A0 d516 = true := checkDesubTree_branchP_of rfl d516_l0_ok
private def h515 : HereWit := HD d516
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T,F,T] h515 = true := checkHereWit_deadDesub_of (st' := h515_st) rfl d516_ok
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,F,T,F] t528 = true := rfl
private def t529 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2599 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,F,T,T] t529 = true := rfl
private def t514 : ShortTree := SN (some h515) t528 t529
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,F,T] t514 = true := checkShortTree_node_of h515_ok t528_ok t529_ok
private def t499 : ShortTree := SN (some h500) t513 t514
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,F] t499 = true := checkShortTree_node_of h500_ok t513_ok t514_ok
private def h531 : HereWit := (DF 2)
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T,T] h531 = true := rfl
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T,T,F] h533 = true := rfl
private def h535_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d536_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d536_tl_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 6 d536_tl = true := rfl
private def d537 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 5) d537 = true := rfl
private def d536_l5 : List DesubTree := d537 :: d536_tl
private theorem d536_l5_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 5 d536_l5 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d538 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 4) d538 = true := rfl
private def d536_l4 : List DesubTree := d538 :: d536_l5
private theorem d536_l4_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 4 d536_l4 = true := checkDesubChildren_cons_of d538_ok d536_l5_ok
private def d539 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 3) d539 = true := rfl
private def d536_l3 : List DesubTree := d539 :: d536_l4
private theorem d536_l3_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 3 d536_l3 = true := checkDesubChildren_cons_of d539_ok d536_l4_ok
private def d540_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 5 d540_tl = true := rfl
private def d541 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setP 0 2).setS 1 4) d541 = true := rfl
private def d540_l4 : List DesubTree := d541 :: d540_tl
private theorem d540_l4_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 4 d540_l4 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d542 : DesubTree := (DG 0 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setP 0 2).setS 1 3) d542 = true := rfl
private def d540_l3 : List DesubTree := d542 :: d540_l4
private theorem d540_l3_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 3 d540_l3 = true := checkDesubChildren_cons_of d542_ok d540_l4_ok
private def d543 : DesubTree := (DG 0 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setP 0 2).setS 1 2) d543 = true := rfl
private def d540_l2 : List DesubTree := d543 :: d540_l3
private theorem d540_l2_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 2 d540_l2 = true := checkDesubChildren_cons_of d543_ok d540_l3_ok
private def d544 : DesubTree := (DG 0 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setP 0 2).setS 1 1) d544 = true := rfl
private def d540_l1 : List DesubTree := d544 :: d540_l2
private theorem d540_l1_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 1 d540_l1 = true := checkDesubChildren_cons_of d544_ok d540_l2_ok
private def d545 : DesubTree := (DG 0 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setP 0 2).setS 1 0) d545 = true := rfl
private def d540_l0 : List DesubTree := d545 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setP 0 2) 1 T 0 d540_l0 = true := checkDesubChildren_cons_of d545_ok d540_l1_ok
private def d540 : DesubTree := BS 1 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 2) d540 = true := checkDesubTree_branchS_of rfl d540_l0_ok
private def d536_l2 : List DesubTree := d540 :: d536_l3
private theorem d536_l2_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 2 d536_l2 = true := checkDesubChildren_cons_of d540_ok d536_l3_ok
private def d546 : DesubTree := (DR 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 1) d546 = true := rfl
private def d536_l1 : List DesubTree := d546 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 1 d536_l1 = true := checkDesubChildren_cons_of d546_ok d536_l2_ok
private def d547 : DesubTree := (DR 0)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setP 0 0) d547 = true := rfl
private def d536_l0 : List DesubTree := d547 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 F 0 d536_l0 = true := checkDesubChildren_cons_of d547_ok d536_l1_ok
private def d536 : DesubTree := BP 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h535_st A0 d536 = true := checkDesubTree_branchP_of rfl d536_l0_ok
private def h535 : HereWit := HD d536
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,F,T,T,F,F] h535 = true := checkHereWit_deadDesub_of (st' := h535_st) rfl d536_ok
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,F,F,F] t548 = true := rfl
private def t549 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,F,F,T] t549 = true := rfl
private def t534 : ShortTree := SN (some h535) t548 t549
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,F,F] t534 = true := checkShortTree_node_of h535_ok t548_ok t549_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,F,T] t550 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t550
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T,T] t551 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t551
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T,T] t530 = true := checkShortTree_node_of h531_ok t532_ok t551_ok
private def t485 : ShortTree := SN (some h486) t499 t530
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F,T] t485 = true := checkShortTree_node_of h486_ok t499_ok t530_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def h553_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [T])] 7)
private def d554_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d554_tl_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 6 d554_tl = true := rfl
private def d555 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 5) d555 = true := rfl
private def d554_l5 : List DesubTree := d555 :: d554_tl
private theorem d554_l5_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 5 d554_l5 = true := checkDesubChildren_cons_of d555_ok d554_tl_ok
private def d556 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 4) d556 = true := rfl
private def d554_l4 : List DesubTree := d556 :: d554_l5
private theorem d554_l4_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 4 d554_l4 = true := checkDesubChildren_cons_of d556_ok d554_l5_ok
private def d557 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 3) d557 = true := rfl
private def d554_l3 : List DesubTree := d557 :: d554_l4
private theorem d554_l3_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 3 d554_l3 = true := checkDesubChildren_cons_of d557_ok d554_l4_ok
private def d558_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 5 d558_tl = true := rfl
private def d559 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setP 0 2).setS 1 4) d559 = true := rfl
private def d558_l4 : List DesubTree := d559 :: d558_tl
private theorem d558_l4_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 4 d558_l4 = true := checkDesubChildren_cons_of d559_ok d558_tl_ok
private def d560 : DesubTree := (DG 0 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setP 0 2).setS 1 3) d560 = true := rfl
private def d558_l3 : List DesubTree := d560 :: d558_l4
private theorem d558_l3_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 3 d558_l3 = true := checkDesubChildren_cons_of d560_ok d558_l4_ok
private def d561 : DesubTree := (DG 0 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setP 0 2).setS 1 2) d561 = true := rfl
private def d558_l2 : List DesubTree := d561 :: d558_l3
private theorem d558_l2_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 2 d558_l2 = true := checkDesubChildren_cons_of d561_ok d558_l3_ok
private def d562 : DesubTree := (DG 0 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setP 0 2).setS 1 1) d562 = true := rfl
private def d558_l1 : List DesubTree := d562 :: d558_l2
private theorem d558_l1_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 1 d558_l1 = true := checkDesubChildren_cons_of d562_ok d558_l2_ok
private def d563 : DesubTree := (DG 0 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setP 0 2).setS 1 0) d563 = true := rfl
private def d558_l0 : List DesubTree := d563 :: d558_l1
private theorem d558_l0_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setP 0 2) 1 T 0 d558_l0 = true := checkDesubChildren_cons_of d563_ok d558_l1_ok
private def d558 : DesubTree := BS 1 d558_l0
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 2) d558 = true := checkDesubTree_branchS_of rfl d558_l0_ok
private def d554_l2 : List DesubTree := d558 :: d554_l3
private theorem d554_l2_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 2 d554_l2 = true := checkDesubChildren_cons_of d558_ok d554_l3_ok
private def d564 : DesubTree := (DR 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 1) d564 = true := rfl
private def d554_l1 : List DesubTree := d564 :: d554_l2
private theorem d554_l1_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 1 d554_l1 = true := checkDesubChildren_cons_of d564_ok d554_l2_ok
private def d565 : DesubTree := (DR 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 0) d565 = true := rfl
private def d554_l0 : List DesubTree := d565 :: d554_l1
private theorem d554_l0_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 0 d554_l0 = true := checkDesubChildren_cons_of d565_ok d554_l1_ok
private def d554 : DesubTree := BP 0 d554_l0
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h553_st A0 d554 = true := checkDesubTree_branchP_of rfl d554_l0_ok
private def h553 : HereWit := HD d554
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,T] h553 = true := checkHereWit_deadDesub_of (st' := h553_st) rfl d554_ok
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,F] t566 = true := rfl
private def h568 : HereWit := (DF 2)
private theorem h568_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,T,T] h568 = true := rfl
private def h570 : HereWit := (DF 2)
private theorem h570_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,T,T,F] h570 = true := rfl
private def h572_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d573_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d573_tl_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 6 d573_tl = true := rfl
private def d574 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 5) d574 = true := rfl
private def d573_l5 : List DesubTree := d574 :: d573_tl
private theorem d573_l5_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 5 d573_l5 = true := checkDesubChildren_cons_of d574_ok d573_tl_ok
private def d575 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 4) d575 = true := rfl
private def d573_l4 : List DesubTree := d575 :: d573_l5
private theorem d573_l4_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 4 d573_l4 = true := checkDesubChildren_cons_of d575_ok d573_l5_ok
private def d576 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 3) d576 = true := rfl
private def d573_l3 : List DesubTree := d576 :: d573_l4
private theorem d573_l3_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 3 d573_l3 = true := checkDesubChildren_cons_of d576_ok d573_l4_ok
private def d577_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d577_tl_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 5 d577_tl = true := rfl
private def d578 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setP 0 2).setS 1 4) d578 = true := rfl
private def d577_l4 : List DesubTree := d578 :: d577_tl
private theorem d577_l4_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 4 d577_l4 = true := checkDesubChildren_cons_of d578_ok d577_tl_ok
private def d579 : DesubTree := (DG 0 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setP 0 2).setS 1 3) d579 = true := rfl
private def d577_l3 : List DesubTree := d579 :: d577_l4
private theorem d577_l3_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 3 d577_l3 = true := checkDesubChildren_cons_of d579_ok d577_l4_ok
private def d580 : DesubTree := (DG 0 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setP 0 2).setS 1 2) d580 = true := rfl
private def d577_l2 : List DesubTree := d580 :: d577_l3
private theorem d577_l2_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 2 d577_l2 = true := checkDesubChildren_cons_of d580_ok d577_l3_ok
private def d581 : DesubTree := (DG 0 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setP 0 2).setS 1 1) d581 = true := rfl
private def d577_l1 : List DesubTree := d581 :: d577_l2
private theorem d577_l1_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 1 d577_l1 = true := checkDesubChildren_cons_of d581_ok d577_l2_ok
private def d582 : DesubTree := (DG 0 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setP 0 2).setS 1 0) d582 = true := rfl
private def d577_l0 : List DesubTree := d582 :: d577_l1
private theorem d577_l0_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setP 0 2) 1 T 0 d577_l0 = true := checkDesubChildren_cons_of d582_ok d577_l1_ok
private def d577 : DesubTree := BS 1 d577_l0
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 2) d577 = true := checkDesubTree_branchS_of rfl d577_l0_ok
private def d573_l2 : List DesubTree := d577 :: d573_l3
private theorem d573_l2_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 2 d573_l2 = true := checkDesubChildren_cons_of d577_ok d573_l3_ok
private def d583 : DesubTree := (DR 0)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 1) d583 = true := rfl
private def d573_l1 : List DesubTree := d583 :: d573_l2
private theorem d573_l1_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 1 d573_l1 = true := checkDesubChildren_cons_of d583_ok d573_l2_ok
private def d584 : DesubTree := (DR 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setP 0 0) d584 = true := rfl
private def d573_l0 : List DesubTree := d584 :: d573_l1
private theorem d573_l0_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 F 0 d573_l0 = true := checkDesubChildren_cons_of d584_ok d573_l1_ok
private def d573 : DesubTree := BP 0 d573_l0
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h572_st A0 d573 = true := checkDesubTree_branchP_of rfl d573_l0_ok
private def h572 : HereWit := HD d573
private theorem h572_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,T,T,F,F] h572 = true := checkHereWit_deadDesub_of (st' := h572_st) rfl d573_ok
private def t585 : ShortTree := PF
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,F,F] t585 = true := rfl
private def h587_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d588_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 6 d588_tl = true := rfl
private def d589 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 5) d589 = true := rfl
private def d588_l5 : List DesubTree := d589 :: d588_tl
private theorem d588_l5_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 5 d588_l5 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d590 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 4) d590 = true := rfl
private def d588_l4 : List DesubTree := d590 :: d588_l5
private theorem d588_l4_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 4 d588_l4 = true := checkDesubChildren_cons_of d590_ok d588_l5_ok
private def d591 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 3) d591 = true := rfl
private def d588_l3 : List DesubTree := d591 :: d588_l4
private theorem d588_l3_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 3 d588_l3 = true := checkDesubChildren_cons_of d591_ok d588_l4_ok
private def d592_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 5 d592_tl = true := rfl
private def d593 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setP 0 2).setS 1 4) d593 = true := rfl
private def d592_l4 : List DesubTree := d593 :: d592_tl
private theorem d592_l4_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 4 d592_l4 = true := checkDesubChildren_cons_of d593_ok d592_tl_ok
private def d594 : DesubTree := (DG 0 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setP 0 2).setS 1 3) d594 = true := rfl
private def d592_l3 : List DesubTree := d594 :: d592_l4
private theorem d592_l3_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 3 d592_l3 = true := checkDesubChildren_cons_of d594_ok d592_l4_ok
private def d595 : DesubTree := (DG 0 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setP 0 2).setS 1 2) d595 = true := rfl
private def d592_l2 : List DesubTree := d595 :: d592_l3
private theorem d592_l2_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 2 d592_l2 = true := checkDesubChildren_cons_of d595_ok d592_l3_ok
private def d596 : DesubTree := (DG 0 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setP 0 2).setS 1 1) d596 = true := rfl
private def d592_l1 : List DesubTree := d596 :: d592_l2
private theorem d592_l1_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 1 d592_l1 = true := checkDesubChildren_cons_of d596_ok d592_l2_ok
private def d597 : DesubTree := (DG 0 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setP 0 2).setS 1 0) d597 = true := rfl
private def d592_l0 : List DesubTree := d597 :: d592_l1
private theorem d592_l0_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setP 0 2) 1 T 0 d592_l0 = true := checkDesubChildren_cons_of d597_ok d592_l1_ok
private def d592 : DesubTree := BS 1 d592_l0
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 2) d592 = true := checkDesubTree_branchS_of rfl d592_l0_ok
private def d588_l2 : List DesubTree := d592 :: d588_l3
private theorem d588_l2_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 2 d588_l2 = true := checkDesubChildren_cons_of d592_ok d588_l3_ok
private def d598 : DesubTree := (DR 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 1) d598 = true := rfl
private def d588_l1 : List DesubTree := d598 :: d588_l2
private theorem d588_l1_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 1 d588_l1 = true := checkDesubChildren_cons_of d598_ok d588_l2_ok
private def d599 : DesubTree := (DR 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setP 0 0) d599 = true := rfl
private def d588_l0 : List DesubTree := d599 :: d588_l1
private theorem d588_l0_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 F 0 d588_l0 = true := checkDesubChildren_cons_of d599_ok d588_l1_ok
private def d588 : DesubTree := BP 0 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h587_st A0 d588 = true := checkDesubTree_branchP_of rfl d588_l0_ok
private def h587 : HereWit := HD d588
private theorem h587_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,F,T,T,F,F,T] h587 = true := checkHereWit_deadDesub_of (st' := h587_st) rfl d588_ok
private def t600 : ShortTree := (PL 2 1)
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,F,T,F] t600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,F,T,T] t601 = true := rfl
private def t586 : ShortTree := SN (some h587) t600 t601
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,F,T] t586 = true := checkShortTree_node_of h587_ok t600_ok t601_ok
private def t571 : ShortTree := SN (some h572) t585 t586
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,F] t571 = true := checkShortTree_node_of h572_ok t585_ok t586_ok
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F,T] t602 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t602
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t602_ok
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T,T] t603 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t603
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t603_ok
private def t552 : ShortTree := SN (some h553) t566 t567
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F,T] t552 = true := checkShortTree_node_of h553_ok t566_ok t567_ok
private def t480 : ShortTree := SN (some h481) t482 t552
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t552_ok
private def h605 : HereWit := (DF 2)
private theorem h605_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T] h605 = true := rfl
private def h607 : HereWit := (DF 2)
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F] h607 = true := rfl
private def h609_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d610_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 6 d610_tl = true := rfl
private def d611 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 5) d611 = true := rfl
private def d610_l5 : List DesubTree := d611 :: d610_tl
private theorem d610_l5_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 5 d610_l5 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 4) d612 = true := rfl
private def d610_l4 : List DesubTree := d612 :: d610_l5
private theorem d610_l4_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 4 d610_l4 = true := checkDesubChildren_cons_of d612_ok d610_l5_ok
private def d613 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 3) d613 = true := rfl
private def d610_l3 : List DesubTree := d613 :: d610_l4
private theorem d610_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 3 d610_l3 = true := checkDesubChildren_cons_of d613_ok d610_l4_ok
private def d614_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 5 d614_tl = true := rfl
private def d615 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setP 0 2).setS 1 4) d615 = true := rfl
private def d614_l4 : List DesubTree := d615 :: d614_tl
private theorem d614_l4_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 4 d614_l4 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d616 : DesubTree := (DG 0 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setP 0 2).setS 1 3) d616 = true := rfl
private def d614_l3 : List DesubTree := d616 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 3 d614_l3 = true := checkDesubChildren_cons_of d616_ok d614_l4_ok
private def d617 : DesubTree := (DG 0 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setP 0 2).setS 1 2) d617 = true := rfl
private def d614_l2 : List DesubTree := d617 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 2 d614_l2 = true := checkDesubChildren_cons_of d617_ok d614_l3_ok
private def d618 : DesubTree := (DG 0 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setP 0 2).setS 1 1) d618 = true := rfl
private def d614_l1 : List DesubTree := d618 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 1 d614_l1 = true := checkDesubChildren_cons_of d618_ok d614_l2_ok
private def d619 : DesubTree := (DG 0 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setP 0 2).setS 1 0) d619 = true := rfl
private def d614_l0 : List DesubTree := d619 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setP 0 2) 1 T 0 d614_l0 = true := checkDesubChildren_cons_of d619_ok d614_l1_ok
private def d614 : DesubTree := BS 1 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 2) d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def d610_l2 : List DesubTree := d614 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 2 d610_l2 = true := checkDesubChildren_cons_of d614_ok d610_l3_ok
private def d620 : DesubTree := (DR 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 1) d620 = true := rfl
private def d610_l1 : List DesubTree := d620 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 1 d610_l1 = true := checkDesubChildren_cons_of d620_ok d610_l2_ok
private def d621 : DesubTree := (DR 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setP 0 0) d621 = true := rfl
private def d610_l0 : List DesubTree := d621 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 F 0 d610_l0 = true := checkDesubChildren_cons_of d621_ok d610_l1_ok
private def d610 : DesubTree := BP 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h609_st A0 d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private def h609 : HereWit := HD d610
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F,F] h609 = true := checkHereWit_deadDesub_of (st' := h609_st) rfl d610_ok
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,F] t622 = true := rfl
private def h624 : HereWit := (DF 2)
private theorem h624_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F,F,T] h624 = true := rfl
private def h626 : HereWit := (DF 2)
private theorem h626_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F,F,T,F] h626 = true := rfl
private def h628_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d629_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d629_tl_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 6 d629_tl = true := rfl
private def d630 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 5) d630 = true := rfl
private def d629_l5 : List DesubTree := d630 :: d629_tl
private theorem d629_l5_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 5 d629_l5 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 4) d631 = true := rfl
private def d629_l4 : List DesubTree := d631 :: d629_l5
private theorem d629_l4_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 4 d629_l4 = true := checkDesubChildren_cons_of d631_ok d629_l5_ok
private def d632 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 3) d632 = true := rfl
private def d629_l3 : List DesubTree := d632 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 3 d629_l3 = true := checkDesubChildren_cons_of d632_ok d629_l4_ok
private def d633_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 5 d633_tl = true := rfl
private def d634 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setP 0 2).setS 1 4) d634 = true := rfl
private def d633_l4 : List DesubTree := d634 :: d633_tl
private theorem d633_l4_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 4 d633_l4 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d635 : DesubTree := (DG 0 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setP 0 2).setS 1 3) d635 = true := rfl
private def d633_l3 : List DesubTree := d635 :: d633_l4
private theorem d633_l3_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 3 d633_l3 = true := checkDesubChildren_cons_of d635_ok d633_l4_ok
private def d636 : DesubTree := (DG 0 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setP 0 2).setS 1 2) d636 = true := rfl
private def d633_l2 : List DesubTree := d636 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 2 d633_l2 = true := checkDesubChildren_cons_of d636_ok d633_l3_ok
private def d637 : DesubTree := (DG 0 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setP 0 2).setS 1 1) d637 = true := rfl
private def d633_l1 : List DesubTree := d637 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 1 d633_l1 = true := checkDesubChildren_cons_of d637_ok d633_l2_ok
private def d638 : DesubTree := (DG 0 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setP 0 2).setS 1 0) d638 = true := rfl
private def d633_l0 : List DesubTree := d638 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setP 0 2) 1 T 0 d633_l0 = true := checkDesubChildren_cons_of d638_ok d633_l1_ok
private def d633 : DesubTree := BS 1 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 2) d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def d629_l2 : List DesubTree := d633 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 2 d629_l2 = true := checkDesubChildren_cons_of d633_ok d629_l3_ok
private def d639 : DesubTree := (DR 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 1) d639 = true := rfl
private def d629_l1 : List DesubTree := d639 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 1 d629_l1 = true := checkDesubChildren_cons_of d639_ok d629_l2_ok
private def d640 : DesubTree := (DR 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setP 0 0) d640 = true := rfl
private def d629_l0 : List DesubTree := d640 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 F 0 d629_l0 = true := checkDesubChildren_cons_of d640_ok d629_l1_ok
private def d629 : DesubTree := BP 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h628_st A0 d629 = true := checkDesubTree_branchP_of rfl d629_l0_ok
private def h628 : HereWit := HD d629
private theorem h628_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F,F,T,F,F] h628 = true := checkHereWit_deadDesub_of (st' := h628_st) rfl d629_ok
private def t641 : ShortTree := PF
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,F,F] t641 = true := rfl
private def h643_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d644_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 6 d644_tl = true := rfl
private def d645 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 5) d645 = true := rfl
private def d644_l5 : List DesubTree := d645 :: d644_tl
private theorem d644_l5_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 5 d644_l5 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d646 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d646_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 4) d646 = true := rfl
private def d644_l4 : List DesubTree := d646 :: d644_l5
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 4 d644_l4 = true := checkDesubChildren_cons_of d646_ok d644_l5_ok
private def d647 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 3) d647 = true := rfl
private def d644_l3 : List DesubTree := d647 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 3 d644_l3 = true := checkDesubChildren_cons_of d647_ok d644_l4_ok
private def d648_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d648_tl_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 5 d648_tl = true := rfl
private def d649 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setP 0 2).setS 1 4) d649 = true := rfl
private def d648_l4 : List DesubTree := d649 :: d648_tl
private theorem d648_l4_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 4 d648_l4 = true := checkDesubChildren_cons_of d649_ok d648_tl_ok
private def d650 : DesubTree := (DG 0 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setP 0 2).setS 1 3) d650 = true := rfl
private def d648_l3 : List DesubTree := d650 :: d648_l4
private theorem d648_l3_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 3 d648_l3 = true := checkDesubChildren_cons_of d650_ok d648_l4_ok
private def d651 : DesubTree := (DG 0 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setP 0 2).setS 1 2) d651 = true := rfl
private def d648_l2 : List DesubTree := d651 :: d648_l3
private theorem d648_l2_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 2 d648_l2 = true := checkDesubChildren_cons_of d651_ok d648_l3_ok
private def d652 : DesubTree := (DG 0 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setP 0 2).setS 1 1) d652 = true := rfl
private def d648_l1 : List DesubTree := d652 :: d648_l2
private theorem d648_l1_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 1 d648_l1 = true := checkDesubChildren_cons_of d652_ok d648_l2_ok
private def d653 : DesubTree := (DG 0 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setP 0 2).setS 1 0) d653 = true := rfl
private def d648_l0 : List DesubTree := d653 :: d648_l1
private theorem d648_l0_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setP 0 2) 1 T 0 d648_l0 = true := checkDesubChildren_cons_of d653_ok d648_l1_ok
private def d648 : DesubTree := BS 1 d648_l0
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 2) d648 = true := checkDesubTree_branchS_of rfl d648_l0_ok
private def d644_l2 : List DesubTree := d648 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 2 d644_l2 = true := checkDesubChildren_cons_of d648_ok d644_l3_ok
private def d654 : DesubTree := (DR 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 1) d654 = true := rfl
private def d644_l1 : List DesubTree := d654 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 1 d644_l1 = true := checkDesubChildren_cons_of d654_ok d644_l2_ok
private def d655 : DesubTree := (DR 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setP 0 0) d655 = true := rfl
private def d644_l0 : List DesubTree := d655 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 F 0 d644_l0 = true := checkDesubChildren_cons_of d655_ok d644_l1_ok
private def d644 : DesubTree := BP 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h643_st A0 d644 = true := checkDesubTree_branchP_of rfl d644_l0_ok
private def h643 : HereWit := HD d644
private theorem h643_ok : checkHereWit certSigmaS1Tbl st_2120 3 [T,F,F,T,T,F,F,T,F,F,T] h643 = true := checkHereWit_deadDesub_of (st' := h643_st) rfl d644_ok
private def t656 : ShortTree := (SL (HS (SW 2600 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t656 = true := rfl
private def t657 : ShortTree := (SL (DF 2))
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t657 = true := rfl
private def t642 : ShortTree := SN (some h643) t656 t657
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,F,T] t642 = true := checkShortTree_node_of h643_ok t656_ok t657_ok
private def t627 : ShortTree := SN (some h628) t641 t642
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,F] t627 = true := checkShortTree_node_of h628_ok t641_ok t642_ok
private def t658 : ShortTree := PF
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F,T] t658 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t658
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,F] t625 = true := checkShortTree_node_of h626_ok t627_ok t658_ok
private def t659 : ShortTree := PF
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T,T] t659 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t659
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F,T] t623 = true := checkShortTree_node_of h624_ok t625_ok t659_ok
private def t608 : ShortTree := SN (some h609) t622 t623
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,F] t608 = true := checkShortTree_node_of h609_ok t622_ok t623_ok
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F,T] t660 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t660
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,F] t606 = true := checkShortTree_node_of h607_ok t608_ok t660_ok
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T,T] t661 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t661
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T,T] t604 = true := checkShortTree_node_of h605_ok t606_ok t661_ok
private def t466 : ShortTree := SN (some h467) t480 t604
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F,T] t466 = true := checkShortTree_node_of h467_ok t480_ok t604_ok
private def t451 : ShortTree := SN (some h452) t465 t466
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,F] t451 = true := checkShortTree_node_of h452_ok t465_ok t466_ok
private def t662 : ShortTree := (PL 2 1)
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F,T] t662 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t662
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t662_ok
private def t663 : ShortTree := (PL 2 1)
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T,T] t663 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t663
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [T] t447 = true := checkShortTree_node_of h448_ok t449_ok t663_ok
private def t62 : ShortTree := SN none t63 t447
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_2120 3 T [] t62 = true := checkShortTree_node_of rfl t63_ok t447_ok
private theorem st_2120_ok : ∃ st mv, certSigmaS1Tbl.get 2120 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2120) (mv := MF 3 T (LS (SW 2586 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t62) rfl (checkSigmaMove_freeze_of rfl rfl t62_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 2601 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2121 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 2602 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 8)) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2122 sl1 = true := rfl

private def st_2123 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T])] 3)
private def h666 : HereWit := (DF 8)
private theorem h666_ok : checkHereWit certSigmaS1Tbl st_2123 2 [F] h666 = true := rfl
private def h668 : HereWit := (DF 8)
private theorem h668_ok : checkHereWit certSigmaS1Tbl st_2123 2 [F,F] h668 = true := rfl
private def t669 : ShortTree := PF
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,F,F] t669 = true := rfl
private def h671 : HereWit := (DF 8)
private theorem h671_ok : checkHereWit certSigmaS1Tbl st_2123 2 [F,F,T] h671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2604 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF) PF))) PF) PF)))
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,F,T,F] t672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2605 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 2606 0 1 0 0 [0,1,3,2,4,5,6,7])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,F,T,T] t673 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t673
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t673_ok
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t674 : ShortTree := (PL 8 0)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F,T] t674 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t674
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [F] t665 = true := checkShortTree_node_of h666_ok t667_ok t674_ok
private def t675 : ShortTree := (PL 8 0)
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [T] t675 = true := rfl
private def t664 : ShortTree := SN none t665 t675
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_2123 2 T [] t664 = true := checkShortTree_node_of rfl t665_ok t675_ok
private theorem st_2123_ok : ∃ st mv, certSigmaS1Tbl.get 2123 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2123) (mv := MF 2 T (LS (SW 2603 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t664) rfl (checkSigmaMove_freeze_of rfl rfl t664_ok)

private def st_2124 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h678 : HereWit := (DF 5)
private theorem h678_ok : checkHereWit certSigmaS1Tbl st_2124 1 [F] h678 = true := rfl
private def h680 : HereWit := (DF 5)
private theorem h680_ok : checkHereWit certSigmaS1Tbl st_2124 1 [F,F] h680 = true := rfl
private def t681 : ShortTree := PF
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,F,F] t681 = true := rfl
private def h683 : HereWit := (DF 5)
private theorem h683_ok : checkHereWit certSigmaS1Tbl st_2124 1 [F,F,T] h683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,F,T,F] t684 = true := rfl
private def t685 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (HS (SW 2608 0 0 0 0 [0,1,2,3,4])))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,F,T,T] t685 = true := rfl
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,F,T] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t679 : ShortTree := SN (some h680) t681 t682
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,F] t679 = true := checkShortTree_node_of h680_ok t681_ok t682_ok
private def t686 : ShortTree := (PL 5 0)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F,T] t686 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t686
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [F] t677 = true := checkShortTree_node_of h678_ok t679_ok t686_ok
private def t687 : ShortTree := (PL 5 0)
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [T] t687 = true := rfl
private def t676 : ShortTree := SN none t677 t687
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_2124 1 T [] t676 = true := checkShortTree_node_of rfl t677_ok t687_ok
private theorem st_2124_ok : ∃ st mv, certSigmaS1Tbl.get 2124 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2124) (mv := MF 1 T (LS (SW 2607 0 1 0 0 [0,1,2,3,4,5,6])) t676) rfl (checkSigmaMove_freeze_of rfl rfl t676_ok)

private def st_2125 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t689 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_2125 0 F [F] t689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_2125 0 F [T] t690 = true := rfl
private def t688 : ShortTree := SN none t689 t690
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_2125 0 F [] t688 = true := checkShortTree_node_of rfl t689_ok t690_ok
private theorem st_2125_ok : ∃ st mv, certSigmaS1Tbl.get 2125 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2125) (mv := MF 0 F (LS (SW 2609 0 0 0 0 [0,1,2])) t688) rfl (checkSigmaMove_freeze_of rfl rfl t688_ok)

private def st_2126 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 1)
private def h693 : HereWit := (DF 5)
private theorem h693_ok : checkHereWit certSigmaS1Tbl st_2126 1 [F] h693 = true := rfl
private def h695 : HereWit := (DF 5)
private theorem h695_ok : checkHereWit certSigmaS1Tbl st_2126 1 [F,F] h695 = true := rfl
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,F,F] t696 = true := rfl
private def h698 : HereWit := (DF 5)
private theorem h698_ok : checkHereWit certSigmaS1Tbl st_2126 1 [F,F,T] h698 = true := rfl
private def t699 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 2611 0 0 0 0 [0,1,2,4,3]))) PF) PF))) PF) PF)))
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,F,T,F] t699 = true := rfl
private def t700 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 6))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,F,T,T] t700 = true := rfl
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,F,T] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t694 : ShortTree := SN (some h695) t696 t697
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,F] t694 = true := checkShortTree_node_of h695_ok t696_ok t697_ok
private def t701 : ShortTree := (PL 5 0)
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F,T] t701 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t701
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [F] t692 = true := checkShortTree_node_of h693_ok t694_ok t701_ok
private def t702 : ShortTree := (PL 5 0)
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [T] t702 = true := rfl
private def t691 : ShortTree := SN none t692 t702
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_2126 1 T [] t691 = true := checkShortTree_node_of rfl t692_ok t702_ok
private theorem st_2126_ok : ∃ st mv, certSigmaS1Tbl.get 2126 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2126) (mv := MF 1 T (LS (SW 2610 0 1 0 0 [0,1,2,3,4,5,6])) t691) rfl (checkSigmaMove_freeze_of rfl rfl t691_ok)

private def st_2127 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def t704 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (HS (SW 2613 0 0 0 0 [0,1,2,4,3]))) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 2614 0 0 0 0 [0,1,2,4,3]))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_2127 1 F [F] t704 = true := rfl
private def t705 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_2127 1 F [T] t705 = true := rfl
private def t703 : ShortTree := SN none t704 t705
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_2127 1 F [] t703 = true := checkShortTree_node_of rfl t704_ok t705_ok
private theorem st_2127_ok : ∃ st mv, certSigmaS1Tbl.get 2127 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2127) (mv := MF 1 F (LS (SW 2612 0 1 0 0 [0,1,2,3,4,5,6])) t703) rfl (checkSigmaMove_freeze_of rfl rfl t703_ok)

private def st_2128 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T])] 3)
private def t706 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2616 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_2128 2 T [] t706 = true := rfl
private theorem st_2128_ok : ∃ st mv, certSigmaS1Tbl.get 2128 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2128) (mv := MF 2 T (LS (SW 2615 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t706) rfl (checkSigmaMove_freeze_of rfl rfl t706_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 2617 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2129 sl2 = true := rfl

private def st_2130 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 3)
private def h709 : HereWit := (DF 8)
private theorem h709_ok : checkHereWit certSigmaS1Tbl st_2130 2 [F] h709 = true := rfl
private def h711 : HereWit := (DF 8)
private theorem h711_ok : checkHereWit certSigmaS1Tbl st_2130 2 [F,F] h711 = true := rfl
private def t712 : ShortTree := PF
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,F,F] t712 = true := rfl
private def h714 : HereWit := (DF 8)
private theorem h714_ok : checkHereWit certSigmaS1Tbl st_2130 2 [F,F,T] h714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2619 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,F,T,F] t715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 2620 0 1 0 0 [0,1,3,2,4,5,6,7])))) (PL 8 0))) PF) PF)) PF) PF)
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,F,T,T] t716 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,F,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,F] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def t717 : ShortTree := (PL 8 0)
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F,T] t717 = true := rfl
private def t708 : ShortTree := SN (some h709) t710 t717
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [F] t708 = true := checkShortTree_node_of h709_ok t710_ok t717_ok
private def t718 : ShortTree := (PL 8 0)
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [T] t718 = true := rfl
private def t707 : ShortTree := SN none t708 t718
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_2130 2 T [] t707 = true := checkShortTree_node_of rfl t708_ok t718_ok
private theorem st_2130_ok : ∃ st mv, certSigmaS1Tbl.get 2130 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2130) (mv := MF 2 T (LS (SW 2618 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t707) rfl (checkSigmaMove_freeze_of rfl rfl t707_ok)

private def st_2131 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def t720 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_2131 1 F [F] t720 = true := rfl
private def t721 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 2622 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_2131 1 F [T] t721 = true := rfl
private def t719 : ShortTree := SN none t720 t721
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_2131 1 F [] t719 = true := checkShortTree_node_of rfl t720_ok t721_ok
private theorem st_2131_ok : ∃ st mv, certSigmaS1Tbl.get 2131 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2131) (mv := MF 1 F (LS (SW 2621 0 1 0 0 [0,1,2,3,4,5,6])) t719) rfl (checkSigmaMove_freeze_of rfl rfl t719_ok)

private def st_2132 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 3)
private def h724 : HereWit := (DF 8)
private theorem h724_ok : checkHereWit certSigmaS1Tbl st_2132 2 [F] h724 = true := rfl
private def h726 : HereWit := (DF 8)
private theorem h726_ok : checkHereWit certSigmaS1Tbl st_2132 2 [F,F] h726 = true := rfl
private def t727 : ShortTree := PF
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,F,F] t727 = true := rfl
private def h729 : HereWit := (DF 8)
private theorem h729_ok : checkHereWit certSigmaS1Tbl st_2132 2 [F,F,T] h729 = true := rfl
private def t730 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2624 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 2625 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2626 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF) PF))) PF) PF)))
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,F,T,F] t730 = true := rfl
private def t731 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (PL 8 0))) PF) PF)) PF) PF)
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,F,T,T] t731 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,F,T] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,F] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t732 : ShortTree := (PL 8 0)
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F,T] t732 = true := rfl
private def t723 : ShortTree := SN (some h724) t725 t732
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [F] t723 = true := checkShortTree_node_of h724_ok t725_ok t732_ok
private def t733 : ShortTree := (PL 8 0)
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [T] t733 = true := rfl
private def t722 : ShortTree := SN none t723 t733
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_2132 2 T [] t722 = true := checkShortTree_node_of rfl t723_ok t733_ok
private theorem st_2132_ok : ∃ st mv, certSigmaS1Tbl.get 2132 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2132) (mv := MF 2 T (LS (SW 2623 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t722) rfl (checkSigmaMove_freeze_of rfl rfl t722_ok)

private def st_2133 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def h736 : HereWit := (DF 8)
private theorem h736_ok : checkHereWit certSigmaS1Tbl st_2133 2 [F] h736 = true := rfl
private def h738 : HereWit := (DF 8)
private theorem h738_ok : checkHereWit certSigmaS1Tbl st_2133 2 [F,F] h738 = true := rfl
private def t739 : ShortTree := PF
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,F,F] t739 = true := rfl
private def h741 : HereWit := (DF 8)
private theorem h741_ok : checkHereWit certSigmaS1Tbl st_2133 2 [F,F,T] h741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2628 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2629 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF) PF))) PF) PF)))
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,F,T,F] t742 = true := rfl
private def t743 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2630 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,F,T,T] t743 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,F,T] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,F] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t744 : ShortTree := (PL 8 0)
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F,T] t744 = true := rfl
private def t735 : ShortTree := SN (some h736) t737 t744
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [F] t735 = true := checkShortTree_node_of h736_ok t737_ok t744_ok
private def t745 : ShortTree := (PL 8 0)
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [T] t745 = true := rfl
private def t734 : ShortTree := SN none t735 t745
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_2133 2 T [] t734 = true := checkShortTree_node_of rfl t735_ok t745_ok
private theorem st_2133_ok : ∃ st mv, certSigmaS1Tbl.get 2133 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2133) (mv := MF 2 T (LS (SW 2627 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t734) rfl (checkSigmaMove_freeze_of rfl rfl t734_ok)

private def st_2134 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T])] 3)
private def h748 : HereWit := (DF 8)
private theorem h748_ok : checkHereWit certSigmaS1Tbl st_2134 2 [F] h748 = true := rfl
private def h750 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h750_ok : checkHereWit certSigmaS1Tbl st_2134 2 [F,F] h750 = true := rfl
private def t751 : ShortTree := PF
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,F,F] t751 = true := rfl
private def h753 : HereWit := (DF 8)
private theorem h753_ok : checkHereWit certSigmaS1Tbl st_2134 2 [T,F,F] h753 = true := rfl
private def h755 : HereWit := (DF 3)
private theorem h755_ok : checkHereWit certSigmaS1Tbl st_2134 2 [F,T,F,F] h755 = true := rfl
private def h757 : HereWit := (DF 8)
private theorem h757_ok : checkHereWit certSigmaS1Tbl st_2134 2 [F,F,T,F,F] h757 = true := rfl
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,F,F,T,F,F] t758 = true := rfl
private def h760 : HereWit := (HS (SW 2632 0 1 0 0 [0,1,3,2,4,5,6,7]))
private theorem h760_ok : checkHereWit certSigmaS1Tbl st_2134 2 [T,F,F,T,F,F] h760 = true := rfl
private def t761 : ShortTree := PF
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,T,F,F,T,F,F] t761 = true := rfl
private def h763 : HereWit := (DF 3)
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_2134 2 [T,T,F,F,T,F,F] h763 = true := rfl
private def t764 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 8)) (SN (some (DF 3)) (SL (DF 8)) PF) (SN (some (DF 3)) (SL (HS (SW 2633 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF))) PF)
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,T,T,F,F,T,F,F] t764 = true := rfl
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,T,T,F,F,T,F,F] t765 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,T,F,F,T,F,F] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,F,F,T,F,F] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,F,T,F,F] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t766 : ShortTree := PF
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,F,T,F,F] t766 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t766
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,T,F,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t766_ok
private def h768 : HereWit := (DF 3)
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_2134 2 [T,T,F,F] h768 = true := rfl
private def h770 : HereWit := (DF 8)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_2134 2 [F,T,T,F,F] h770 = true := rfl
private def t771 : ShortTree := (PR 8 0)
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,F,T,T,F,F] t771 = true := rfl
private def h773 : HereWit := (DF 3)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_2134 2 [T,F,T,T,F,F] h773 = true := rfl
private def t774 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2634 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) (PR 8 0))) PF)
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,T,F,T,T,F,F] t774 = true := rfl
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,T,F,T,T,F,F] t775 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t775
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,F,T,T,F,F] t772 = true := checkShortTree_node_of h773_ok t774_ok t775_ok
private def t769 : ShortTree := SN (some h770) t771 t772
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,T,T,F,F] t769 = true := checkShortTree_node_of h770_ok t771_ok t772_ok
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,T,T,F,F] t776 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t776
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,T,F,F] t767 = true := checkShortTree_node_of h768_ok t769_ok t776_ok
private def t752 : ShortTree := SN (some h753) t754 t767
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,F,F] t752 = true := checkShortTree_node_of h753_ok t754_ok t767_ok
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F,F] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def t777 : ShortTree := (PR 8 0)
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T,F] t777 = true := rfl
private def t747 : ShortTree := SN (some h748) t749 t777
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [F] t747 = true := checkShortTree_node_of h748_ok t749_ok t777_ok
private def t778 : ShortTree := (PR 8 0)
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [T] t778 = true := rfl
private def t746 : ShortTree := SN none t747 t778
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_2134 2 F [] t746 = true := checkShortTree_node_of rfl t747_ok t778_ok
private theorem st_2134_ok : ∃ st mv, certSigmaS1Tbl.get 2134 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2134) (mv := MF 2 F (LS (SW 2631 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t746) rfl (checkSigmaMove_freeze_of rfl rfl t746_ok)

private def st_2135 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 1)
private def h781 : HereWit := (DF 5)
private theorem h781_ok : checkHereWit certSigmaS1Tbl st_2135 1 [F] h781 = true := rfl
private def h783 : HereWit := (DF 6)
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_2135 1 [F,F] h783 = true := rfl
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [F,F,F] t784 = true := rfl
private def h786 : HereWit := (DF 5)
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_2135 1 [T,F,F] h786 = true := rfl
private def t787 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (HS (SW 2636 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) PF)
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [F,T,F,F] t787 = true := rfl
private def t788 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 6))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [T,T,F,F] t788 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [T,F,F] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [F,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t789 : ShortTree := (PR 5 0)
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [T,F] t789 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t789
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [F] t780 = true := checkShortTree_node_of h781_ok t782_ok t789_ok
private def t790 : ShortTree := (PR 5 0)
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [T] t790 = true := rfl
private def t779 : ShortTree := SN none t780 t790
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_2135 1 F [] t779 = true := checkShortTree_node_of rfl t780_ok t790_ok
private theorem st_2135_ok : ∃ st mv, certSigmaS1Tbl.get 2135 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2135) (mv := MF 1 F (LS (SW 2635 0 1 0 0 [0,1,2,3,4,5,6])) t779) rfl (checkSigmaMove_freeze_of rfl rfl t779_ok)

private def st_2136 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h793 : HereWit := (DF 5)
private theorem h793_ok : checkHereWit certSigmaS1Tbl st_2136 1 [F] h793 = true := rfl
private def h795 : HereWit := (DF 6)
private theorem h795_ok : checkHereWit certSigmaS1Tbl st_2136 1 [F,F] h795 = true := rfl
private def t796 : ShortTree := PF
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [F,F,F] t796 = true := rfl
private def h798 : HereWit := (DF 5)
private theorem h798_ok : checkHereWit certSigmaS1Tbl st_2136 1 [T,F,F] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [F,T,F,F] t799 = true := rfl
private def t800 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2638 0 0 0 0 [0,1,2,3,4])))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [T,T,F,F] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [T,F,F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [F,F] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t801 : ShortTree := (PR 5 0)
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [T,F] t801 = true := rfl
private def t792 : ShortTree := SN (some h793) t794 t801
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [F] t792 = true := checkShortTree_node_of h793_ok t794_ok t801_ok
private def t802 : ShortTree := (PR 5 0)
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [T] t802 = true := rfl
private def t791 : ShortTree := SN none t792 t802
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_2136 1 F [] t791 = true := checkShortTree_node_of rfl t792_ok t802_ok
private theorem st_2136_ok : ∃ st mv, certSigmaS1Tbl.get 2136 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2136) (mv := MF 1 F (LS (SW 2637 0 1 0 0 [0,1,2,3,4,5,6])) t791) rfl (checkSigmaMove_freeze_of rfl rfl t791_ok)

private def st_2137 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def h805 : HereWit := (DF 0)
private theorem h805_ok : checkHereWit certSigmaS1Tbl st_2137 0 [F] h805 = true := rfl
private def h807 : HereWit := (DF 1)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_2137 0 [F,F] h807 = true := rfl
private def t808 : ShortTree := PF
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [F,F,F] t808 = true := rfl
private def h810 : HereWit := (DF 0)
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_2137 0 [T,F,F] h810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [F,T,F,F] t811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [T,T,F,F] t812 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [T,F,F] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [F,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t813 : ShortTree := (PR 0 0)
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [T,F] t813 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t813
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [F] t804 = true := checkShortTree_node_of h805_ok t806_ok t813_ok
private def t814 : ShortTree := (PR 0 0)
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [T] t814 = true := rfl
private def t803 : ShortTree := SN none t804 t814
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_2137 0 F [] t803 = true := checkShortTree_node_of rfl t804_ok t814_ok
private theorem st_2137_ok : ∃ st mv, certSigmaS1Tbl.get 2137 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2137) (mv := MF 0 F (LS (SW 2639 0 0 0 0 [0,1,2])) t803) rfl (checkSigmaMove_freeze_of rfl rfl t803_ok)

private def st_2138 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def h817 : HereWit := (DF 5)
private theorem h817_ok : checkHereWit certSigmaS1Tbl st_2138 1 [F] h817 = true := rfl
private def h819 : HereWit := (DF 6)
private theorem h819_ok : checkHereWit certSigmaS1Tbl st_2138 1 [F,F] h819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [F,F,F] t820 = true := rfl
private def h822 : HereWit := (DF 5)
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_2138 1 [T,F,F] h822 = true := rfl
private def t823 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (HS (SW 2641 0 0 0 0 [0,1,2,4,3]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (HS (SW 2642 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) PF)
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [F,T,F,F] t823 = true := rfl
private def t824 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [T,T,F,F] t824 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [T,F,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [F,F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t825 : ShortTree := (PR 5 0)
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [T,F] t825 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t825
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [F] t816 = true := checkShortTree_node_of h817_ok t818_ok t825_ok
private def t826 : ShortTree := (PR 5 0)
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [T] t826 = true := rfl
private def t815 : ShortTree := SN none t816 t826
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_2138 1 F [] t815 = true := checkShortTree_node_of rfl t816_ok t826_ok
private theorem st_2138_ok : ∃ st mv, certSigmaS1Tbl.get 2138 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2138) (mv := MF 1 F (LS (SW 2640 0 1 0 0 [0,1,2,3,4,5,6])) t815) rfl (checkSigmaMove_freeze_of rfl rfl t815_ok)

private def st_2139 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 3)
private def t827 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2644 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SL (DF 8)) PF) (SN (some (DF 3)) (SL (DF 8)) PF))) PF) PF))) PF) (PR 8 0))) (PR 8 0)) (PR 8 0))
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_2139 2 F [] t827 = true := rfl
private theorem st_2139_ok : ∃ st mv, certSigmaS1Tbl.get 2139 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2139) (mv := MF 2 F (LS (SW 2643 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t827) rfl (checkSigmaMove_freeze_of rfl rfl t827_ok)

theorem sigmaS1P30_ok :
    ∀ i, 2116 ≤ i → i < 2140 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2128
  · 
    by_cases h1 : i < 2122
    · 
      by_cases h2 : i < 2119
      · 
        by_cases h3 : i < 2117
        · exact (by omega : 2116 = i) ▸ st_2116_ok
        · 
          by_cases h4 : i < 2118
          · exact (by omega : 2117 = i) ▸ st_2117_ok
          · exact (by omega : 2118 = i) ▸ st_2118_ok
      · 
        by_cases h5 : i < 2120
        · exact (by omega : 2119 = i) ▸ st_2119_ok
        · 
          by_cases h6 : i < 2121
          · exact (by omega : 2120 = i) ▸ st_2120_ok
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2122; omega)
    · 
      by_cases h7 : i < 2125
      · 
        by_cases h8 : i < 2123
        · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2123; omega)
        · 
          by_cases h9 : i < 2124
          · exact (by omega : 2123 = i) ▸ st_2123_ok
          · exact (by omega : 2124 = i) ▸ st_2124_ok
      · 
        by_cases h10 : i < 2126
        · exact (by omega : 2125 = i) ▸ st_2125_ok
        · 
          by_cases h11 : i < 2127
          · exact (by omega : 2126 = i) ▸ st_2126_ok
          · exact (by omega : 2127 = i) ▸ st_2127_ok
  · 
    by_cases h12 : i < 2134
    · 
      by_cases h13 : i < 2131
      · 
        by_cases h14 : i < 2129
        · exact (by omega : 2128 = i) ▸ st_2128_ok
        · 
          by_cases h15 : i < 2130
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2130; omega)
          · exact (by omega : 2130 = i) ▸ st_2130_ok
      · 
        by_cases h16 : i < 2132
        · exact (by omega : 2131 = i) ▸ st_2131_ok
        · 
          by_cases h17 : i < 2133
          · exact (by omega : 2132 = i) ▸ st_2132_ok
          · exact (by omega : 2133 = i) ▸ st_2133_ok
    · 
      by_cases h18 : i < 2137
      · 
        by_cases h19 : i < 2135
        · exact (by omega : 2134 = i) ▸ st_2134_ok
        · 
          by_cases h20 : i < 2136
          · exact (by omega : 2135 = i) ▸ st_2135_ok
          · exact (by omega : 2136 = i) ▸ st_2136_ok
      · 
        by_cases h21 : i < 2138
        · exact (by omega : 2137 = i) ▸ st_2137_ok
        · 
          by_cases h22 : i < 2139
          · exact (by omega : 2138 = i) ▸ st_2138_ok
          · exact (by omega : 2139 = i) ▸ st_2139_ok

end SigmaS1P30

end XYXAvoid
