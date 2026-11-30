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
# Pure-Kernel `W_sigma` Verification Part 28 for `S1` (states 2068..2114)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P28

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

private def st_2068 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F])] 3)
private def lst_2068 : SState := ⟨st_2068.frags, setBit4 st_2068.lmask 2⟩
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2068 A0 0 F 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2068 (A0.setP 0 0) 1 T 4 d1_tl = true := rfl
private def d2 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl lst_2068 ((A0.setP 0 0).setS 1 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2068 (A0.setP 0 0) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl lst_2068 ((A0.setP 0 0).setS 1 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2068 (A0.setP 0 0) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DG 2 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl lst_2068 ((A0.setP 0 0).setS 1 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2068 (A0.setP 0 0) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DG 2 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl lst_2068 ((A0.setP 0 0).setS 1 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2068 (A0.setP 0 0) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl lst_2068 (A0.setP 0 0) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2068 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl lst_2068 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def h8 : HereWit := (HS (SW 2800 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h8_ok : checkHereWit certSigmaS1Tbl st_2068 2 [F] h8 = true := rfl
private def h10 : HereWit := (DF 3)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_2068 2 [F,F] h10 = true := rfl
private def t11 : ShortTree := PF
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,F,F] t11 = true := rfl
private def h13 : HereWit := (DF 8)
private theorem h13_ok : checkHereWit certSigmaS1Tbl st_2068 2 [T,F,F] h13 = true := rfl
private def h15 : HereWit := (DF 8)
private theorem h15_ok : checkHereWit certSigmaS1Tbl st_2068 2 [F,T,F,F] h15 = true := rfl
private def h17 : HereWit := (DF 3)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_2068 2 [F,F,T,F,F] h17 = true := rfl
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,F,F,T,F,F] t18 = true := rfl
private def h20 : HereWit := (DF 3)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_2068 2 [T,F,F,T,F,F] h20 = true := rfl
private def t21 : ShortTree := PF
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,T,F,F,T,F,F] t21 = true := rfl
private def h23 : HereWit := (DF 8)
private theorem h23_ok : checkHereWit certSigmaS1Tbl st_2068 2 [T,T,F,F,T,F,F] h23 = true := rfl
private def h25 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_2068 2 [F,T,T,F,F,T,F,F] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 3)) PF)))
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,F,T,T,F,F,T,F,F] t26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,F,T,T,F,F,T,F,F] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,T,T,F,F,T,F,F] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t28 : ShortTree := PF
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,T,T,F,F,T,F,F] t28 = true := rfl
private def t22 : ShortTree := SN (some h23) t24 t28
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,T,F,F,T,F,F] t22 = true := checkShortTree_node_of h23_ok t24_ok t28_ok
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,F,F,T,F,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,F,T,F,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,F,T,F,F] t29 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t29
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,T,F,F] t14 = true := checkShortTree_node_of h15_ok t16_ok t29_ok
private def t30 : ShortTree := (PR 8 0)
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,T,F,F] t30 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t30
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,F,F] t12 = true := checkShortTree_node_of h13_ok t14_ok t30_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F,F] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t31 : ShortTree := (PR 8 0)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T,F] t31 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t31
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [F] t7 = true := checkShortTree_node_of h8_ok t9_ok t31_ok
private def t32 : ShortTree := (PR 8 0)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [T] t32 = true := rfl
private def t6 : ShortTree := SN none t7 t32
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2068 2 F [] t6 = true := checkShortTree_node_of rfl t7_ok t32_ok
private theorem st_2068_ok : ∃ st mv, certSigmaS1Tbl.get 2068 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2068) (mv := MF 2 F (LD d0) t6) rfl (checkSigmaMove_freeze_of rfl d0_ok t6_ok)

private def st_2069 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def t33 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2494 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2495 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) (PR 8 0))) PF) (PR 3 2))) (PR 8 0))
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_2069 2 F [] t33 = true := rfl
private theorem st_2069_ok : ∃ st mv, certSigmaS1Tbl.get 2069 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2069) (mv := MF 2 F (LS (SW 2493 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t33) rfl (checkSigmaMove_freeze_of rfl rfl t33_ok)

private def st_2070 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 3)
private def h36 : HereWit := (DF 8)
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_2070 2 [F] h36 = true := rfl
private def t37 : ShortTree := (PR 8 0)
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F,F] t37 = true := rfl
private def h39 : HereWit := (DF 8)
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_2070 2 [T,F] h39 = true := rfl
private def h41 : HereWit := (DF 8)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_2070 2 [F,T,F] h41 = true := rfl
private def h43 : HereWit := (DF 3)
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_2070 2 [F,F,T,F] h43 = true := rfl
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F,F,F,T,F] t44 = true := rfl
private def h46 : HereWit := (HS (SW 2497 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_2070 2 [T,F,F,T,F] h46 = true := rfl
private def t47 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF))) PF)
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F,T,F,F,T,F] t47 = true := rfl
private def t48 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2498 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SL (DF 8)) PF)) PF) PF)) PF)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T,T,F,F,T,F] t48 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T,F,F,T,F] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F,F,T,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t49 : ShortTree := PF
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T,F,T,F] t49 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t49
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F,T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t49_ok
private def t50 : ShortTree := (PR 3 2)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T,T,F] t50 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t50
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t50_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [F] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t51 : ShortTree := (PR 8 0)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [T] t51 = true := rfl
private def t34 : ShortTree := SN none t35 t51
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2070 2 F [] t34 = true := checkShortTree_node_of rfl t35_ok t51_ok
private theorem st_2070_ok : ∃ st mv, certSigmaS1Tbl.get 2070 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2070) (mv := MF 2 F (LS (SW 2496 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t34) rfl (checkSigmaMove_freeze_of rfl rfl t34_ok)

private def st_2071 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 7)
private def h54 : HereWit := (HS (SW 2736 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F] h54 = true := rfl
private def h56 : HereWit := (DF 2)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F] t57 = true := rfl
private def h59 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F] h59 = true := rfl
private def h61 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,F] h61 = true := rfl
private def h63 : HereWit := (DF 2)
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,F] h63 = true := rfl
private def t64 : ShortTree := PF
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,F] t64 = true := rfl
private def h66 : HereWit := (DF 2)
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,F] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,F] t67 = true := rfl
private def h69 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7)]),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,F] h69 = true := rfl
private def h71 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h71_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T,F,F] h71 = true := rfl
private def h73 : HereWit := (DF 2)
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,T,F,F,T,F,F] h73 = true := rfl
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,T,F,F,T,F,F] t74 = true := rfl
private def h76 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,T,F,F,T,F,F] h76 = true := rfl
private def t77 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,T,F,F,T,F,F] t77 = true := rfl
private def t78 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0)]),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))) (SL (DF 2)) PF)
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,T,F,F,T,F,F] t78 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t78
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,T,F,F,T,F,F] t75 = true := checkShortTree_node_of h76_ok t77_ok t78_ok
private def t72 : ShortTree := SN (some h73) t74 t75
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T,F,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t75_ok
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T,F,F] t79 = true := rfl
private def t70 : ShortTree := SN (some h71) t72 t79
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,F] t70 = true := checkShortTree_node_of h71_ok t72_ok t79_ok
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,F] t80 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t80
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t80_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,F] t81 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t81
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t81_ok
private def h83 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7)]),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0)]),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F] h83 = true := rfl
private def h85 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h85_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F] h85 = true := rfl
private def h87 : HereWit := (DF 2)
private theorem h87_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,T,F,F] h87 = true := rfl
private def t88 : ShortTree := PF
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,T,F,F] t88 = true := rfl
private def h90 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,T,F,F] h90 = true := rfl
private def h92 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,F,T,T,F,F] h92 = true := rfl
private def h94 : HereWit := (DF 2)
private theorem h94_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,F,T,T,F,F] h94 = true := rfl
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,F,T,T,F,F] t95 = true := rfl
private def h97 : HereWit := (DF 2)
private theorem h97_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,F,T,T,F,F] h97 = true := rfl
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,F,T,T,F,F] t98 = true := rfl
private def h100 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,F,T,T,F,F] h100 = true := rfl
private def t101 : ShortTree := (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t101 = true := rfl
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t102 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,F,T,T,F,F] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def t96 : ShortTree := SN (some h97) t98 t99
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,F,T,T,F,F] t96 = true := checkShortTree_node_of h97_ok t98_ok t99_ok
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,F,T,T,F,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,F,T,T,F,F] t103 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t103
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,T,F,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t103_ok
private def h105 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,T,F,F] h105 = true := rfl
private def h107 : HereWit := (DF 2)
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T,T,F,F] h107 = true := rfl
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T,T,F,F] t108 = true := rfl
private def h110 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T,T,F,F,T,T,F,F] h110 = true := rfl
private def t111 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T,T,F,F,T,T,F,F] t111 = true := rfl
private def t112 : ShortTree := PF
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T,T,F,F,T,T,F,F] t112 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t112
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T,T,F,F] t109 = true := checkShortTree_node_of h110_ok t111_ok t112_ok
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,T,F,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,T,F,F] t113 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t113
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,T,F,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t113_ok
private def t89 : ShortTree := SN (some h90) t91 t104
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,T,F,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t104_ok
private def t86 : ShortTree := SN (some h87) t88 t89
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F] t86 = true := checkShortTree_node_of h87_ok t88_ok t89_ok
private def h115 : HereWit := (HD (BP 0 [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7)]),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h115_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T,T,F,F] h115 = true := rfl
private def h117 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,T,T,F,F] h117 = true := rfl
private def h119 : HereWit := (DF 2)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,T,T,F,F] h119 = true := rfl
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,T,T,F,F] t120 = true := rfl
private def h122 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h122_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,T,T,F,F] h122 = true := rfl
private def t123 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,T,T,F,F] t123 = true := rfl
private def h125 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]))
private theorem h125_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,T,T,F,F] h125 = true := rfl
private def t126 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]))))
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,T,T,F,F] t126 = true := rfl
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,T,T,F,F] t127 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t127
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,T,T,F,F] t124 = true := checkShortTree_node_of h125_ok t126_ok t127_ok
private def t121 : ShortTree := SN (some h122) t123 t124
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,T,T,F,F] t121 = true := checkShortTree_node_of h122_ok t123_ok t124_ok
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,T,T,F,F] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,T,T,F,F] t128 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t128
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T,T,F,F] t116 = true := checkShortTree_node_of h117_ok t118_ok t128_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T,T,F,F] t129 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t129
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t129_ok
private def t84 : ShortTree := SN (some h85) t86 t114
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t114_ok
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F] t130 = true := rfl
private def t82 : ShortTree := SN (some h83) t84 t130
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t130_ok
private def t58 : ShortTree := SN (some h59) t60 t82
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t82_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def h132 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F] h132 = true := rfl
private def h134 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F] h134 = true := rfl
private def h136 : HereWit := (DF 2)
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F] h136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F] t137 = true := rfl
private def h139 : HereWit := (HS (SW 2500 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F] h139 = true := rfl
private def h141 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,F,T,F] h141 = true := rfl
private def h143 : HereWit := (DF 2)
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,F,T,F] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,F,T,F] t144 = true := rfl
private def h146 : HereWit := (DF 2)
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,F,T,F] h146 = true := rfl
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,F,T,F] t147 = true := rfl
private def h149 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,F,T,F] h149 = true := rfl
private def t150 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SN (some (DF 2)) PF (SL (HS (SW 2501 0 1 2 0 [6,2,0,1,7,3,5,4,8])))) PF)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,F,T,F] t150 = true := rfl
private def t151 : ShortTree := PF
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,F,T,F] t151 = true := rfl
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,F,T,F] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,F,T,F] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,F,T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,F,T,F] t152 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t152
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F] t140 = true := checkShortTree_node_of h141_ok t142_ok t152_ok
private def h154 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h154_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F] h154 = true := rfl
private def h156 : HereWit := (DF 2)
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T,F] h156 = true := rfl
private def t157 : ShortTree := (PR 2 2)
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T,F] t157 = true := rfl
private def h159 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T,T,F,F,T,F] h159 = true := rfl
private def h161 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h161_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,T,T,F,F,T,F] h161 = true := rfl
private def t162 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 2502 0 1 2 0 [6,2,0,1,7,3,5,4,8]))) (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))) PF))
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,T,T,F,F,T,F] t162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,T,T,F,F,T,F] t163 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T,T,F,F,T,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T,T,F,F,T,F] t164 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t164
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T,F] t158 = true := checkShortTree_node_of h159_ok t160_ok t164_ok
private def t155 : ShortTree := SN (some h156) t157 t158
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t158_ok
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F] t165 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t165
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t165_ok
private def t138 : ShortTree := SN (some h139) t140 t153
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F] t138 = true := checkShortTree_node_of h139_ok t140_ok t153_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F] t166 = true := rfl
private def t133 : ShortTree := SN (some h134) t135 t166
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F] t133 = true := checkShortTree_node_of h134_ok t135_ok t166_ok
private def t167 : ShortTree := (PR 2 2)
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F] t167 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t167
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F] t131 = true := checkShortTree_node_of h132_ok t133_ok t167_ok
private def t53 : ShortTree := SN (some h54) t55 t131
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F] t53 = true := checkShortTree_node_of h54_ok t55_ok t131_ok
private def h169 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T] h169 = true := rfl
private def h171 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T] h171 = true := rfl
private def h173 : HereWit := (DF 2)
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T] h173 = true := rfl
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T] t174 = true := rfl
private def h176 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h176_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T] h176 = true := rfl
private def h178 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,F,T] h178 = true := rfl
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,F,T] h180 = true := rfl
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,F,T] t181 = true := rfl
private def h183 : HereWit := (DF 2)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,F,T] h183 = true := rfl
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,F,T] t184 = true := rfl
private def h186 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,F,T] h186 = true := rfl
private def h188 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h188_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T,F,F,T] h188 = true := rfl
private def t189 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))))
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T,F,F,T] t189 = true := rfl
private def t190 : ShortTree := PF
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T,F,F,T] t190 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t190
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,F,T] t187 = true := checkShortTree_node_of h188_ok t189_ok t190_ok
private def t191 : ShortTree := PF
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,F,T] t191 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t191
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,F,T] t185 = true := checkShortTree_node_of h186_ok t187_ok t191_ok
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,F,T] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,F,T] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,F,T] t192 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t192
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t192_ok
private def h194 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h194_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T] h194 = true := rfl
private def h196 : HereWit := (DF 2)
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T] h196 = true := rfl
private def t197 : ShortTree := (PR 2 2)
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T] t197 = true := rfl
private def h199 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h199_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T,T,F,F,T] h199 = true := rfl
private def h201 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h201_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,T,T,F,F,T] h201 = true := rfl
private def h203 : HereWit := (DF 2)
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,T,T,F,F,T] h203 = true := rfl
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,T,T,F,F,T] t204 = true := rfl
private def h206 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,T,T,F,F,T] h206 = true := rfl
private def t207 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,T,T,F,F,T] t207 = true := rfl
private def t208 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,T,T,F,F,T] t208 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,T,T,F,F,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,T,T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,T,T,F,F,T] t209 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t209
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T,T,F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t209_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T,T,F,F,T] t210 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t210
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T] t198 = true := checkShortTree_node_of h199_ok t200_ok t210_ok
private def t195 : ShortTree := SN (some h196) t197 t198
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t198_ok
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T] t211 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t211
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t211_ok
private def t175 : ShortTree := SN (some h176) t177 t193
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T] t175 = true := checkShortTree_node_of h176_ok t177_ok t193_ok
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def h213 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T] h213 = true := rfl
private def h215 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,T] h215 = true := rfl
private def h217 : HereWit := (DF 2)
private theorem h217_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,T] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,T] t218 = true := rfl
private def h220 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,T] h220 = true := rfl
private def h222 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,F,T,F,T] h222 = true := rfl
private def h224 : HereWit := (DF 2)
private theorem h224_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,F,T,F,F,T,F,T] h224 = true := rfl
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,F,T,F,F,T,F,T] t225 = true := rfl
private def h227 : HereWit := (DF 2)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,F,T,F,F,T,F,T] h227 = true := rfl
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,F,T,F,T] t228 = true := rfl
private def h230 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,F,T,F,T] h230 = true := rfl
private def t231 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,F,T,F,T] t231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,F,T,F,T] t232 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,F,T,F,T] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,F,T,F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,F,T,F,T] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,F,T,F,T] t233 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t233
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,F,T,F,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t233_ok
private def h235 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,T,F,F,T,F,T] h235 = true := rfl
private def h237 : HereWit := (DF 2)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,T,F,F,T,F,T] h237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,T,F,F,T,F,T] t238 = true := rfl
private def h240 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h240_ok : checkHereWit certSigmaS1Tbl st_2071 3 [T,F,T,T,F,F,T,F,T] h240 = true := rfl
private def h242 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_2071 3 [F,T,F,T,T,F,F,T,F,T] h242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))))
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,T,T,F,F,T,F,T] t243 = true := rfl
private def t244 : ShortTree := PF
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,T,T,F,F,T,F,T] t244 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t244
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T,T,F,F,T,F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t244_ok
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T,T,F,F,T,F,T] t245 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t245
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,T,F,F,T,F,T] t239 = true := checkShortTree_node_of h240_ok t241_ok t245_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,T,F,F,T,F,T] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,T,F,F,T,F,T] t246 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t246
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,F,T,F,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t246_ok
private def t219 : ShortTree := SN (some h220) t221 t234
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,F,T,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t234_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,F,T,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T,F,T] t247 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t247
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T,F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t247_ok
private def t248 : ShortTree := PF
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T,F,T] t248 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t248
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,F,T] t212 = true := checkShortTree_node_of h213_ok t214_ok t248_ok
private def t170 : ShortTree := SN (some h171) t172 t212
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t212_ok
private def t249 : ShortTree := (PR 2 2)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T,T] t249 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t249
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [T] t168 = true := checkShortTree_node_of h169_ok t170_ok t249_ok
private def t52 : ShortTree := SN none t53 t168
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2071 3 F [] t52 = true := checkShortTree_node_of rfl t53_ok t168_ok
private theorem st_2071_ok : ∃ st mv, certSigmaS1Tbl.get 2071 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2071) (mv := MF 3 F (LS (SW 2499 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t52) rfl (checkSigmaMove_freeze_of rfl rfl t52_ok)

private def st_2072 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def lst_2072 : SState := ⟨st_2072.frags, setBit4 st_2072.lmask 2⟩
private def d250_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 7 d250_tl = true := rfl
private def d251 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d251_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 6) d251 = true := rfl
private def d250_l6 : List DesubTree := d251 :: d250_tl
private theorem d250_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 6 d250_l6 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d252 : DesubTree := (DR 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 5) d252 = true := rfl
private def d250_l5 : List DesubTree := d252 :: d250_l6
private theorem d250_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 5 d250_l5 = true := checkDesubChildren_cons_of d252_ok d250_l6_ok
private def d253 : DesubTree := (DR 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 4) d253 = true := rfl
private def d250_l4 : List DesubTree := d253 :: d250_l5
private theorem d250_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 4 d250_l4 = true := checkDesubChildren_cons_of d253_ok d250_l5_ok
private def d254 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 3) d254 = true := rfl
private def d250_l3 : List DesubTree := d254 :: d250_l4
private theorem d250_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 3 d250_l3 = true := checkDesubChildren_cons_of d254_ok d250_l4_ok
private def d255 : DesubTree := (DR 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 2) d255 = true := rfl
private def d250_l2 : List DesubTree := d255 :: d250_l3
private theorem d250_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 2 d250_l2 = true := checkDesubChildren_cons_of d255_ok d250_l3_ok
private def d256 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d256_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 1) d256 = true := rfl
private def d250_l1 : List DesubTree := d256 :: d250_l2
private theorem d250_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 1 d250_l1 = true := checkDesubChildren_cons_of d256_ok d250_l2_ok
private def d257 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl lst_2072 (A0.setP 0 0) d257 = true := rfl
private def d250_l0 : List DesubTree := d257 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2072 A0 0 F 0 d250_l0 = true := checkDesubChildren_cons_of d257_ok d250_l1_ok
private def d250 : DesubTree := BP 0 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS1Tbl lst_2072 A0 d250 = true := checkDesubTree_branchP_of rfl d250_l0_ok
private def t259 : ShortTree := (PL 8 1)
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [F] t259 = true := rfl
private def h261 : HereWit := (DF 8)
private theorem h261_ok : checkHereWit certSigmaS1Tbl st_2072 2 [T] h261 = true := rfl
private def t262 : ShortTree := (PL 8 1)
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,F] t262 = true := rfl
private def h264 : HereWit := (DF 2)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_2072 2 [T,T] h264 = true := rfl
private def h266 : HereWit := (DF 2)
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_2072 2 [T,T,F] h266 = true := rfl
private def h268 : HereWit := (DF 8)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_2072 2 [T,T,F,F] h268 = true := rfl
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,F,F] t269 = true := rfl
private def h271 : HereWit := (DF 8)
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_2072 2 [T,T,F,F,T] h271 = true := rfl
private def t272 : ShortTree := (PL 8 1)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,F,T,F] t272 = true := rfl
private def t273 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))) PF (SL (DF 8))) PF) PF)) PF) PF)
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,F,T,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,F] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t274 : ShortTree := PF
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F,T] t274 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t274
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,F] t265 = true := checkShortTree_node_of h266_ok t267_ok t274_ok
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T,T] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [T] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t258 : ShortTree := SN none t259 t260
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_2072 2 T [] t258 = true := checkShortTree_node_of rfl t259_ok t260_ok
private theorem st_2072_ok : ∃ st mv, certSigmaS1Tbl.get 2072 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2072) (mv := MF 2 T (LD d250) t258) rfl (checkSigmaMove_freeze_of rfl d250_ok t258_ok)

private def st_2073 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t276 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 1) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (HS (SW 2504 0 1 0 0 [6,2,0,1,7,3,5,4]))) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (HS (SW 2505 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF))) PF) (PR 8 1))) PF) (PR 2 2))) (PR 8 1))
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_2073 2 F [] t276 = true := rfl
private theorem st_2073_ok : ∃ st mv, certSigmaS1Tbl.get 2073 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2073) (mv := MF 2 F (LS (SW 2503 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def st_2074 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h279 : HereWit := (DF 8)
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_2074 2 [F] h279 = true := rfl
private def t280 : ShortTree := (PR 8 1)
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F,F] t280 = true := rfl
private def h282 : HereWit := (DF 8)
private theorem h282_ok : checkHereWit certSigmaS1Tbl st_2074 2 [T,F] h282 = true := rfl
private def h284 : HereWit := (DF 8)
private theorem h284_ok : checkHereWit certSigmaS1Tbl st_2074 2 [F,T,F] h284 = true := rfl
private def h286 : HereWit := (DF 2)
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_2074 2 [F,F,T,F] h286 = true := rfl
private def t287 : ShortTree := PF
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F,F,F,T,F] t287 = true := rfl
private def h289 : HereWit := (HS (SW 2507 0 1 0 0 [6,2,0,1,7,3,5,4]))
private theorem h289_ok : checkHereWit certSigmaS1Tbl st_2074 2 [T,F,F,T,F] h289 = true := rfl
private def t290 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (HS (SW 2508 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF))) PF)
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F,T,F,F,T,F] t290 = true := rfl
private def t291 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (HS (SW 2509 0 1 0 0 [6,2,0,1,7,3,5,4]))) (SL (DF 8)) PF)) PF) PF)) PF)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T,T,F,F,T,F] t291 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T,F,F,T,F] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F,F,T,F] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T,F,T,F] t292 = true := rfl
private def t283 : ShortTree := SN (some h284) t285 t292
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F,T,F] t283 = true := checkShortTree_node_of h284_ok t285_ok t292_ok
private def t293 : ShortTree := (PR 2 2)
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T,T,F] t293 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t293
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t293_ok
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [F] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t294 : ShortTree := (PR 8 1)
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [T] t294 = true := rfl
private def t277 : ShortTree := SN none t278 t294
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_2074 2 F [] t277 = true := checkShortTree_node_of rfl t278_ok t294_ok
private theorem st_2074_ok : ∃ st mv, certSigmaS1Tbl.get 2074 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2074) (mv := MF 2 F (LS (SW 2506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t277) rfl (checkSigmaMove_freeze_of rfl rfl t277_ok)

private def st_2075 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 3)
private def lst_2075 : SState := ⟨st_2075.frags, setBit4 st_2075.lmask 2⟩
private def d295_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2075 A0 0 F 1 d295_tl = true := rfl
private def d296_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2075 (A0.setP 0 0) 2 T 4 d296_tl = true := rfl
private def d297 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d297_ok : checkDesubTree certSigmaS1Tbl lst_2075 ((A0.setP 0 0).setS 2 3) d297 = true := rfl
private def d296_l3 : List DesubTree := d297 :: d296_tl
private theorem d296_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2075 (A0.setP 0 0) 2 T 3 d296_l3 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d298 : DesubTree := (DG 3 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl lst_2075 ((A0.setP 0 0).setS 2 2) d298 = true := rfl
private def d296_l2 : List DesubTree := d298 :: d296_l3
private theorem d296_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2075 (A0.setP 0 0) 2 T 2 d296_l2 = true := checkDesubChildren_cons_of d298_ok d296_l3_ok
private def d299 : DesubTree := (DG 3 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl lst_2075 ((A0.setP 0 0).setS 2 1) d299 = true := rfl
private def d296_l1 : List DesubTree := d299 :: d296_l2
private theorem d296_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2075 (A0.setP 0 0) 2 T 1 d296_l1 = true := checkDesubChildren_cons_of d299_ok d296_l2_ok
private def d300 : DesubTree := (DG 3 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl lst_2075 ((A0.setP 0 0).setS 2 0) d300 = true := rfl
private def d296_l0 : List DesubTree := d300 :: d296_l1
private theorem d296_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2075 (A0.setP 0 0) 2 T 0 d296_l0 = true := checkDesubChildren_cons_of d300_ok d296_l1_ok
private def d296 : DesubTree := BS 2 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS1Tbl lst_2075 (A0.setP 0 0) d296 = true := checkDesubTree_branchS_of rfl d296_l0_ok
private def d295_l0 : List DesubTree := d296 :: d295_tl
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2075 A0 0 F 0 d295_l0 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d295 : DesubTree := BP 0 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl lst_2075 A0 d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private def t302 : ShortTree := (PL 8 1)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [F] t302 = true := rfl
private def h304 : HereWit := (DF 5)
private theorem h304_ok : checkHereWit certSigmaS1Tbl st_2075 2 [T] h304 = true := rfl
private def t305 : ShortTree := (PL 5 0)
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [T,F] t305 = true := rfl
private def h307 : HereWit := (DF 3)
private theorem h307_ok : checkHereWit certSigmaS1Tbl st_2075 2 [T,T] h307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0)]))) PF (SL (DF 5))) PF) PF)) PF) PF))) PF)
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [T,T,F] t308 = true := rfl
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [T,T,T] t309 = true := rfl
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [T,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [T] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t301 : ShortTree := SN none t302 t303
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_2075 2 T [] t301 = true := checkShortTree_node_of rfl t302_ok t303_ok
private theorem st_2075_ok : ∃ st mv, certSigmaS1Tbl.get 2075 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2075) (mv := MF 2 T (LD d295) t301) rfl (checkSigmaMove_freeze_of rfl d295_ok t301_ok)

private def st_2076 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def t310 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (HS (SW 2511 0 1 0 0 [5,0,3,1,2,6,4]))) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2512 0 1 0 0 [0,5,1,3,2,4,6])))) PF) PF))) PF) (PR 5 0))) PF) (PR 3 2))) (PR 5 0))
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_2076 2 F [] t310 = true := rfl
private theorem st_2076_ok : ∃ st mv, certSigmaS1Tbl.get 2076 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2076) (mv := MF 2 F (LS (SW 2510 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_2077 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def h313 : HereWit := (DF 5)
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_2077 2 [F] h313 = true := rfl
private def t314 : ShortTree := (PR 5 0)
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F,F] t314 = true := rfl
private def h316 : HereWit := (DF 5)
private theorem h316_ok : checkHereWit certSigmaS1Tbl st_2077 2 [T,F] h316 = true := rfl
private def h318 : HereWit := (DF 5)
private theorem h318_ok : checkHereWit certSigmaS1Tbl st_2077 2 [F,T,F] h318 = true := rfl
private def h320 : HereWit := (DF 3)
private theorem h320_ok : checkHereWit certSigmaS1Tbl st_2077 2 [F,F,T,F] h320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F,F,F,T,F] t321 = true := rfl
private def h323 : HereWit := (HS (SW 2514 0 1 0 0 [5,0,3,1,2,6,4]))
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_2077 2 [T,F,F,T,F] h323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF))) PF)
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F,T,F,F,T,F] t324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (HS (SW 2515 0 1 0 0 [5,0,3,1,2,6,4]))) (SL (DF 5)) PF)) PF) PF)) PF)
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T,T,F,F,T,F] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T,F,F,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F,F,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T,F,T,F] t326 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t326
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F,T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t326_ok
private def t327 : ShortTree := (PR 3 2)
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T,T,F] t327 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t327
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T,F] t315 = true := checkShortTree_node_of h316_ok t317_ok t327_ok
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [F] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def t328 : ShortTree := (PR 5 0)
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [T] t328 = true := rfl
private def t311 : ShortTree := SN none t312 t328
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_2077 2 F [] t311 = true := checkShortTree_node_of rfl t312_ok t328_ok
private theorem st_2077_ok : ∃ st mv, certSigmaS1Tbl.get 2077 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2077) (mv := MF 2 F (LS (SW 2513 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t311) rfl (checkSigmaMove_freeze_of rfl rfl t311_ok)

private def st_2078 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t329 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 2517 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF) PF))) PF) (PR 6 1))) PF) (PR 3 2))) (PR 4 0))
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_2078 1 F [] t329 = true := rfl
private theorem st_2078_ok : ∃ st mv, certSigmaS1Tbl.get 2078 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2078) (mv := MF 1 F (LS (SW 2516 0 1 0 0 [0,1,2,3,4,5,6,7])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def st_2079 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h332 : HereWit := (DF 2)
private theorem h332_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F] h332 = true := rfl
private def t333 : ShortTree := (PL 2 1)
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,F] t333 = true := rfl
private def h335 : HereWit := (DF 5)
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F,T] h335 = true := rfl
private def t336 : ShortTree := (PL 5 1)
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,F] t336 = true := rfl
private def h338_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [1] [] [F,T,T,F] [T,F,T,T,F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F])] 7)
private def d339_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d339_tl_ok : checkDesubChildren certSigmaS1Tbl h338_st A0 0 F 1 d339_tl = true := rfl
private def d340_tl : List DesubTree := [(DG 0 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d340_tl_ok : checkDesubChildren certSigmaS1Tbl h338_st (A0.setP 0 0) 1 T 4 d340_tl = true := rfl
private def d341 : DesubTree := (BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)])
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h338_st ((A0.setP 0 0).setS 1 3) d341 = true := rfl
private def d340_l3 : List DesubTree := d341 :: d340_tl
private theorem d340_l3_ok : checkDesubChildren certSigmaS1Tbl h338_st (A0.setP 0 0) 1 T 3 d340_l3 = true := checkDesubChildren_cons_of d341_ok d340_tl_ok
private def d342 : DesubTree := (DG 0 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h338_st ((A0.setP 0 0).setS 1 2) d342 = true := rfl
private def d340_l2 : List DesubTree := d342 :: d340_l3
private theorem d340_l2_ok : checkDesubChildren certSigmaS1Tbl h338_st (A0.setP 0 0) 1 T 2 d340_l2 = true := checkDesubChildren_cons_of d342_ok d340_l3_ok
private def d343 : DesubTree := (DG 0 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h338_st ((A0.setP 0 0).setS 1 1) d343 = true := rfl
private def d340_l1 : List DesubTree := d343 :: d340_l2
private theorem d340_l1_ok : checkDesubChildren certSigmaS1Tbl h338_st (A0.setP 0 0) 1 T 1 d340_l1 = true := checkDesubChildren_cons_of d343_ok d340_l2_ok
private def d344 : DesubTree := (DG 0 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h338_st ((A0.setP 0 0).setS 1 0) d344 = true := rfl
private def d340_l0 : List DesubTree := d344 :: d340_l1
private theorem d340_l0_ok : checkDesubChildren certSigmaS1Tbl h338_st (A0.setP 0 0) 1 T 0 d340_l0 = true := checkDesubChildren_cons_of d344_ok d340_l1_ok
private def d340 : DesubTree := BS 1 d340_l0
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h338_st (A0.setP 0 0) d340 = true := checkDesubTree_branchS_of rfl d340_l0_ok
private def d339_l0 : List DesubTree := d340 :: d339_tl
private theorem d339_l0_ok : checkDesubChildren certSigmaS1Tbl h338_st A0 0 F 0 d339_l0 = true := checkDesubChildren_cons_of d340_ok d339_tl_ok
private def d339 : DesubTree := BP 0 d339_l0
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h338_st A0 d339 = true := checkDesubTree_branchP_of rfl d339_l0_ok
private def h338 : HereWit := HD d339
private theorem h338_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F,T,T] h338 = true := checkHereWit_deadDesub_of (st' := h338_st) rfl d339_ok
private def h346 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F,T,T,F] h346 = true := rfl
private def h348 : HereWit := (DF 2)
private theorem h348_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F,T,T,F,F] h348 = true := rfl
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,F,F] t349 = true := rfl
private def h351 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))
private theorem h351_ok : checkHereWit certSigmaS1Tbl st_2079 3 [F,T,T,F,F,T] h351 = true := rfl
private def t352 : ShortTree := (SN (some (DF 5)) (PL 5 1) (PL 2 1))
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,F,T,F] t352 = true := rfl
private def t353 : ShortTree := (PL 2 1)
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,F,T,T] t353 = true := rfl
private def t350 : ShortTree := SN (some h351) t352 t353
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,F,T] t350 = true := checkShortTree_node_of h351_ok t352_ok t353_ok
private def t347 : ShortTree := SN (some h348) t349 t350
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t350_ok
private def t354 : ShortTree := PF
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F,T] t354 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t354
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,F] t345 = true := checkShortTree_node_of h346_ok t347_ok t354_ok
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T,T] t355 = true := rfl
private def t337 : ShortTree := SN (some h338) t345 t355
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T,T] t337 = true := checkShortTree_node_of h338_ok t345_ok t355_ok
private def t334 : ShortTree := SN (some h335) t336 t337
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F,T] t334 = true := checkShortTree_node_of h335_ok t336_ok t337_ok
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def h357 : HereWit := (HS (SW 2749 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T] h357 = true := rfl
private def h359 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F] h359 = true := rfl
private def h361 : HereWit := (DF 2)
private theorem h361_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F] h361 = true := rfl
private def t362 : ShortTree := PF
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,F] t362 = true := rfl
private def h364 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h364_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T] h364 = true := rfl
private def h366 : HereWit := (DF 2)
private theorem h366_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,F] h366 = true := rfl
private def t367 : ShortTree := (PL 2 1)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,F] t367 = true := rfl
private def h369 : HereWit := (DF 2)
private theorem h369_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,F,T] h369 = true := rfl
private def t370 : ShortTree := PF
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,F] t370 = true := rfl
private def h372 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,F,T,T] h372 = true := rfl
private def h374 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,F,T,T,F] h374 = true := rfl
private def t375 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 5)) (PL 5 1) (SN (some (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (HS (SW 2080 1 2 0 0 [7,5,4,3,8,6,0,1,2]))) PF)))
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,T,F,F] t375 = true := rfl
private def t376 : ShortTree := PF
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,T,F,T] t376 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,T,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,T,T] t377 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t377
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T,T] t371 = true := checkShortTree_node_of h372_ok t373_ok t377_ok
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F,T] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t365 : ShortTree := SN (some h366) t367 t368
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,F] t365 = true := checkShortTree_node_of h366_ok t367_ok t368_ok
private def h379 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h379_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,T] h379 = true := rfl
private def h381 : HereWit := (HS (SW 2081 1 2 0 0 [7,5,4,3,8,6,0,1,2]))
private theorem h381_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,T,F] h381 = true := rfl
private def h383 : HereWit := (DF 2)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,T,F,F] h383 = true := rfl
private def t384 : ShortTree := PF
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,F] t384 = true := rfl
private def h386 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,T,F,F,T] h386 = true := rfl
private def h388 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_2079 3 [T,F,F,T,T,F,F,T,F] h388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))) (SL (DF 2)) (PL 2 1)))
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,T,F,F] t389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,T,F,T] t390 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,T,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t391 : ShortTree := PF
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,T,T] t391 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t391
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F,T] t385 = true := checkShortTree_node_of h386_ok t387_ok t391_ok
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,F] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t392 : ShortTree := PF
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F,T] t392 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t392
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,F] t380 = true := checkShortTree_node_of h381_ok t382_ok t392_ok
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T,T] t393 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t393
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t393_ok
private def t363 : ShortTree := SN (some h364) t365 t378
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F,T] t363 = true := checkShortTree_node_of h364_ok t365_ok t378_ok
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,F] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def t394 : ShortTree := (PL 5 1)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F,T] t394 = true := rfl
private def t358 : ShortTree := SN (some h359) t360 t394
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,F] t358 = true := checkShortTree_node_of h359_ok t360_ok t394_ok
private def t395 : ShortTree := (PL 5 1)
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T,T] t395 = true := rfl
private def t356 : ShortTree := SN (some h357) t358 t395
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [T] t356 = true := checkShortTree_node_of h357_ok t358_ok t395_ok
private def t330 : ShortTree := SN none t331 t356
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_2079 3 T [] t330 = true := checkShortTree_node_of rfl t331_ok t356_ok
private theorem st_2079_ok : ∃ st mv, certSigmaS1Tbl.get 2079 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2079) (mv := MF 3 T (LS (SW 2518 0 3 1 2 [2,0,1,6,7,8,3,5,4])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 2519 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (PL 8 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SL (DF 3)) (PL 5 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2080 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 2520 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (PL 8 1))) PF) PF))) (PL 8 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2081 sl1 = true := rfl

private def st_2082 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h398 : HereWit := (DF 2)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_2082 2 [F] h398 = true := rfl
private def t399 : ShortTree := (PR 2 2)
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [F,F] t399 = true := rfl
private def h401 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_2082 2 [T,F] h401 = true := rfl
private def t402 : ShortTree := (PR 8 1)
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [F,T,F] t402 = true := rfl
private def h404 : HereWit := (DF 5)
private theorem h404_ok : checkHereWit certSigmaS1Tbl st_2082 2 [T,T,F] h404 = true := rfl
private def h406 : HereWit := (DF 8)
private theorem h406_ok : checkHereWit certSigmaS1Tbl st_2082 2 [F,T,T,F] h406 = true := rfl
private def t407 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 2083 1 0 0 0 [7,4,5,3,6,1,0,2]))) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (HS (SW 2084 1 0 0 0 [7,4,5,3,6,1,0,2])))) PF) PF)) PF)))
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [F,F,T,T,F] t407 = true := rfl
private def t408 : ShortTree := (PR 8 1)
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [T,F,T,T,F] t408 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t408
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [F,T,T,F] t405 = true := checkShortTree_node_of h406_ok t407_ok t408_ok
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [T,T,T,F] t409 = true := rfl
private def t403 : ShortTree := SN (some h404) t405 t409
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [T,T,F] t403 = true := checkShortTree_node_of h404_ok t405_ok t409_ok
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [T,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [F] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t410 : ShortTree := (PR 8 1)
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [T] t410 = true := rfl
private def t396 : ShortTree := SN none t397 t410
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_2082 2 F [] t396 = true := checkShortTree_node_of rfl t397_ok t410_ok
private theorem st_2082_ok : ∃ st mv, certSigmaS1Tbl.get 2082 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2082) (mv := MF 2 F (LS (SW 2521 0 2 1 0 [0,2,1,6,8,7,3,5,4])) t396) rfl (checkSigmaMove_freeze_of rfl rfl t396_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 2522 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (PL 7 1))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2083 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 2523 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 6 1) (PL 4 0))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2084 sl3 = true := rfl

private def st_2085 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t412 : ShortTree := (PL 8 1)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [F] t412 = true := rfl
private def h414 : HereWit := (DF 8)
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_2085 2 [T] h414 = true := rfl
private def h416 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_2085 2 [T,F] h416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PL 5 1) (SN (some (DF 8)) (SL (HS (SW 2086 1 0 0 0 [7,5,4,3,6,1,2,0]))) PF))) PF) PF))) (PL 8 1)))
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [T,F,F] t417 = true := rfl
private def t418 : ShortTree := (PL 5 1)
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [T,F,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [T,F] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t419 : ShortTree := (PL 5 1)
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [T,T] t419 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t419
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [T] t413 = true := checkShortTree_node_of h414_ok t415_ok t419_ok
private def t411 : ShortTree := SN none t412 t413
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_2085 2 T [] t411 = true := checkShortTree_node_of rfl t412_ok t413_ok
private theorem st_2085_ok : ∃ st mv, certSigmaS1Tbl.get 2085 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2085) (mv := MF 2 T (LS (SW 2524 0 2 1 0 [0,2,1,6,8,7,3,5,4])) t411) rfl (checkSigmaMove_freeze_of rfl rfl t411_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 2525 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 6 1) (PL 7 1))) (PL 3 1)) (PL 3 1))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2086 sl4 = true := rfl

private def st_2087 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h422 : HereWit := (DF 3)
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_2087 2 [F] h422 = true := rfl
private def t423 : ShortTree := (PR 3 2)
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [F,F] t423 = true := rfl
private def h425 : HereWit := (DF 5)
private theorem h425_ok : checkHereWit certSigmaS1Tbl st_2087 2 [T,F] h425 = true := rfl
private def t426 : ShortTree := (PR 5 0)
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [F,T,F] t426 = true := rfl
private def h428 : HereWit := (DF 5)
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_2087 2 [T,T,F] h428 = true := rfl
private def h430 : HereWit := (DF 5)
private theorem h430_ok : checkHereWit certSigmaS1Tbl st_2087 2 [F,T,T,F] h430 = true := rfl
private def t431 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2088 1 0 0 0 [4,6,0,5,2,1,3]))) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2089 1 0 0 0 [4,6,0,5,2,1,3])))) PF) PF)) PF)))
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [F,F,T,T,F] t431 = true := rfl
private def t432 : ShortTree := (PR 5 0)
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [T,F,T,T,F] t432 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [F,T,T,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t433 : ShortTree := PF
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [T,T,T,F] t433 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t433
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [T,T,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t433_ok
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [T,F] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [F] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t434 : ShortTree := (PR 5 0)
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [T] t434 = true := rfl
private def t420 : ShortTree := SN none t421 t434
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_2087 2 F [] t420 = true := checkShortTree_node_of rfl t421_ok t434_ok
private theorem st_2087_ok : ∃ st mv, certSigmaS1Tbl.get 2087 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2087) (mv := MF 2 F (LS (SW 2526 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 2527 1 0 0 0 [2,3,5,6,4,0,1])) (SN none (PL 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 0) (PL 6 1))) PF) PF))) (PL 6 1))) (PL 2 0)) (PL 2 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2088 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 2528 1 0 0 0 [2,3,5,6,4,0,1])) (SN none (PL 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 6 1) (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 5 1) (PL 3 0))) PF) PF)) PF) PF))) (PL 2 0)) (PL 2 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2089 sl6 = true := rfl

private def st_2090 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t435 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 2091 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_2090 1 T [] t435 = true := rfl
private theorem st_2090_ok : ∃ st mv, certSigmaS1Tbl.get 2090 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2090) (mv := MF 1 T (LS (SW 2529 0 1 0 0 [0,1,2,3,4,5,6,7])) t435) rfl (checkSigmaMove_freeze_of rfl rfl t435_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 2530 0 0 0 0 [0,1,2,3,4])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 1) (PL 4 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2091 sl7 = true := rfl

private def st_2092 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def t436 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2532 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_2092 2 F [] t436 = true := rfl
private theorem st_2092_ok : ∃ st mv, certSigmaS1Tbl.get 2092 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2092) (mv := MF 2 F (LS (SW 2531 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t436) rfl (checkSigmaMove_freeze_of rfl rfl t436_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LS (SW 2533 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (HS (SW 2534 0 0 0 0 [0,1,4,2,3]))) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 2093 sl8 = true := rfl

private def st_2094 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T])] 7)
private def h439 : HereWit := (DF 2)
private theorem h439_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F] h439 = true := rfl
private def t440 : ShortTree := (PL 2 1)
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,F] t440 = true := rfl
private def h442 : HereWit := (DF 5)
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F,T] h442 = true := rfl
private def t443 : ShortTree := (PL 5 1)
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,F] t443 = true := rfl
private def h445_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T])] 7)
private def d446_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 7 d446_tl = true := rfl
private def d447 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 6) d447 = true := rfl
private def d446_l6 : List DesubTree := d447 :: d446_tl
private theorem d446_l6_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 6 d446_l6 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 5) d448 = true := rfl
private def d446_l5 : List DesubTree := d448 :: d446_l6
private theorem d446_l5_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 5 d446_l5 = true := checkDesubChildren_cons_of d448_ok d446_l6_ok
private def d449 : DesubTree := (DR 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 4) d449 = true := rfl
private def d446_l4 : List DesubTree := d449 :: d446_l5
private theorem d446_l4_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 4 d446_l4 = true := checkDesubChildren_cons_of d449_ok d446_l5_ok
private def d450 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 3) d450 = true := rfl
private def d446_l3 : List DesubTree := d450 :: d446_l4
private theorem d446_l3_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 3 d446_l3 = true := checkDesubChildren_cons_of d450_ok d446_l4_ok
private def d451 : DesubTree := (DR 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 2) d451 = true := rfl
private def d446_l2 : List DesubTree := d451 :: d446_l3
private theorem d446_l2_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 2 d446_l2 = true := checkDesubChildren_cons_of d451_ok d446_l3_ok
private def d452 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d452_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 1) d452 = true := rfl
private def d446_l1 : List DesubTree := d452 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 1 d446_l1 = true := checkDesubChildren_cons_of d452_ok d446_l2_ok
private def d453 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h445_st (A0.setP 0 0) d453 = true := rfl
private def d446_l0 : List DesubTree := d453 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS1Tbl h445_st A0 0 F 0 d446_l0 = true := checkDesubChildren_cons_of d453_ok d446_l1_ok
private def d446 : DesubTree := BP 0 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h445_st A0 d446 = true := checkDesubTree_branchP_of rfl d446_l0_ok
private def h445 : HereWit := HD d446
private theorem h445_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F,T,T] h445 = true := checkHereWit_deadDesub_of (st' := h445_st) rfl d446_ok
private def h455_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 7)
private def d456_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d456_tl_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 7 d456_tl = true := rfl
private def d457 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 6) d457 = true := rfl
private def d456_l6 : List DesubTree := d457 :: d456_tl
private theorem d456_l6_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 6 d456_l6 = true := checkDesubChildren_cons_of d457_ok d456_tl_ok
private def d458 : DesubTree := (DR 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 5) d458 = true := rfl
private def d456_l5 : List DesubTree := d458 :: d456_l6
private theorem d456_l5_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 5 d456_l5 = true := checkDesubChildren_cons_of d458_ok d456_l6_ok
private def d459 : DesubTree := (DR 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 4) d459 = true := rfl
private def d456_l4 : List DesubTree := d459 :: d456_l5
private theorem d456_l4_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 4 d456_l4 = true := checkDesubChildren_cons_of d459_ok d456_l5_ok
private def d460 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 3) d460 = true := rfl
private def d456_l3 : List DesubTree := d460 :: d456_l4
private theorem d456_l3_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 3 d456_l3 = true := checkDesubChildren_cons_of d460_ok d456_l4_ok
private def d461 : DesubTree := (DR 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 2) d461 = true := rfl
private def d456_l2 : List DesubTree := d461 :: d456_l3
private theorem d456_l2_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 2 d456_l2 = true := checkDesubChildren_cons_of d461_ok d456_l3_ok
private def d462 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 1) d462 = true := rfl
private def d456_l1 : List DesubTree := d462 :: d456_l2
private theorem d456_l1_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 1 d456_l1 = true := checkDesubChildren_cons_of d462_ok d456_l2_ok
private def d463 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h455_st (A0.setP 0 0) d463 = true := rfl
private def d456_l0 : List DesubTree := d463 :: d456_l1
private theorem d456_l0_ok : checkDesubChildren certSigmaS1Tbl h455_st A0 0 F 0 d456_l0 = true := checkDesubChildren_cons_of d463_ok d456_l1_ok
private def d456 : DesubTree := BP 0 d456_l0
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h455_st A0 d456 = true := checkDesubTree_branchP_of rfl d456_l0_ok
private def h455 : HereWit := HD d456
private theorem h455_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F,T,T,F] h455 = true := checkHereWit_deadDesub_of (st' := h455_st) rfl d456_ok
private def h465 : HereWit := (DF 2)
private theorem h465_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F,T,T,F,F] h465 = true := rfl
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,F,F] t466 = true := rfl
private def h468_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 7)
private def d469_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d469_tl_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 7 d469_tl = true := rfl
private def d470 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 6) d470 = true := rfl
private def d469_l6 : List DesubTree := d470 :: d469_tl
private theorem d469_l6_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 6 d469_l6 = true := checkDesubChildren_cons_of d470_ok d469_tl_ok
private def d471 : DesubTree := (DR 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 5) d471 = true := rfl
private def d469_l5 : List DesubTree := d471 :: d469_l6
private theorem d469_l5_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 5 d469_l5 = true := checkDesubChildren_cons_of d471_ok d469_l6_ok
private def d472 : DesubTree := (DR 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 4) d472 = true := rfl
private def d469_l4 : List DesubTree := d472 :: d469_l5
private theorem d469_l4_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 4 d469_l4 = true := checkDesubChildren_cons_of d472_ok d469_l5_ok
private def d473 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 3) d473 = true := rfl
private def d469_l3 : List DesubTree := d473 :: d469_l4
private theorem d469_l3_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 3 d469_l3 = true := checkDesubChildren_cons_of d473_ok d469_l4_ok
private def d474 : DesubTree := (DR 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 2) d474 = true := rfl
private def d469_l2 : List DesubTree := d474 :: d469_l3
private theorem d469_l2_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 2 d469_l2 = true := checkDesubChildren_cons_of d474_ok d469_l3_ok
private def d475 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 1) d475 = true := rfl
private def d469_l1 : List DesubTree := d475 :: d469_l2
private theorem d469_l1_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 1 d469_l1 = true := checkDesubChildren_cons_of d475_ok d469_l2_ok
private def d476 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h468_st (A0.setP 0 0) d476 = true := rfl
private def d469_l0 : List DesubTree := d476 :: d469_l1
private theorem d469_l0_ok : checkDesubChildren certSigmaS1Tbl h468_st A0 0 F 0 d469_l0 = true := checkDesubChildren_cons_of d476_ok d469_l1_ok
private def d469 : DesubTree := BP 0 d469_l0
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h468_st A0 d469 = true := checkDesubTree_branchP_of rfl d469_l0_ok
private def h468 : HereWit := HD d469
private theorem h468_ok : checkHereWit certSigmaS1Tbl st_2094 3 [F,T,T,F,F,T] h468 = true := checkHereWit_deadDesub_of (st' := h468_st) rfl d469_ok
private def t477 : ShortTree := (SN (some (DF 5)) (PL 5 1) (PL 2 1))
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,F,T,F] t477 = true := rfl
private def t478 : ShortTree := (PL 2 1)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,F,T,T] t478 = true := rfl
private def t467 : ShortTree := SN (some h468) t477 t478
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,F,T] t467 = true := checkShortTree_node_of h468_ok t477_ok t478_ok
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F,T] t479 = true := rfl
private def t454 : ShortTree := SN (some h455) t464 t479
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,F] t454 = true := checkShortTree_node_of h455_ok t464_ok t479_ok
private def t480 : ShortTree := PF
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T,T] t480 = true := rfl
private def t444 : ShortTree := SN (some h445) t454 t480
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T,T] t444 = true := checkShortTree_node_of h445_ok t454_ok t480_ok
private def t441 : ShortTree := SN (some h442) t443 t444
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F,T] t441 = true := checkShortTree_node_of h442_ok t443_ok t444_ok
private def t438 : ShortTree := SN (some h439) t440 t441
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [F] t438 = true := checkShortTree_node_of h439_ok t440_ok t441_ok
private def h482 : HereWit := (HS (SW 2718 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T] h482 = true := rfl
private def h484_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 7)
private def d485_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 7 d485_tl = true := rfl
private def d486 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d486_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 6) d486 = true := rfl
private def d485_l6 : List DesubTree := d486 :: d485_tl
private theorem d485_l6_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 6 d485_l6 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d487 : DesubTree := (DR 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 5) d487 = true := rfl
private def d485_l5 : List DesubTree := d487 :: d485_l6
private theorem d485_l5_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 5 d485_l5 = true := checkDesubChildren_cons_of d487_ok d485_l6_ok
private def d488 : DesubTree := (DR 0)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 4) d488 = true := rfl
private def d485_l4 : List DesubTree := d488 :: d485_l5
private theorem d485_l4_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 4 d485_l4 = true := checkDesubChildren_cons_of d488_ok d485_l5_ok
private def d489 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 3) d489 = true := rfl
private def d485_l3 : List DesubTree := d489 :: d485_l4
private theorem d485_l3_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 3 d485_l3 = true := checkDesubChildren_cons_of d489_ok d485_l4_ok
private def d490 : DesubTree := (DR 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 2) d490 = true := rfl
private def d485_l2 : List DesubTree := d490 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 2 d485_l2 = true := checkDesubChildren_cons_of d490_ok d485_l3_ok
private def d491 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 1) d491 = true := rfl
private def d485_l1 : List DesubTree := d491 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 1 d485_l1 = true := checkDesubChildren_cons_of d491_ok d485_l2_ok
private def d492 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h484_st (A0.setP 0 0) d492 = true := rfl
private def d485_l0 : List DesubTree := d492 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS1Tbl h484_st A0 0 F 0 d485_l0 = true := checkDesubChildren_cons_of d492_ok d485_l1_ok
private def d485 : DesubTree := BP 0 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS1Tbl h484_st A0 d485 = true := checkDesubTree_branchP_of rfl d485_l0_ok
private def h484 : HereWit := HD d485
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F] h484 = true := checkHereWit_deadDesub_of (st' := h484_st) rfl d485_ok
private def h494 : HereWit := (DF 2)
private theorem h494_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F] h494 = true := rfl
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,F] t495 = true := rfl
private def h497_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 7)
private def d498_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 7 d498_tl = true := rfl
private def d499 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d499_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 6) d499 = true := rfl
private def d498_l6 : List DesubTree := d499 :: d498_tl
private theorem d498_l6_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 6 d498_l6 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d500 : DesubTree := (DR 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 5) d500 = true := rfl
private def d498_l5 : List DesubTree := d500 :: d498_l6
private theorem d498_l5_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 5 d498_l5 = true := checkDesubChildren_cons_of d500_ok d498_l6_ok
private def d501 : DesubTree := (DR 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 4) d501 = true := rfl
private def d498_l4 : List DesubTree := d501 :: d498_l5
private theorem d498_l4_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 4 d498_l4 = true := checkDesubChildren_cons_of d501_ok d498_l5_ok
private def d502 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 3) d502 = true := rfl
private def d498_l3 : List DesubTree := d502 :: d498_l4
private theorem d498_l3_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 3 d498_l3 = true := checkDesubChildren_cons_of d502_ok d498_l4_ok
private def d503 : DesubTree := (DR 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 2) d503 = true := rfl
private def d498_l2 : List DesubTree := d503 :: d498_l3
private theorem d498_l2_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 2 d498_l2 = true := checkDesubChildren_cons_of d503_ok d498_l3_ok
private def d504 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 1) d504 = true := rfl
private def d498_l1 : List DesubTree := d504 :: d498_l2
private theorem d498_l1_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 1 d498_l1 = true := checkDesubChildren_cons_of d504_ok d498_l2_ok
private def d505 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h497_st (A0.setP 0 0) d505 = true := rfl
private def d498_l0 : List DesubTree := d505 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS1Tbl h497_st A0 0 F 0 d498_l0 = true := checkDesubChildren_cons_of d505_ok d498_l1_ok
private def d498 : DesubTree := BP 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h497_st A0 d498 = true := checkDesubTree_branchP_of rfl d498_l0_ok
private def h497 : HereWit := HD d498
private theorem h497_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T] h497 = true := checkHereWit_deadDesub_of (st' := h497_st) rfl d498_ok
private def h507 : HereWit := (DF 2)
private theorem h507_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F] h507 = true := rfl
private def t508 : ShortTree := (PL 2 1)
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,F] t508 = true := rfl
private def h510 : HereWit := (DF 2)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,F] t511 = true := rfl
private def h513_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d514_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d514_tl_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 7 d514_tl = true := rfl
private def d515 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d515_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 6) d515 = true := rfl
private def d514_l6 : List DesubTree := d515 :: d514_tl
private theorem d514_l6_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 6 d514_l6 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 5) d516 = true := rfl
private def d514_l5 : List DesubTree := d516 :: d514_l6
private theorem d514_l5_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 5 d514_l5 = true := checkDesubChildren_cons_of d516_ok d514_l6_ok
private def d517 : DesubTree := (DR 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 4) d517 = true := rfl
private def d514_l4 : List DesubTree := d517 :: d514_l5
private theorem d514_l4_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 4 d514_l4 = true := checkDesubChildren_cons_of d517_ok d514_l5_ok
private def d518 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 3) d518 = true := rfl
private def d514_l3 : List DesubTree := d518 :: d514_l4
private theorem d514_l3_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 3 d514_l3 = true := checkDesubChildren_cons_of d518_ok d514_l4_ok
private def d519 : DesubTree := (DR 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 2) d519 = true := rfl
private def d514_l2 : List DesubTree := d519 :: d514_l3
private theorem d514_l2_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 2 d514_l2 = true := checkDesubChildren_cons_of d519_ok d514_l3_ok
private def d520 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 1) d520 = true := rfl
private def d514_l1 : List DesubTree := d520 :: d514_l2
private theorem d514_l1_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 1 d514_l1 = true := checkDesubChildren_cons_of d520_ok d514_l2_ok
private def d521 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 0) d521 = true := rfl
private def d514_l0 : List DesubTree := d521 :: d514_l1
private theorem d514_l0_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d521_ok d514_l1_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS1Tbl h513_st A0 d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private def h513 : HereWit := HD d514
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T,T] h513 = true := checkHereWit_deadDesub_of (st' := h513_st) rfl d514_ok
private def h523_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d524_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d524_tl_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 7 d524_tl = true := rfl
private def d525 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 6) d525 = true := rfl
private def d524_l6 : List DesubTree := d525 :: d524_tl
private theorem d524_l6_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 6 d524_l6 = true := checkDesubChildren_cons_of d525_ok d524_tl_ok
private def d526 : DesubTree := (DR 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 5) d526 = true := rfl
private def d524_l5 : List DesubTree := d526 :: d524_l6
private theorem d524_l5_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 5 d524_l5 = true := checkDesubChildren_cons_of d526_ok d524_l6_ok
private def d527 : DesubTree := (DR 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 4) d527 = true := rfl
private def d524_l4 : List DesubTree := d527 :: d524_l5
private theorem d524_l4_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 4 d524_l4 = true := checkDesubChildren_cons_of d527_ok d524_l5_ok
private def d528 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d528_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 3) d528 = true := rfl
private def d524_l3 : List DesubTree := d528 :: d524_l4
private theorem d524_l3_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 3 d524_l3 = true := checkDesubChildren_cons_of d528_ok d524_l4_ok
private def d529 : DesubTree := (DR 0)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 2) d529 = true := rfl
private def d524_l2 : List DesubTree := d529 :: d524_l3
private theorem d524_l2_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 2 d524_l2 = true := checkDesubChildren_cons_of d529_ok d524_l3_ok
private def d530 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d530_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 1) d530 = true := rfl
private def d524_l1 : List DesubTree := d530 :: d524_l2
private theorem d524_l1_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 1 d524_l1 = true := checkDesubChildren_cons_of d530_ok d524_l2_ok
private def d531 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d531_ok : checkDesubTree certSigmaS1Tbl h523_st (A0.setP 0 0) d531 = true := rfl
private def d524_l0 : List DesubTree := d531 :: d524_l1
private theorem d524_l0_ok : checkDesubChildren certSigmaS1Tbl h523_st A0 0 F 0 d524_l0 = true := checkDesubChildren_cons_of d531_ok d524_l1_ok
private def d524 : DesubTree := BP 0 d524_l0
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h523_st A0 d524 = true := checkDesubTree_branchP_of rfl d524_l0_ok
private def h523 : HereWit := HD d524
private theorem h523_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T,T,F] h523 = true := checkHereWit_deadDesub_of (st' := h523_st) rfl d524_ok
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T,T,F,F] h533 = true := rfl
private def t534 : ShortTree := PF
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,F] t534 = true := rfl
private def h536 : HereWit := (DF 5)
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T,T,F,F,T] h536 = true := rfl
private def t537 : ShortTree := (PL 5 1)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,T,F] t537 = true := rfl
private def h539_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T])] 7)
private def d540_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 7 d540_tl = true := rfl
private def d541 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 6) d541 = true := rfl
private def d540_l6 : List DesubTree := d541 :: d540_tl
private theorem d540_l6_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 6 d540_l6 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d542 : DesubTree := (DR 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 5) d542 = true := rfl
private def d540_l5 : List DesubTree := d542 :: d540_l6
private theorem d540_l5_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 5 d540_l5 = true := checkDesubChildren_cons_of d542_ok d540_l6_ok
private def d543 : DesubTree := (DR 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 4) d543 = true := rfl
private def d540_l4 : List DesubTree := d543 :: d540_l5
private theorem d540_l4_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 4 d540_l4 = true := checkDesubChildren_cons_of d543_ok d540_l5_ok
private def d544 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 3) d544 = true := rfl
private def d540_l3 : List DesubTree := d544 :: d540_l4
private theorem d540_l3_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 3 d540_l3 = true := checkDesubChildren_cons_of d544_ok d540_l4_ok
private def d545 : DesubTree := (DR 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 2) d545 = true := rfl
private def d540_l2 : List DesubTree := d545 :: d540_l3
private theorem d540_l2_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 2 d540_l2 = true := checkDesubChildren_cons_of d545_ok d540_l3_ok
private def d546 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 1) d546 = true := rfl
private def d540_l1 : List DesubTree := d546 :: d540_l2
private theorem d540_l1_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 1 d540_l1 = true := checkDesubChildren_cons_of d546_ok d540_l2_ok
private def d547 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h539_st (A0.setP 0 0) d547 = true := rfl
private def d540_l0 : List DesubTree := d547 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS1Tbl h539_st A0 0 F 0 d540_l0 = true := checkDesubChildren_cons_of d547_ok d540_l1_ok
private def d540 : DesubTree := BP 0 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h539_st A0 d540 = true := checkDesubTree_branchP_of rfl d540_l0_ok
private def h539 : HereWit := HD d540
private theorem h539_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,F,T,T,F,F,T,T] h539 = true := checkHereWit_deadDesub_of (st' := h539_st) rfl d540_ok
private def t548 : ShortTree := (SL (HS (SW 2536 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t548 = true := rfl
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t549 = true := rfl
private def t538 : ShortTree := SN (some h539) t548 t549
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,T,T] t538 = true := checkShortTree_node_of h539_ok t548_ok t549_ok
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F,T] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F,T] t550 = true := rfl
private def t522 : ShortTree := SN (some h523) t532 t550
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,F] t522 = true := checkShortTree_node_of h523_ok t532_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T,T] t551 = true := rfl
private def t512 : ShortTree := SN (some h513) t522 t551
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T,T] t512 = true := checkShortTree_node_of h513_ok t522_ok t551_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,F] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def h553_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F]] [] [T])] 7)
private def d554_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d554_tl_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 7 d554_tl = true := rfl
private def d555 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 6) d555 = true := rfl
private def d554_l6 : List DesubTree := d555 :: d554_tl
private theorem d554_l6_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 6 d554_l6 = true := checkDesubChildren_cons_of d555_ok d554_tl_ok
private def d556 : DesubTree := (DR 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 5) d556 = true := rfl
private def d554_l5 : List DesubTree := d556 :: d554_l6
private theorem d554_l5_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 5 d554_l5 = true := checkDesubChildren_cons_of d556_ok d554_l6_ok
private def d557 : DesubTree := (DR 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 4) d557 = true := rfl
private def d554_l4 : List DesubTree := d557 :: d554_l5
private theorem d554_l4_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 4 d554_l4 = true := checkDesubChildren_cons_of d557_ok d554_l5_ok
private def d558 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 3) d558 = true := rfl
private def d554_l3 : List DesubTree := d558 :: d554_l4
private theorem d554_l3_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 3 d554_l3 = true := checkDesubChildren_cons_of d558_ok d554_l4_ok
private def d559 : DesubTree := (DR 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 2) d559 = true := rfl
private def d554_l2 : List DesubTree := d559 :: d554_l3
private theorem d554_l2_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 2 d554_l2 = true := checkDesubChildren_cons_of d559_ok d554_l3_ok
private def d560 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 1) d560 = true := rfl
private def d554_l1 : List DesubTree := d560 :: d554_l2
private theorem d554_l1_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 1 d554_l1 = true := checkDesubChildren_cons_of d560_ok d554_l2_ok
private def d561 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setP 0 0) d561 = true := rfl
private def d554_l0 : List DesubTree := d561 :: d554_l1
private theorem d554_l0_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 F 0 d554_l0 = true := checkDesubChildren_cons_of d561_ok d554_l1_ok
private def d554 : DesubTree := BP 0 d554_l0
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h553_st A0 d554 = true := checkDesubTree_branchP_of rfl d554_l0_ok
private def h553 : HereWit := HD d554
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T] h553 = true := checkHereWit_deadDesub_of (st' := h553_st) rfl d554_ok
private def h563 : HereWit := (HS (SW 2537 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h563_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F] h563 = true := rfl
private def h565 : HereWit := (DF 2)
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F,F] h565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,F] t566 = true := rfl
private def h568_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d569_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 7 d569_tl = true := rfl
private def d570 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 6) d570 = true := rfl
private def d569_l6 : List DesubTree := d570 :: d569_tl
private theorem d569_l6_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 6 d569_l6 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DR 0)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 5) d571 = true := rfl
private def d569_l5 : List DesubTree := d571 :: d569_l6
private theorem d569_l5_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 5 d569_l5 = true := checkDesubChildren_cons_of d571_ok d569_l6_ok
private def d572 : DesubTree := (DR 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 4) d572 = true := rfl
private def d569_l4 : List DesubTree := d572 :: d569_l5
private theorem d569_l4_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 4 d569_l4 = true := checkDesubChildren_cons_of d572_ok d569_l5_ok
private def d573 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 3) d573 = true := rfl
private def d569_l3 : List DesubTree := d573 :: d569_l4
private theorem d569_l3_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 3 d569_l3 = true := checkDesubChildren_cons_of d573_ok d569_l4_ok
private def d574 : DesubTree := (DR 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 2) d574 = true := rfl
private def d569_l2 : List DesubTree := d574 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 2 d569_l2 = true := checkDesubChildren_cons_of d574_ok d569_l3_ok
private def d575 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 1) d575 = true := rfl
private def d569_l1 : List DesubTree := d575 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 1 d569_l1 = true := checkDesubChildren_cons_of d575_ok d569_l2_ok
private def d576 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h568_st (A0.setP 0 0) d576 = true := rfl
private def d569_l0 : List DesubTree := d576 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS1Tbl h568_st A0 0 F 0 d569_l0 = true := checkDesubChildren_cons_of d576_ok d569_l1_ok
private def d569 : DesubTree := BP 0 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h568_st A0 d569 = true := checkDesubTree_branchP_of rfl d569_l0_ok
private def h568 : HereWit := HD d569
private theorem h568_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F,F,T] h568 = true := checkHereWit_deadDesub_of (st' := h568_st) rfl d569_ok
private def h578_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d579_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d579_tl_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 7 d579_tl = true := rfl
private def d580 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 6) d580 = true := rfl
private def d579_l6 : List DesubTree := d580 :: d579_tl
private theorem d579_l6_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 6 d579_l6 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d581 : DesubTree := (DR 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 5) d581 = true := rfl
private def d579_l5 : List DesubTree := d581 :: d579_l6
private theorem d579_l5_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 5 d579_l5 = true := checkDesubChildren_cons_of d581_ok d579_l6_ok
private def d582 : DesubTree := (DR 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 4) d582 = true := rfl
private def d579_l4 : List DesubTree := d582 :: d579_l5
private theorem d579_l4_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 4 d579_l4 = true := checkDesubChildren_cons_of d582_ok d579_l5_ok
private def d583 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 3) d583 = true := rfl
private def d579_l3 : List DesubTree := d583 :: d579_l4
private theorem d579_l3_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 3 d579_l3 = true := checkDesubChildren_cons_of d583_ok d579_l4_ok
private def d584 : DesubTree := (DR 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 2) d584 = true := rfl
private def d579_l2 : List DesubTree := d584 :: d579_l3
private theorem d579_l2_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 2 d579_l2 = true := checkDesubChildren_cons_of d584_ok d579_l3_ok
private def d585 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 1) d585 = true := rfl
private def d579_l1 : List DesubTree := d585 :: d579_l2
private theorem d579_l1_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 1 d579_l1 = true := checkDesubChildren_cons_of d585_ok d579_l2_ok
private def d586 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setP 0 0) d586 = true := rfl
private def d579_l0 : List DesubTree := d586 :: d579_l1
private theorem d579_l0_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 F 0 d579_l0 = true := checkDesubChildren_cons_of d586_ok d579_l1_ok
private def d579 : DesubTree := BP 0 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h578_st A0 d579 = true := checkDesubTree_branchP_of rfl d579_l0_ok
private def h578 : HereWit := HD d579
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F,F,T,F] h578 = true := checkHereWit_deadDesub_of (st' := h578_st) rfl d579_ok
private def h588 : HereWit := (DF 2)
private theorem h588_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F,F,T,F,F] h588 = true := rfl
private def t589 : ShortTree := PF
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,F,F] t589 = true := rfl
private def h591_st : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T])] 7)
private def d592_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 7 d592_tl = true := rfl
private def d593 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 6) d593 = true := rfl
private def d592_l6 : List DesubTree := d593 :: d592_tl
private theorem d592_l6_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 6 d592_l6 = true := checkDesubChildren_cons_of d593_ok d592_tl_ok
private def d594 : DesubTree := (DR 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 5) d594 = true := rfl
private def d592_l5 : List DesubTree := d594 :: d592_l6
private theorem d592_l5_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 5 d592_l5 = true := checkDesubChildren_cons_of d594_ok d592_l6_ok
private def d595 : DesubTree := (DR 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 4) d595 = true := rfl
private def d592_l4 : List DesubTree := d595 :: d592_l5
private theorem d592_l4_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 4 d592_l4 = true := checkDesubChildren_cons_of d595_ok d592_l5_ok
private def d596 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 3) d596 = true := rfl
private def d592_l3 : List DesubTree := d596 :: d592_l4
private theorem d592_l3_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 3 d592_l3 = true := checkDesubChildren_cons_of d596_ok d592_l4_ok
private def d597 : DesubTree := (DR 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 2) d597 = true := rfl
private def d592_l2 : List DesubTree := d597 :: d592_l3
private theorem d592_l2_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 2 d592_l2 = true := checkDesubChildren_cons_of d597_ok d592_l3_ok
private def d598 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 1) d598 = true := rfl
private def d592_l1 : List DesubTree := d598 :: d592_l2
private theorem d592_l1_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 1 d592_l1 = true := checkDesubChildren_cons_of d598_ok d592_l2_ok
private def d599 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h591_st (A0.setP 0 0) d599 = true := rfl
private def d592_l0 : List DesubTree := d599 :: d592_l1
private theorem d592_l0_ok : checkDesubChildren certSigmaS1Tbl h591_st A0 0 F 0 d592_l0 = true := checkDesubChildren_cons_of d599_ok d592_l1_ok
private def d592 : DesubTree := BP 0 d592_l0
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h591_st A0 d592 = true := checkDesubTree_branchP_of rfl d592_l0_ok
private def h591 : HereWit := HD d592
private theorem h591_ok : checkHereWit certSigmaS1Tbl st_2094 3 [T,F,F,T,T,F,F,T,F,F,T] h591 = true := checkHereWit_deadDesub_of (st' := h591_st) rfl d592_ok
private def t600 : ShortTree := (SL (DF 2))
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t600 = true := rfl
private def t601 : ShortTree := (PL 2 1)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t601 = true := rfl
private def t590 : ShortTree := SN (some h591) t600 t601
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,F,T] t590 = true := checkShortTree_node_of h591_ok t600_ok t601_ok
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,F] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F,T] t602 = true := rfl
private def t577 : ShortTree := SN (some h578) t587 t602
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,F] t577 = true := checkShortTree_node_of h578_ok t587_ok t602_ok
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T,T] t603 = true := rfl
private def t567 : ShortTree := SN (some h568) t577 t603
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F,T] t567 = true := checkShortTree_node_of h568_ok t577_ok t603_ok
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,F] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F,T] t604 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t604
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t604_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T,T] t605 = true := rfl
private def t552 : ShortTree := SN (some h553) t562 t605
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T,T] t552 = true := checkShortTree_node_of h553_ok t562_ok t605_ok
private def t496 : ShortTree := SN (some h497) t506 t552
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F,T] t496 = true := checkShortTree_node_of h497_ok t506_ok t552_ok
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,F] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t606 : ShortTree := (PL 5 1)
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F,T] t606 = true := rfl
private def t483 : ShortTree := SN (some h484) t493 t606
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,F] t483 = true := checkShortTree_node_of h484_ok t493_ok t606_ok
private def t607 : ShortTree := (PL 5 1)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T,T] t607 = true := rfl
private def t481 : ShortTree := SN (some h482) t483 t607
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [T] t481 = true := checkShortTree_node_of h482_ok t483_ok t607_ok
private def t437 : ShortTree := SN none t438 t481
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_2094 3 T [] t437 = true := checkShortTree_node_of rfl t438_ok t481_ok
private theorem st_2094_ok : ∃ st mv, certSigmaS1Tbl.get 2094 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2094) (mv := MF 3 T (LS (SW 2535 0 3 1 2 [2,0,1,3,5,4,6,8,7])) t437) rfl (checkSigmaMove_freeze_of rfl rfl t437_ok)

private def sl9 : List SigmaMove := [
  (MF 2 F (LS (SW 2538 2 0 1 0 [8,0,3,1,2,4,7,5,6])) (SN none (SN (some (DF 8)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 2095 sl9 = true := rfl

private def st_2096 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 3)
private def t608 : ShortTree := (SN none (SN (some (DF 8)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2540 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0))
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_2096 2 F [] t608 = true := rfl
private theorem st_2096_ok : ∃ st mv, certSigmaS1Tbl.get 2096 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2096) (mv := MF 2 F (LS (SW 2539 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t608) rfl (checkSigmaMove_freeze_of rfl rfl t608_ok)

private def st_2097 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T])] 3)
private def h611 : HereWit := (DF 3)
private theorem h611_ok : checkHereWit certSigmaS1Tbl st_2097 2 [F] h611 = true := rfl
private def t612 : ShortTree := (PR 3 2)
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [F,F] t612 = true := rfl
private def h614 : HereWit := (DF 8)
private theorem h614_ok : checkHereWit certSigmaS1Tbl st_2097 2 [T,F] h614 = true := rfl
private def t615 : ShortTree := (PR 8 0)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [F,T,F] t615 = true := rfl
private def h617 : HereWit := (DF 7)
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_2097 2 [T,T,F] h617 = true := rfl
private def h619 : HereWit := (DF 8)
private theorem h619_ok : checkHereWit certSigmaS1Tbl st_2097 2 [F,T,T,F] h619 = true := rfl
private def t620 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2542 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2543 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF)) PF)))
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [F,F,T,T,F] t620 = true := rfl
private def t621 : ShortTree := (PR 8 0)
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [T,F,T,T,F] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [F,T,T,F] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [T,T,T,F] t622 = true := rfl
private def t616 : ShortTree := SN (some h617) t618 t622
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [T,T,F] t616 = true := checkShortTree_node_of h617_ok t618_ok t622_ok
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [T,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t610 : ShortTree := SN (some h611) t612 t613
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [F] t610 = true := checkShortTree_node_of h611_ok t612_ok t613_ok
private def t623 : ShortTree := (PR 8 0)
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [T] t623 = true := rfl
private def t609 : ShortTree := SN none t610 t623
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_2097 2 F [] t609 = true := checkShortTree_node_of rfl t610_ok t623_ok
private theorem st_2097_ok : ∃ st mv, certSigmaS1Tbl.get 2097 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2097) (mv := MF 2 F (LS (SW 2541 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t609) rfl (checkSigmaMove_freeze_of rfl rfl t609_ok)

private def st_2098 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 1)
private def t624 : ShortTree := (SN none (SN (some (DF 5)) (PR 4 2) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2545 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_2098 1 F [] t624 = true := rfl
private theorem st_2098_ok : ∃ st mv, certSigmaS1Tbl.get 2098 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2098) (mv := MF 1 F (LS (SW 2544 1 0 0 0 [5,6,0,1,4,2,3])) t624) rfl (checkSigmaMove_freeze_of rfl rfl t624_ok)

private def sl10 : List SigmaMove := [
  (MF 1 F (LS (SW 2546 1 0 0 0 [5,6,0,1,4,2,3])) (SN none (SN (some (DF 5)) (PR 4 2) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 6))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 2099 sl10 = true := rfl

private def st_2100 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t625 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (HS (SW 2548 0 0 0 0 [0,1,2,4,3]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2549 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_2100 1 F [] t625 = true := rfl
private theorem st_2100_ok : ∃ st mv, certSigmaS1Tbl.get 2100 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2100) (mv := MF 1 F (LS (SW 2547 0 1 0 0 [0,1,2,3,4,5,6])) t625) rfl (checkSigmaMove_freeze_of rfl rfl t625_ok)

private def sl11 : List SigmaMove := [
  (MF 0 F (LS (SW 2550 0 0 0 0 [0,1,2])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 2101 sl11 = true := rfl

private def st_2102 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def t626 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 7)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2552 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2553 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF))) (PR 8 0)) PF))) (PR 8 0))
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_2102 2 F [] t626 = true := rfl
private theorem st_2102_ok : ∃ st mv, certSigmaS1Tbl.get 2102 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2102) (mv := MF 2 F (LS (SW 2551 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t626) rfl (checkSigmaMove_freeze_of rfl rfl t626_ok)

private def sl12 : List SigmaMove := [
  (MF 1 F (LS (SW 2554 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 2)) (PR 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (HS (SW 2101 0 0 0 0 [2,0,1]))) (PR 3 0) (PR 2 0))) PF) (PR 2 0))) (PR 2 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 2103 sl12 = true := rfl

private def st_2104 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[T]] [] [F])] 7)
private def h629 : HereWit := (HS (SW 2758 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h629_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F] h629 = true := rfl
private def h631 : HereWit := (DF 2)
private theorem h631_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F] h631 = true := rfl
private def t632 : ShortTree := PF
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,F] t632 = true := rfl
private def h634 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T] h634 = true := rfl
private def h636 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h636_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F] h636 = true := rfl
private def h638 : HereWit := (DF 2)
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F] h638 = true := rfl
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,F] t639 = true := rfl
private def h641 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T] h641 = true := rfl
private def h643 : HereWit := (DF 2)
private theorem h643_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,F] h643 = true := rfl
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,F] t644 = true := rfl
private def h646 : HereWit := (DF 2)
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,F,T] h646 = true := rfl
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,F] t647 = true := rfl
private def h649 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h649_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,F,T,T] h649 = true := rfl
private def h651 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h651_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,F,T,T,F] h651 = true := rfl
private def t652 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))))
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,T,F,F] t652 = true := rfl
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,T,F,T] t653 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t653
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,T,F] t650 = true := checkShortTree_node_of h651_ok t652_ok t653_ok
private def t654 : ShortTree := PF
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,T,T] t654 = true := rfl
private def t648 : ShortTree := SN (some h649) t650 t654
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T,T] t648 = true := checkShortTree_node_of h649_ok t650_ok t654_ok
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def h656 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h656_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,T] h656 = true := rfl
private def h658 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,T,F] h658 = true := rfl
private def h660 : HereWit := (DF 2)
private theorem h660_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,T,F,F] h660 = true := rfl
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,F,F] t661 = true := rfl
private def h663 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,F,T,T,F,F,T] h663 = true := rfl
private def t664 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,F,T,F] t664 = true := rfl
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,F,T,T] t665 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t665
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,F,T] t662 = true := checkShortTree_node_of h663_ok t664_ok t665_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F,T] t666 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t666
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t666_ok
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T,T] t667 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t667
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t667_ok
private def t640 : ShortTree := SN (some h641) t642 t655
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t655_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def h669 : HereWit := (DF 2)
private theorem h669_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T] h669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,F] t670 = true := rfl
private def h672 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T,T] h672 = true := rfl
private def h674 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T,T,F] h674 = true := rfl
private def h676 : HereWit := (DF 2)
private theorem h676_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T,T,F,F] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,F] t677 = true := rfl
private def h679 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T,T,F,F,T] h679 = true := rfl
private def t680 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))))
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,T,F] t680 = true := rfl
private def h682 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,F,T,T,F,F,T,T] h682 = true := rfl
private def t683 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,T,T,F] t683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,T,T,T] t684 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,T,T] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,F] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F,T] t685 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t685
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t685_ok
private def t686 : ShortTree := PF
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T,T] t686 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t686
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t686_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t635 : ShortTree := SN (some h636) t637 t668
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,F] t635 = true := checkShortTree_node_of h636_ok t637_ok t668_ok
private def h688 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h688_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T] h688 = true := rfl
private def h690 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h690_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F] h690 = true := rfl
private def h692 : HereWit := (DF 2)
private theorem h692_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F] h692 = true := rfl
private def t693 : ShortTree := PF
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,F] t693 = true := rfl
private def h695 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h695_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F,T] h695 = true := rfl
private def h697 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h697_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F,T,F] h697 = true := rfl
private def h699 : HereWit := (DF 2)
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F,T,F,F] h699 = true := rfl
private def t700 : ShortTree := PF
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,F] t700 = true := rfl
private def h702 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h702_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F,T,F,F,T] h702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,T,F] t703 = true := rfl
private def h705 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h705_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,F,T,T,F,F,T,F,F,T,T] h705 = true := rfl
private def t706 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t706 = true := rfl
private def t707 : ShortTree := PF
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t707 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t707
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,T,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t707_ok
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F,T] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,F] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t708 : ShortTree := PF
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F,T] t708 = true := rfl
private def t696 : ShortTree := SN (some h697) t698 t708
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,F] t696 = true := checkShortTree_node_of h697_ok t698_ok t708_ok
private def t709 : ShortTree := PF
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T,T] t709 = true := rfl
private def t694 : ShortTree := SN (some h695) t696 t709
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F,T] t694 = true := checkShortTree_node_of h695_ok t696_ok t709_ok
private def t691 : ShortTree := SN (some h692) t693 t694
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,F] t691 = true := checkShortTree_node_of h692_ok t693_ok t694_ok
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F,T] t710 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t710
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,F] t689 = true := checkShortTree_node_of h690_ok t691_ok t710_ok
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T,T] t711 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t711
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T,T] t687 = true := checkShortTree_node_of h688_ok t689_ok t711_ok
private def t633 : ShortTree := SN (some h634) t635 t687
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F,T] t633 = true := checkShortTree_node_of h634_ok t635_ok t687_ok
private def t630 : ShortTree := SN (some h631) t632 t633
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,F] t630 = true := checkShortTree_node_of h631_ok t632_ok t633_ok
private def h713 : HereWit := (DF 2)
private theorem h713_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T] h713 = true := rfl
private def t714 : ShortTree := (PL 2 1)
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,F] t714 = true := rfl
private def h716 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T] h716 = true := rfl
private def h718 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h718_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F] h718 = true := rfl
private def h720 : HereWit := (DF 2)
private theorem h720_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F] h720 = true := rfl
private def t721 : ShortTree := PF
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,F] t721 = true := rfl
private def h723 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h723_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T] h723 = true := rfl
private def h725 : HereWit := (DF 2)
private theorem h725_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,F] h725 = true := rfl
private def t726 : ShortTree := (PL 2 1)
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,F] t726 = true := rfl
private def h728 : HereWit := (DF 2)
private theorem h728_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,F,T] h728 = true := rfl
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,T,F] t729 = true := rfl
private def h731 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h731_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,F,T,T] h731 = true := rfl
private def t732 : ShortTree := (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,T,T,F] t732 = true := rfl
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,T,T,T] t733 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,T,T] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def h735 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,T] h735 = true := rfl
private def h737 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h737_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,T,F] h737 = true := rfl
private def h739 : HereWit := (DF 2)
private theorem h739_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,T,F,F] h739 = true := rfl
private def t740 : ShortTree := PF
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,F,F] t740 = true := rfl
private def h742 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_2104 3 [F,T,T,F,F,T,T,F,F,T] h742 = true := rfl
private def t743 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SL (DF 2)) PF)
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,F,T,F] t743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,F,T,T] t744 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,F,T] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,F] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t745 : ShortTree := PF
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F,T] t745 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t745
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,F] t736 = true := checkShortTree_node_of h737_ok t738_ok t745_ok
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T,T] t746 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t746
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t746_ok
private def t722 : ShortTree := SN (some h723) t724 t734
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F,T] t722 = true := checkShortTree_node_of h723_ok t724_ok t734_ok
private def t719 : ShortTree := SN (some h720) t721 t722
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,F] t719 = true := checkShortTree_node_of h720_ok t721_ok t722_ok
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F,T] t747 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t747
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t747_ok
private def t748 : ShortTree := PF
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T,T] t748 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t748
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t748_ok
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F,T] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def t628 : ShortTree := SN (some h629) t630 t712
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [F] t628 = true := checkShortTree_node_of h629_ok t630_ok t712_ok
private def h750 : HereWit := (HS (SW 2751 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h750_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T] h750 = true := rfl
private def h752_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [2] [] [T,F,F] [T,T,F,F])] 7)
private def d753_tl : List DesubTree := [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d753_tl_ok : checkDesubChildren certSigmaS1Tbl h752_st A0 0 F 3 d753_tl = true := rfl
private def d754 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h752_st (A0.setP 0 2) d754 = true := rfl
private def d753_l2 : List DesubTree := d754 :: d753_tl
private theorem d753_l2_ok : checkDesubChildren certSigmaS1Tbl h752_st A0 0 F 2 d753_l2 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d755 : DesubTree := (DR 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl h752_st (A0.setP 0 1) d755 = true := rfl
private def d753_l1 : List DesubTree := d755 :: d753_l2
private theorem d753_l1_ok : checkDesubChildren certSigmaS1Tbl h752_st A0 0 F 1 d753_l1 = true := checkDesubChildren_cons_of d755_ok d753_l2_ok
private def d756 : DesubTree := (DR 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h752_st (A0.setP 0 0) d756 = true := rfl
private def d753_l0 : List DesubTree := d756 :: d753_l1
private theorem d753_l0_ok : checkDesubChildren certSigmaS1Tbl h752_st A0 0 F 0 d753_l0 = true := checkDesubChildren_cons_of d756_ok d753_l1_ok
private def d753 : DesubTree := BP 0 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h752_st A0 d753 = true := checkDesubTree_branchP_of rfl d753_l0_ok
private def h752 : HereWit := HD d753
private theorem h752_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F] h752 = true := checkHereWit_deadDesub_of (st' := h752_st) rfl d753_ok
private def h758 : HereWit := (DF 2)
private theorem h758_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F] h758 = true := rfl
private def t759 : ShortTree := PF
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,F] t759 = true := rfl
private def h761 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h761_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T] h761 = true := rfl
private def h763 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F] h763 = true := rfl
private def h765 : HereWit := (DF 2)
private theorem h765_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F] h765 = true := rfl
private def t766 : ShortTree := PF
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,F] t766 = true := rfl
private def h768 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T] h768 = true := rfl
private def h770 : HereWit := (DF 2)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,F] h770 = true := rfl
private def t771 : ShortTree := PF
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,F] t771 = true := rfl
private def h773 : HereWit := (DF 2)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,F,T] h773 = true := rfl
private def t774 : ShortTree := PF
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,T,F] t774 = true := rfl
private def h776 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h776_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,F,T,T] h776 = true := rfl
private def t777 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SL (DF 2)) PF)
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,T,T,F] t777 = true := rfl
private def t778 : ShortTree := PF
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,T,T,T] t778 = true := rfl
private def t775 : ShortTree := SN (some h776) t777 t778
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,T,T] t775 = true := checkShortTree_node_of h776_ok t777_ok t778_ok
private def t772 : ShortTree := SN (some h773) t774 t775
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t775_ok
private def t769 : ShortTree := SN (some h770) t771 t772
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,F] t769 = true := checkShortTree_node_of h770_ok t771_ok t772_ok
private def h780 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h780_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,T] h780 = true := rfl
private def h782 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h782_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,T,F] h782 = true := rfl
private def h784 : HereWit := (DF 2)
private theorem h784_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,T,F,F] h784 = true := rfl
private def t785 : ShortTree := PF
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,F,F] t785 = true := rfl
private def h787 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h787_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,F,T,T,F,F,T] h787 = true := rfl
private def t788 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)])))
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t788 = true := rfl
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t789 = true := rfl
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,F,T] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def t783 : ShortTree := SN (some h784) t785 t786
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,F] t783 = true := checkShortTree_node_of h784_ok t785_ok t786_ok
private def t790 : ShortTree := PF
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F,T] t790 = true := rfl
private def t781 : ShortTree := SN (some h782) t783 t790
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,F] t781 = true := checkShortTree_node_of h782_ok t783_ok t790_ok
private def t791 : ShortTree := PF
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T,T] t791 = true := rfl
private def t779 : ShortTree := SN (some h780) t781 t791
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T,T] t779 = true := checkShortTree_node_of h780_ok t781_ok t791_ok
private def t767 : ShortTree := SN (some h768) t769 t779
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F,T] t767 = true := checkShortTree_node_of h768_ok t769_ok t779_ok
private def t764 : ShortTree := SN (some h765) t766 t767
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,F] t764 = true := checkShortTree_node_of h765_ok t766_ok t767_ok
private def h793 : HereWit := (DF 2)
private theorem h793_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,T] h793 = true := rfl
private def t794 : ShortTree := PF
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,F] t794 = true := rfl
private def h796 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h796_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,T,T] h796 = true := rfl
private def h798 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h798_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,F,T,T,F] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (HS (SW 2556 0 1 2 0 [6,2,0,1,7,3,5,4,8]))) PF)))
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,T,F,F] t799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,T,F,T] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,T,F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t801 : ShortTree := PF
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,T,T] t801 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t801
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T,T] t795 = true := checkShortTree_node_of h796_ok t797_ok t801_ok
private def t792 : ShortTree := SN (some h793) t794 t795
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F,T] t792 = true := checkShortTree_node_of h793_ok t794_ok t795_ok
private def t762 : ShortTree := SN (some h763) t764 t792
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,F] t762 = true := checkShortTree_node_of h763_ok t764_ok t792_ok
private def h803 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h803_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T] h803 = true := rfl
private def h805 : HereWit := (HS (SW 2557 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h805_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F] h805 = true := rfl
private def h807 : HereWit := (DF 2)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F,F] h807 = true := rfl
private def t808 : ShortTree := PF
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,F] t808 = true := rfl
private def h810 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F,F,T] h810 = true := rfl
private def h812 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h812_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F,F,T,F] h812 = true := rfl
private def h814 : HereWit := (DF 2)
private theorem h814_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F,F,T,F,F] h814 = true := rfl
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,F,F] t815 = true := rfl
private def h817 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h817_ok : checkHereWit certSigmaS1Tbl st_2104 3 [T,F,F,T,T,F,F,T,F,F,T] h817 = true := rfl
private def t818 : ShortTree := (SL (DF 2))
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t818 = true := rfl
private def t819 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t819 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,F,T] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t813 : ShortTree := SN (some h814) t815 t816
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,F] t813 = true := checkShortTree_node_of h814_ok t815_ok t816_ok
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F,T] t820 = true := rfl
private def t811 : ShortTree := SN (some h812) t813 t820
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,F] t811 = true := checkShortTree_node_of h812_ok t813_ok t820_ok
private def t821 : ShortTree := PF
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T,T] t821 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t821
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t821_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t822 : ShortTree := PF
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F,T] t822 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t822
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,F] t804 = true := checkShortTree_node_of h805_ok t806_ok t822_ok
private def t823 : ShortTree := PF
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T,T] t823 = true := rfl
private def t802 : ShortTree := SN (some h803) t804 t823
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T,T] t802 = true := checkShortTree_node_of h803_ok t804_ok t823_ok
private def t760 : ShortTree := SN (some h761) t762 t802
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F,T] t760 = true := checkShortTree_node_of h761_ok t762_ok t802_ok
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,F] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t824 : ShortTree := (PL 2 1)
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F,T] t824 = true := rfl
private def t751 : ShortTree := SN (some h752) t757 t824
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,F] t751 = true := checkShortTree_node_of h752_ok t757_ok t824_ok
private def t825 : ShortTree := (PL 2 1)
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T,T] t825 = true := rfl
private def t749 : ShortTree := SN (some h750) t751 t825
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [T] t749 = true := checkShortTree_node_of h750_ok t751_ok t825_ok
private def t627 : ShortTree := SN none t628 t749
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_2104 3 T [] t627 = true := checkShortTree_node_of rfl t628_ok t749_ok
private theorem st_2104_ok : ∃ st mv, certSigmaS1Tbl.get 2104 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2104) (mv := MF 3 T (LS (SW 2555 3 0 1 2 [6,7,8,2,0,1,5,3,4])) t627) rfl (checkSigmaMove_freeze_of rfl rfl t627_ok)

private def st_2105 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def lst_2105 : SState := ⟨st_2105.frags, setBit4 st_2105.lmask 2⟩
private def d826_tl : List DesubTree := [(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d826_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 5 d826_tl = true := rfl
private def d827 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d827_ok : checkDesubTree certSigmaS1Tbl lst_2105 (A0.setP 0 4) d827 = true := rfl
private def d826_l4 : List DesubTree := d827 :: d826_tl
private theorem d826_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 4 d826_l4 = true := checkDesubChildren_cons_of d827_ok d826_tl_ok
private def d828 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d828_ok : checkDesubTree certSigmaS1Tbl lst_2105 (A0.setP 0 3) d828 = true := rfl
private def d826_l3 : List DesubTree := d828 :: d826_l4
private theorem d826_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 3 d826_l3 = true := checkDesubChildren_cons_of d828_ok d826_l4_ok
private def d829 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d829_ok : checkDesubTree certSigmaS1Tbl lst_2105 (A0.setP 0 2) d829 = true := rfl
private def d826_l2 : List DesubTree := d829 :: d826_l3
private theorem d826_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 2 d826_l2 = true := checkDesubChildren_cons_of d829_ok d826_l3_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl lst_2105 (A0.setP 0 1) d830 = true := rfl
private def d826_l1 : List DesubTree := d830 :: d826_l2
private theorem d826_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 1 d826_l1 = true := checkDesubChildren_cons_of d830_ok d826_l2_ok
private def d831 : DesubTree := (DR 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl lst_2105 (A0.setP 0 0) d831 = true := rfl
private def d826_l0 : List DesubTree := d831 :: d826_l1
private theorem d826_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2105 A0 0 F 0 d826_l0 = true := checkDesubChildren_cons_of d831_ok d826_l1_ok
private def d826 : DesubTree := BP 0 d826_l0
private theorem d826_ok : checkDesubTree certSigmaS1Tbl lst_2105 A0 d826 = true := checkDesubTree_branchP_of rfl d826_l0_ok
private def h834 : HereWit := (DF 8)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F] h834 = true := rfl
private def h836 : HereWit := (DF 2)
private theorem h836_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F] h836 = true := rfl
private def t837 : ShortTree := PF
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,F] t837 = true := rfl
private def h839 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6)]))
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F,T] h839 = true := rfl
private def h841 : HereWit := (DF 8)
private theorem h841_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F,T,F] h841 = true := rfl
private def t842 : ShortTree := (PL 8 1)
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,F] t842 = true := rfl
private def h844 : HereWit := (DF 2)
private theorem h844_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F,T,F,T] h844 = true := rfl
private def t845 : ShortTree := PF
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,F] t845 = true := rfl
private def h847 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h847_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F,T,F,T,T] h847 = true := rfl
private def h849 : HereWit := (DF 8)
private theorem h849_ok : checkHereWit certSigmaS1Tbl st_2105 2 [F,F,T,F,T,T,F] h849 = true := rfl
private def t850 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 2)) PF) PF)))
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,T,F,F] t850 = true := rfl
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,T,F,T] t851 = true := rfl
private def t848 : ShortTree := SN (some h849) t850 t851
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,T,F] t848 = true := checkShortTree_node_of h849_ok t850_ok t851_ok
private def t852 : ShortTree := PF
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,T,T] t852 = true := rfl
private def t846 : ShortTree := SN (some h847) t848 t852
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T,T] t846 = true := checkShortTree_node_of h847_ok t848_ok t852_ok
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F,T] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,F] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t853 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 8 1))) PF) PF)) PF) PF)
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T,T] t853 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t853
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F,T] t838 = true := checkShortTree_node_of h839_ok t840_ok t853_ok
private def t835 : ShortTree := SN (some h836) t837 t838
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,F] t835 = true := checkShortTree_node_of h836_ok t837_ok t838_ok
private def t854 : ShortTree := (PL 8 1)
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F,T] t854 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t854
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [F] t833 = true := checkShortTree_node_of h834_ok t835_ok t854_ok
private def t855 : ShortTree := (PL 8 1)
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [T] t855 = true := rfl
private def t832 : ShortTree := SN none t833 t855
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_2105 2 T [] t832 = true := checkShortTree_node_of rfl t833_ok t855_ok
private theorem st_2105_ok : ∃ st mv, certSigmaS1Tbl.get 2105 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2105) (mv := MF 2 T (LD d826) t832) rfl (checkSigmaMove_freeze_of rfl d826_ok t832_ok)

private def st_2106 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h858 : HereWit := (DF 8)
private theorem h858_ok : checkHereWit certSigmaS1Tbl st_2106 2 [F] h858 = true := rfl
private def t859 : ShortTree := (PR 2 2)
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [F,F] t859 = true := rfl
private def h861 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h861_ok : checkHereWit certSigmaS1Tbl st_2106 2 [T,F] h861 = true := rfl
private def t862 : ShortTree := (PR 8 1)
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [F,T,F] t862 = true := rfl
private def h864 : HereWit := (DF 2)
private theorem h864_ok : checkHereWit certSigmaS1Tbl st_2106 2 [T,T,F] h864 = true := rfl
private def h866 : HereWit := (DF 8)
private theorem h866_ok : checkHereWit certSigmaS1Tbl st_2106 2 [F,T,T,F] h866 = true := rfl
private def t867 : ShortTree := (SN (some (DF 8)) PF (SN (some (HS (SW 2559 0 1 0 0 [6,0,2,1,7,3,4,5]))) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 8)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SL (HS (SW 2560 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF)) PF)))
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [F,F,T,T,F] t867 = true := rfl
private def t868 : ShortTree := (PR 8 1)
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [T,F,T,T,F] t868 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t868
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [F,T,T,F] t865 = true := checkShortTree_node_of h866_ok t867_ok t868_ok
private def t869 : ShortTree := PF
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [T,T,T,F] t869 = true := rfl
private def t863 : ShortTree := SN (some h864) t865 t869
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [T,T,F] t863 = true := checkShortTree_node_of h864_ok t865_ok t869_ok
private def t860 : ShortTree := SN (some h861) t862 t863
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [T,F] t860 = true := checkShortTree_node_of h861_ok t862_ok t863_ok
private def t857 : ShortTree := SN (some h858) t859 t860
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [F] t857 = true := checkShortTree_node_of h858_ok t859_ok t860_ok
private def t870 : ShortTree := (PR 8 1)
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [T] t870 = true := rfl
private def t856 : ShortTree := SN none t857 t870
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_2106 2 F [] t856 = true := checkShortTree_node_of rfl t857_ok t870_ok
private theorem st_2106_ok : ∃ st mv, certSigmaS1Tbl.get 2106 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2106) (mv := MF 2 F (LS (SW 2558 2 0 1 0 [8,6,7,2,0,1,5,3,4])) t856) rfl (checkSigmaMove_freeze_of rfl rfl t856_ok)

private def st_2107 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def t872 : ShortTree := (PL 8 1)
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [F] t872 = true := rfl
private def h874 : HereWit := (DF 8)
private theorem h874_ok : checkHereWit certSigmaS1Tbl st_2107 2 [T] h874 = true := rfl
private def h876 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h876_ok : checkHereWit certSigmaS1Tbl st_2107 2 [T,F] h876 = true := rfl
private def t877 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 8 1) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (DF 8)) (SL (HS (SW 2562 0 1 0 0 [6,2,0,1,7,3,5,4]))) PF))) PF) PF))) (PL 8 1)))
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [T,F,F] t877 = true := rfl
private def t878 : ShortTree := (PL 2 1)
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [T,F,T] t878 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t878
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [T,F] t875 = true := checkShortTree_node_of h876_ok t877_ok t878_ok
private def t879 : ShortTree := (PL 2 1)
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [T,T] t879 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t879
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [T] t873 = true := checkShortTree_node_of h874_ok t875_ok t879_ok
private def t871 : ShortTree := SN none t872 t873
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_2107 2 T [] t871 = true := checkShortTree_node_of rfl t872_ok t873_ok
private theorem st_2107_ok : ∃ st mv, certSigmaS1Tbl.get 2107 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2107) (mv := MF 2 T (LS (SW 2561 2 0 1 0 [8,6,7,2,0,1,5,3,4])) t871) rfl (checkSigmaMove_freeze_of rfl rfl t871_ok)

private def st_2108 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 3)
private def lst_2108 : SState := ⟨st_2108.frags, setBit4 st_2108.lmask 2⟩
private def d880_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d880_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2108 A0 0 F 3 d880_tl = true := rfl
private def d881_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d881_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 5 d881_tl = true := rfl
private def d882 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d882_ok : checkDesubTree certSigmaS1Tbl lst_2108 ((A0.setP 0 2).setS 2 4) d882 = true := rfl
private def d881_l4 : List DesubTree := d882 :: d881_tl
private theorem d881_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 4 d881_l4 = true := checkDesubChildren_cons_of d882_ok d881_tl_ok
private def d883 : DesubTree := (DG 3 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl lst_2108 ((A0.setP 0 2).setS 2 3) d883 = true := rfl
private def d881_l3 : List DesubTree := d883 :: d881_l4
private theorem d881_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 3 d881_l3 = true := checkDesubChildren_cons_of d883_ok d881_l4_ok
private def d884 : DesubTree := (DG 3 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl lst_2108 ((A0.setP 0 2).setS 2 2) d884 = true := rfl
private def d881_l2 : List DesubTree := d884 :: d881_l3
private theorem d881_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 2 d881_l2 = true := checkDesubChildren_cons_of d884_ok d881_l3_ok
private def d885 : DesubTree := (DG 3 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl lst_2108 ((A0.setP 0 2).setS 2 1) d885 = true := rfl
private def d881_l1 : List DesubTree := d885 :: d881_l2
private theorem d881_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 1 d881_l1 = true := checkDesubChildren_cons_of d885_ok d881_l2_ok
private def d886 : DesubTree := (DG 3 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl lst_2108 ((A0.setP 0 2).setS 2 0) d886 = true := rfl
private def d881_l0 : List DesubTree := d886 :: d881_l1
private theorem d881_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2108 (A0.setP 0 2) 2 T 0 d881_l0 = true := checkDesubChildren_cons_of d886_ok d881_l1_ok
private def d881 : DesubTree := BS 2 d881_l0
private theorem d881_ok : checkDesubTree certSigmaS1Tbl lst_2108 (A0.setP 0 2) d881 = true := checkDesubTree_branchS_of rfl d881_l0_ok
private def d880_l2 : List DesubTree := d881 :: d880_tl
private theorem d880_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2108 A0 0 F 2 d880_l2 = true := checkDesubChildren_cons_of d881_ok d880_tl_ok
private def d887 : DesubTree := (DR 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl lst_2108 (A0.setP 0 1) d887 = true := rfl
private def d880_l1 : List DesubTree := d887 :: d880_l2
private theorem d880_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2108 A0 0 F 1 d880_l1 = true := checkDesubChildren_cons_of d887_ok d880_l2_ok
private def d888 : DesubTree := (DR 0)
private theorem d888_ok : checkDesubTree certSigmaS1Tbl lst_2108 (A0.setP 0 0) d888 = true := rfl
private def d880_l0 : List DesubTree := d888 :: d880_l1
private theorem d880_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2108 A0 0 F 0 d880_l0 = true := checkDesubChildren_cons_of d888_ok d880_l1_ok
private def d880 : DesubTree := BP 0 d880_l0
private theorem d880_ok : checkDesubTree certSigmaS1Tbl lst_2108 A0 d880 = true := checkDesubTree_branchP_of rfl d880_l0_ok
private def h891 : HereWit := (DF 5)
private theorem h891_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F] h891 = true := rfl
private def h893 : HereWit := (DF 3)
private theorem h893_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F,F] h893 = true := rfl
private def t894 : ShortTree := PF
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,F] t894 = true := rfl
private def h896 : HereWit := (DF 5)
private theorem h896_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F,F,T] h896 = true := rfl
private def h898 : HereWit := (DF 5)
private theorem h898_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F,F,T,F] h898 = true := rfl
private def t899 : ShortTree := (PL 5 0)
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,F] t899 = true := rfl
private def h901 : HereWit := (DF 3)
private theorem h901_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F,F,T,F,T] h901 = true := rfl
private def t902 : ShortTree := PF
private theorem t902_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,T,F] t902 = true := rfl
private def h904 : HereWit := (HD (BS 0 [(DL 5),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0)]))
private theorem h904_ok : checkHereWit certSigmaS1Tbl st_2108 2 [F,F,T,F,T,T] h904 = true := rfl
private def t905 : ShortTree := (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 5),(DL 0),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 5),(DL 0),(DL 0),(DL 0)]))))) (SN (some (DF 5)) (SN (some (DF 5)) (SL (DF 3)) PF) PF))) PF)
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,T,T,F] t905 = true := rfl
private def t906 : ShortTree := PF
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,T,T,T] t906 = true := rfl
private def t903 : ShortTree := SN (some h904) t905 t906
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,T,T] t903 = true := checkShortTree_node_of h904_ok t905_ok t906_ok
private def t900 : ShortTree := SN (some h901) t902 t903
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F,T] t900 = true := checkShortTree_node_of h901_ok t902_ok t903_ok
private def t897 : ShortTree := SN (some h898) t899 t900
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,F] t897 = true := checkShortTree_node_of h898_ok t899_ok t900_ok
private def t907 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t907_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T,T] t907 = true := rfl
private def t895 : ShortTree := SN (some h896) t897 t907
private theorem t895_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F,T] t895 = true := checkShortTree_node_of h896_ok t897_ok t907_ok
private def t892 : ShortTree := SN (some h893) t894 t895
private theorem t892_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,F] t892 = true := checkShortTree_node_of h893_ok t894_ok t895_ok
private def t908 : ShortTree := (PL 8 1)
private theorem t908_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F,T] t908 = true := rfl
private def t890 : ShortTree := SN (some h891) t892 t908
private theorem t890_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [F] t890 = true := checkShortTree_node_of h891_ok t892_ok t908_ok
private def t909 : ShortTree := (PL 8 1)
private theorem t909_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [T] t909 = true := rfl
private def t889 : ShortTree := SN none t890 t909
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_2108 2 T [] t889 = true := checkShortTree_node_of rfl t890_ok t909_ok
private theorem st_2108_ok : ∃ st mv, certSigmaS1Tbl.get 2108 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2108) (mv := MF 2 T (LD d880) t889) rfl (checkSigmaMove_freeze_of rfl d880_ok t889_ok)

private def st_2109 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 3)
private def h912 : HereWit := (DF 5)
private theorem h912_ok : checkHereWit certSigmaS1Tbl st_2109 2 [F] h912 = true := rfl
private def t913 : ShortTree := (PR 3 2)
private theorem t913_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [F,F] t913 = true := rfl
private def h915 : HereWit := (DF 5)
private theorem h915_ok : checkHereWit certSigmaS1Tbl st_2109 2 [T,F] h915 = true := rfl
private def t916 : ShortTree := (PR 5 0)
private theorem t916_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [F,T,F] t916 = true := rfl
private def h918 : HereWit := (DF 3)
private theorem h918_ok : checkHereWit certSigmaS1Tbl st_2109 2 [T,T,F] h918 = true := rfl
private def h920 : HereWit := (DF 5)
private theorem h920_ok : checkHereWit certSigmaS1Tbl st_2109 2 [F,T,T,F] h920 = true := rfl
private def t921 : ShortTree := (SN (some (DF 5)) PF (SN (some (HS (SW 2564 0 1 0 0 [0,5,1,3,2,4,6]))) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 5)) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SL (HS (SW 2565 0 1 0 0 [0,5,1,3,2,4,6])))) PF) PF)) PF)))
private theorem t921_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [F,F,T,T,F] t921 = true := rfl
private def t922 : ShortTree := (PR 5 0)
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [T,F,T,T,F] t922 = true := rfl
private def t919 : ShortTree := SN (some h920) t921 t922
private theorem t919_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [F,T,T,F] t919 = true := checkShortTree_node_of h920_ok t921_ok t922_ok
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [T,T,T,F] t923 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t923
private theorem t917_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [T,T,F] t917 = true := checkShortTree_node_of h918_ok t919_ok t923_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [T,F] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t911 : ShortTree := SN (some h912) t913 t914
private theorem t911_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [F] t911 = true := checkShortTree_node_of h912_ok t913_ok t914_ok
private def t924 : ShortTree := (PR 5 0)
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [T] t924 = true := rfl
private def t910 : ShortTree := SN none t911 t924
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_2109 2 F [] t910 = true := checkShortTree_node_of rfl t911_ok t924_ok
private theorem st_2109_ok : ∃ st mv, certSigmaS1Tbl.get 2109 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2109) (mv := MF 2 F (LS (SW 2563 2 0 1 0 [5,8,6,7,0,3,1,2,4])) t910) rfl (checkSigmaMove_freeze_of rfl rfl t910_ok)

private def st_2110 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t925 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (SL (HS (SW 2567 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) (PL 7 1))) (PL 3 1)) (PL 3 1)))
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_2110 1 T [] t925 = true := rfl
private theorem st_2110_ok : ∃ st mv, certSigmaS1Tbl.get 2110 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2110) (mv := MF 1 T (LS (SW 2566 1 0 0 0 [4,6,7,5,0,3,1,2])) t925) rfl (checkSigmaMove_freeze_of rfl rfl t925_ok)

private def st_2111 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t926 : ShortTree := (SN none (PL 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 0) (SN (some (DF 2)) (SL (HS (SW 2114 0 0 0 0 [0,2,1]))) PF))) PF) PF))) (PL 6 1))) (PL 2 0)) (PL 2 0)))
private theorem t926_ok : checkShortTree certSigmaS1Tbl st_2111 1 T [] t926 = true := rfl
private theorem st_2111_ok : ∃ st mv, certSigmaS1Tbl.get 2111 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2111) (mv := MF 1 T (LS (SW 2568 1 0 0 0 [2,3,5,6,4,0,1])) t926) rfl (checkSigmaMove_freeze_of rfl rfl t926_ok)

private def st_2112 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def t927 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2570 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t927_ok : checkShortTree certSigmaS1Tbl st_2112 2 F [] t927 = true := rfl
private theorem st_2112_ok : ∃ st mv, certSigmaS1Tbl.get 2112 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2112) (mv := MF 2 F (LS (SW 2569 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t927) rfl (checkSigmaMove_freeze_of rfl rfl t927_ok)

private def sl13 : List SigmaMove := [
  (MF 1 F (LS (SW 2571 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (HS (SW 2572 0 0 0 0 [0,1,4,2,3]))) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0))),
  (MF 0 F (LS (SW 2573 0 0 0 0 [0,1,2])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 2113 sl13 = true := rfl

theorem sigmaS1P28_ok :
    ∀ i, 2068 ≤ i → i < 2115 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2091
  · 
    by_cases h1 : i < 2079
    · 
      by_cases h2 : i < 2073
      · 
        by_cases h3 : i < 2070
        · 
          by_cases h4 : i < 2069
          · exact (by omega : 2068 = i) ▸ st_2068_ok
          · exact (by omega : 2069 = i) ▸ st_2069_ok
        · 
          by_cases h5 : i < 2071
          · exact (by omega : 2070 = i) ▸ st_2070_ok
          · 
            by_cases h6 : i < 2072
            · exact (by omega : 2071 = i) ▸ st_2071_ok
            · exact (by omega : 2072 = i) ▸ st_2072_ok
      · 
        by_cases h7 : i < 2076
        · 
          by_cases h8 : i < 2074
          · exact (by omega : 2073 = i) ▸ st_2073_ok
          · 
            by_cases h9 : i < 2075
            · exact (by omega : 2074 = i) ▸ st_2074_ok
            · exact (by omega : 2075 = i) ▸ st_2075_ok
        · 
          by_cases h10 : i < 2077
          · exact (by omega : 2076 = i) ▸ st_2076_ok
          · 
            by_cases h11 : i < 2078
            · exact (by omega : 2077 = i) ▸ st_2077_ok
            · exact (by omega : 2078 = i) ▸ st_2078_ok
    · 
      by_cases h12 : i < 2085
      · 
        by_cases h13 : i < 2082
        · 
          by_cases h14 : i < 2080
          · exact (by omega : 2079 = i) ▸ st_2079_ok
          · 
            by_cases h15 : i < 2081
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2081; omega)
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2082; omega)
        · 
          by_cases h16 : i < 2083
          · exact (by omega : 2082 = i) ▸ st_2082_ok
          · 
            by_cases h17 : i < 2084
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2084; omega)
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2085; omega)
      · 
        by_cases h18 : i < 2088
        · 
          by_cases h19 : i < 2086
          · exact (by omega : 2085 = i) ▸ st_2085_ok
          · 
            by_cases h20 : i < 2087
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2087; omega)
            · exact (by omega : 2087 = i) ▸ st_2087_ok
        · 
          by_cases h21 : i < 2089
          · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2089; omega)
          · 
            by_cases h22 : i < 2090
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2090; omega)
            · exact (by omega : 2090 = i) ▸ st_2090_ok
  · 
    by_cases h23 : i < 2102
    · 
      by_cases h24 : i < 2096
      · 
        by_cases h25 : i < 2093
        · 
          by_cases h26 : i < 2092
          · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2092; omega)
          · exact (by omega : 2092 = i) ▸ st_2092_ok
        · 
          by_cases h27 : i < 2094
          · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2094; omega)
          · 
            by_cases h28 : i < 2095
            · exact (by omega : 2094 = i) ▸ st_2094_ok
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2096; omega)
      · 
        by_cases h29 : i < 2099
        · 
          by_cases h30 : i < 2097
          · exact (by omega : 2096 = i) ▸ st_2096_ok
          · 
            by_cases h31 : i < 2098
            · exact (by omega : 2097 = i) ▸ st_2097_ok
            · exact (by omega : 2098 = i) ▸ st_2098_ok
        · 
          by_cases h32 : i < 2100
          · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2100; omega)
          · 
            by_cases h33 : i < 2101
            · exact (by omega : 2100 = i) ▸ st_2100_ok
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2102; omega)
    · 
      by_cases h34 : i < 2108
      · 
        by_cases h35 : i < 2105
        · 
          by_cases h36 : i < 2103
          · exact (by omega : 2102 = i) ▸ st_2102_ok
          · 
            by_cases h37 : i < 2104
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2104; omega)
            · exact (by omega : 2104 = i) ▸ st_2104_ok
        · 
          by_cases h38 : i < 2106
          · exact (by omega : 2105 = i) ▸ st_2105_ok
          · 
            by_cases h39 : i < 2107
            · exact (by omega : 2106 = i) ▸ st_2106_ok
            · exact (by omega : 2107 = i) ▸ st_2107_ok
      · 
        by_cases h40 : i < 2111
        · 
          by_cases h41 : i < 2109
          · exact (by omega : 2108 = i) ▸ st_2108_ok
          · 
            by_cases h42 : i < 2110
            · exact (by omega : 2109 = i) ▸ st_2109_ok
            · exact (by omega : 2110 = i) ▸ st_2110_ok
        · 
          by_cases h43 : i < 2112
          · exact (by omega : 2111 = i) ▸ st_2111_ok
          · 
            by_cases h44 : i < 2113
            · exact (by omega : 2112 = i) ▸ st_2112_ok
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2115; omega)

end SigmaS1P28

end XYXAvoid
