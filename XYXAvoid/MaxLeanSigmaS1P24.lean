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
# Pure-Kernel `W_sigma` Verification Part 24 for `S1` (states 2006..2036)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P24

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

private def st_2006 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F])] 3)
private def lst_2006 : SState := ⟨st_2006.frags, setBit4 st_2006.lmask 2⟩
private def d0_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 6 d0_tl = true := rfl
private def d1 : DesubTree := (DL 0)
private theorem d1_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 5) d1 = true := rfl
private def d0_l5 : List DesubTree := d1 :: d0_tl
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DL 0)
private theorem d2_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 4) d2 = true := rfl
private def d0_l4 : List DesubTree := d2 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d2_ok d0_l5_ok
private def d3 : DesubTree := (DL 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 3) d3 = true := rfl
private def d0_l3 : List DesubTree := d3 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d3_ok d0_l4_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 2) d4 = true := rfl
private def d0_l2 : List DesubTree := d4 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d4_ok d0_l3_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 1) d5 = true := rfl
private def d0_l1 : List DesubTree := d5 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d5_ok d0_l2_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl lst_2006 (A0.setS 0 0) d6 = true := rfl
private def d0_l0 : List DesubTree := d6 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2006 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d6_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl lst_2006 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def t8 : ShortTree := (PL 8 0)
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [F] t8 = true := rfl
private def h10 : HereWit := (DF 8)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T] h10 = true := rfl
private def h12 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F] h12 = true := rfl
private def t13 : ShortTree := (PL 8 0)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,F] t13 = true := rfl
private def h15 : HereWit := (DF 8)
private theorem h15_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F,T] h15 = true := rfl
private def t16 : ShortTree := PF
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,F] t16 = true := rfl
private def h18 : HereWit := (DF 3)
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F,T,T] h18 = true := rfl
private def h20 : HereWit := (DF 3)
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F,T,T,F] h20 = true := rfl
private def h22 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F,T,T,F,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,F,F] t23 = true := rfl
private def h25 : HereWit := (DF 8)
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,F,T,T,F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) PF)))
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,F,T,F] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,F,T,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := PF
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T,T] t29 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t29
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T,T] t17 = true := checkShortTree_node_of h18_ok t19_ok t29_ok
private def t14 : ShortTree := SN (some h15) t16 t17
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F,T] t14 = true := checkShortTree_node_of h15_ok t16_ok t17_ok
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def h31 : HereWit := (DF 3)
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,T] h31 = true := rfl
private def h33 : HereWit := (DF 3)
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,T,F] h33 = true := rfl
private def h35 : HereWit := (DF 8)
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,T,F,F] h35 = true := rfl
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,F,F] t36 = true := rfl
private def h38 : HereWit := (DF 8)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_2006 2 [T,T,F,F,T] h38 = true := rfl
private def t39 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SL (DF 3)) PF))) (PL 8 0))) (PL 8 0))
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,F,T,F] t39 = true := rfl
private def t40 : ShortTree := (PL 8 0)
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,F,T,T] t40 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,F,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def t41 : ShortTree := PF
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F,T] t41 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t41
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t41_ok
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T,T] t42 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t42
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t42_ok
private def t9 : ShortTree := SN (some h10) t11 t30
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [T] t9 = true := checkShortTree_node_of h10_ok t11_ok t30_ok
private def t7 : ShortTree := SN none t8 t9
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_2006 2 T [] t7 = true := checkShortTree_node_of rfl t8_ok t9_ok
private theorem st_2006_ok : ∃ st mv, certSigmaS1Tbl.get 2006 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2006) (mv := MF 2 T (LD d0) t7) rfl (checkSigmaMove_freeze_of rfl d0_ok t7_ok)

private def st_2007 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 3)
private def t44 : ShortTree := (PL 8 0)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [F] t44 = true := rfl
private def h46 : HereWit := (DF 8)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_2007 2 [T] h46 = true := rfl
private def t47 : ShortTree := (PL 8 0)
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,F] t47 = true := rfl
private def h49 : HereWit := (DF 3)
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_2007 2 [T,T] h49 = true := rfl
private def h51 : HereWit := (DF 3)
private theorem h51_ok : checkHereWit certSigmaS1Tbl st_2007 2 [T,T,F] h51 = true := rfl
private def h53 : HereWit := (DF 8)
private theorem h53_ok : checkHereWit certSigmaS1Tbl st_2007 2 [T,T,F,F] h53 = true := rfl
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,F,F] t54 = true := rfl
private def h56 : HereWit := (HS (SW 2321 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_2007 2 [T,T,F,F,T] h56 = true := rfl
private def t57 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2322 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SL (DF 3)))) PF) PF)))
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,F,T,F] t57 = true := rfl
private def t58 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2323 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF) PF)
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,F,T,T] t58 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,F,T] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t52 : ShortTree := SN (some h53) t54 t55
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,F] t52 = true := checkShortTree_node_of h53_ok t54_ok t55_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F,T] t59 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t59
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,F] t50 = true := checkShortTree_node_of h51_ok t52_ok t59_ok
private def t60 : ShortTree := PF
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T,T] t60 = true := rfl
private def t48 : ShortTree := SN (some h49) t50 t60
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t60_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t43 : ShortTree := SN none t44 t45
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_2007 2 T [] t43 = true := checkShortTree_node_of rfl t44_ok t45_ok
private theorem st_2007_ok : ∃ st mv, certSigmaS1Tbl.get 2007 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2007) (mv := MF 2 T (LS (SW 2320 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t43) rfl (checkSigmaMove_freeze_of rfl rfl t43_ok)

private def st_2008 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def t61 : ShortTree := (SN none (PL 8 0) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2325 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2326 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_2008 2 T [] t61 = true := rfl
private theorem st_2008_ok : ∃ st mv, certSigmaS1Tbl.get 2008 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2008) (mv := MF 2 T (LS (SW 2324 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t61) rfl (checkSigmaMove_freeze_of rfl rfl t61_ok)

private def st_2009 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 7)
private def h64 : HereWit := (HS (SW 2672 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F] h64 = true := rfl
private def h66_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T]] [T] [])] 7)
private def d67_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 7 d67_tl = true := rfl
private def d68 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 6) d68 = true := rfl
private def d67_l6 : List DesubTree := d68 :: d67_tl
private theorem d67_l6_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 6 d67_l6 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 5) d69 = true := rfl
private def d67_l5 : List DesubTree := d69 :: d67_l6
private theorem d67_l5_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 5 d67_l5 = true := checkDesubChildren_cons_of d69_ok d67_l6_ok
private def d70 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 4) d70 = true := rfl
private def d67_l4 : List DesubTree := d70 :: d67_l5
private theorem d67_l4_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 4 d67_l4 = true := checkDesubChildren_cons_of d70_ok d67_l5_ok
private def d71 : DesubTree := (DL 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 3) d71 = true := rfl
private def d67_l3 : List DesubTree := d71 :: d67_l4
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 3 d67_l3 = true := checkDesubChildren_cons_of d71_ok d67_l4_ok
private def d72 : DesubTree := (DL 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 2) d72 = true := rfl
private def d67_l2 : List DesubTree := d72 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 2 d67_l2 = true := checkDesubChildren_cons_of d72_ok d67_l3_ok
private def d73 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 1) d73 = true := rfl
private def d67_l1 : List DesubTree := d73 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 1 d67_l1 = true := checkDesubChildren_cons_of d73_ok d67_l2_ok
private def d74_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d74_tl_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setS 0 0) 1 F 4 d74_tl = true := rfl
private def d75 : DesubTree := (DG 0 1)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setS 0 0).setP 1 3) d75 = true := rfl
private def d74_l3 : List DesubTree := d75 :: d74_tl
private theorem d74_l3_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setS 0 0) 1 F 3 d74_l3 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (DG 0 1)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setS 0 0).setP 1 2) d76 = true := rfl
private def d74_l2 : List DesubTree := d76 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setS 0 0) 1 F 2 d74_l2 = true := checkDesubChildren_cons_of d76_ok d74_l3_ok
private def d77 : DesubTree := (DG 0 1)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setS 0 0).setP 1 1) d77 = true := rfl
private def d74_l1 : List DesubTree := d77 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setS 0 0) 1 F 1 d74_l1 = true := checkDesubChildren_cons_of d77_ok d74_l2_ok
private def d78 : DesubTree := (DG 0 1)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h66_st ((A0.setS 0 0).setP 1 0) d78 = true := rfl
private def d74_l0 : List DesubTree := d78 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS1Tbl h66_st (A0.setS 0 0) 1 F 0 d74_l0 = true := checkDesubChildren_cons_of d78_ok d74_l1_ok
private def d74 : DesubTree := BP 1 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h66_st (A0.setS 0 0) d74 = true := checkDesubTree_branchP_of rfl d74_l0_ok
private def d67_l0 : List DesubTree := d74 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl h66_st A0 0 T 0 d67_l0 = true := checkDesubChildren_cons_of d74_ok d67_l1_ok
private def d67 : DesubTree := BS 0 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h66_st A0 d67 = true := checkDesubTree_branchS_of rfl d67_l0_ok
private def h66 : HereWit := HD d67
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F] h66 = true := checkHereWit_deadDesub_of (st' := h66_st) rfl d67_ok
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,F] t79 = true := rfl
private def h81_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 7)
private def d82_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 7 d82_tl = true := rfl
private def d83 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 6) d83 = true := rfl
private def d82_l6 : List DesubTree := d83 :: d82_tl
private theorem d82_l6_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 6 d82_l6 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d84 : DesubTree := (DL 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 5) d84 = true := rfl
private def d82_l5 : List DesubTree := d84 :: d82_l6
private theorem d82_l5_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 5 d82_l5 = true := checkDesubChildren_cons_of d84_ok d82_l6_ok
private def d85 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 4) d85 = true := rfl
private def d82_l4 : List DesubTree := d85 :: d82_l5
private theorem d82_l4_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 4 d82_l4 = true := checkDesubChildren_cons_of d85_ok d82_l5_ok
private def d86 : DesubTree := (DL 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 3) d86 = true := rfl
private def d82_l3 : List DesubTree := d86 :: d82_l4
private theorem d82_l3_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 3 d82_l3 = true := checkDesubChildren_cons_of d86_ok d82_l4_ok
private def d87 : DesubTree := (DL 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 2) d87 = true := rfl
private def d82_l2 : List DesubTree := d87 :: d82_l3
private theorem d82_l2_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 2 d82_l2 = true := checkDesubChildren_cons_of d87_ok d82_l3_ok
private def d88 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 1) d88 = true := rfl
private def d82_l1 : List DesubTree := d88 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 1 d82_l1 = true := checkDesubChildren_cons_of d88_ok d82_l2_ok
private def d89_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d89_tl_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setS 0 0) 1 F 4 d89_tl = true := rfl
private def d90 : DesubTree := (DG 0 1)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setS 0 0).setP 1 3) d90 = true := rfl
private def d89_l3 : List DesubTree := d90 :: d89_tl
private theorem d89_l3_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setS 0 0) 1 F 3 d89_l3 = true := checkDesubChildren_cons_of d90_ok d89_tl_ok
private def d91 : DesubTree := (DG 0 1)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setS 0 0).setP 1 2) d91 = true := rfl
private def d89_l2 : List DesubTree := d91 :: d89_l3
private theorem d89_l2_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setS 0 0) 1 F 2 d89_l2 = true := checkDesubChildren_cons_of d91_ok d89_l3_ok
private def d92 : DesubTree := (DG 0 1)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setS 0 0).setP 1 1) d92 = true := rfl
private def d89_l1 : List DesubTree := d92 :: d89_l2
private theorem d89_l1_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setS 0 0) 1 F 1 d89_l1 = true := checkDesubChildren_cons_of d92_ok d89_l2_ok
private def d93 : DesubTree := (DG 0 1)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h81_st ((A0.setS 0 0).setP 1 0) d93 = true := rfl
private def d89_l0 : List DesubTree := d93 :: d89_l1
private theorem d89_l0_ok : checkDesubChildren certSigmaS1Tbl h81_st (A0.setS 0 0) 1 F 0 d89_l0 = true := checkDesubChildren_cons_of d93_ok d89_l1_ok
private def d89 : DesubTree := BP 1 d89_l0
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h81_st (A0.setS 0 0) d89 = true := checkDesubTree_branchP_of rfl d89_l0_ok
private def d82_l0 : List DesubTree := d89 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS1Tbl h81_st A0 0 T 0 d82_l0 = true := checkDesubChildren_cons_of d89_ok d82_l1_ok
private def d82 : DesubTree := BS 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h81_st A0 d82 = true := checkDesubTree_branchS_of rfl d82_l0_ok
private def h81 : HereWit := HD d82
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T] h81 = true := checkHereWit_deadDesub_of (st' := h81_st) rfl d82_ok
private def h95_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T]] [T] [])] 7)
private def d96_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 7 d96_tl = true := rfl
private def d97 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 6) d97 = true := rfl
private def d96_l6 : List DesubTree := d97 :: d96_tl
private theorem d96_l6_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 6 d96_l6 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d98 : DesubTree := (DL 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 5) d98 = true := rfl
private def d96_l5 : List DesubTree := d98 :: d96_l6
private theorem d96_l5_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 5 d96_l5 = true := checkDesubChildren_cons_of d98_ok d96_l6_ok
private def d99 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 4) d99 = true := rfl
private def d96_l4 : List DesubTree := d99 :: d96_l5
private theorem d96_l4_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 4 d96_l4 = true := checkDesubChildren_cons_of d99_ok d96_l5_ok
private def d100 : DesubTree := (DL 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 3) d100 = true := rfl
private def d96_l3 : List DesubTree := d100 :: d96_l4
private theorem d96_l3_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 3 d96_l3 = true := checkDesubChildren_cons_of d100_ok d96_l4_ok
private def d101 : DesubTree := (DL 0)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 2) d101 = true := rfl
private def d96_l2 : List DesubTree := d101 :: d96_l3
private theorem d96_l2_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 2 d96_l2 = true := checkDesubChildren_cons_of d101_ok d96_l3_ok
private def d102 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d102_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 1) d102 = true := rfl
private def d96_l1 : List DesubTree := d102 :: d96_l2
private theorem d96_l1_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 1 d96_l1 = true := checkDesubChildren_cons_of d102_ok d96_l2_ok
private def d103_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d103_tl_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setS 0 0) 1 F 4 d103_tl = true := rfl
private def d104 : DesubTree := (DG 0 1)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setS 0 0).setP 1 3) d104 = true := rfl
private def d103_l3 : List DesubTree := d104 :: d103_tl
private theorem d103_l3_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setS 0 0) 1 F 3 d103_l3 = true := checkDesubChildren_cons_of d104_ok d103_tl_ok
private def d105 : DesubTree := (DG 0 1)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setS 0 0).setP 1 2) d105 = true := rfl
private def d103_l2 : List DesubTree := d105 :: d103_l3
private theorem d103_l2_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setS 0 0) 1 F 2 d103_l2 = true := checkDesubChildren_cons_of d105_ok d103_l3_ok
private def d106 : DesubTree := (DG 0 1)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setS 0 0).setP 1 1) d106 = true := rfl
private def d103_l1 : List DesubTree := d106 :: d103_l2
private theorem d103_l1_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setS 0 0) 1 F 1 d103_l1 = true := checkDesubChildren_cons_of d106_ok d103_l2_ok
private def d107 : DesubTree := (DG 0 1)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h95_st ((A0.setS 0 0).setP 1 0) d107 = true := rfl
private def d103_l0 : List DesubTree := d107 :: d103_l1
private theorem d103_l0_ok : checkDesubChildren certSigmaS1Tbl h95_st (A0.setS 0 0) 1 F 0 d103_l0 = true := checkDesubChildren_cons_of d107_ok d103_l1_ok
private def d103 : DesubTree := BP 1 d103_l0
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h95_st (A0.setS 0 0) d103 = true := checkDesubTree_branchP_of rfl d103_l0_ok
private def d96_l0 : List DesubTree := d103 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS1Tbl h95_st A0 0 T 0 d96_l0 = true := checkDesubChildren_cons_of d103_ok d96_l1_ok
private def d96 : DesubTree := BS 0 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h95_st A0 d96 = true := checkDesubTree_branchS_of rfl d96_l0_ok
private def h95 : HereWit := HD d96
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F] h95 = true := checkHereWit_deadDesub_of (st' := h95_st) rfl d96_ok
private def h109_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T]] [T] [])] 7)
private def d110_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 7 d110_tl = true := rfl
private def d111 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 6) d111 = true := rfl
private def d110_l6 : List DesubTree := d111 :: d110_tl
private theorem d110_l6_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 6 d110_l6 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 5) d112 = true := rfl
private def d110_l5 : List DesubTree := d112 :: d110_l6
private theorem d110_l5_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 5 d110_l5 = true := checkDesubChildren_cons_of d112_ok d110_l6_ok
private def d113 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 4) d113 = true := rfl
private def d110_l4 : List DesubTree := d113 :: d110_l5
private theorem d110_l4_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 4 d110_l4 = true := checkDesubChildren_cons_of d113_ok d110_l5_ok
private def d114 : DesubTree := (DL 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 3) d114 = true := rfl
private def d110_l3 : List DesubTree := d114 :: d110_l4
private theorem d110_l3_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 3 d110_l3 = true := checkDesubChildren_cons_of d114_ok d110_l4_ok
private def d115 : DesubTree := (DL 0)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 2) d115 = true := rfl
private def d110_l2 : List DesubTree := d115 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 2 d110_l2 = true := checkDesubChildren_cons_of d115_ok d110_l3_ok
private def d116 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d116_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 1) d116 = true := rfl
private def d110_l1 : List DesubTree := d116 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 1 d110_l1 = true := checkDesubChildren_cons_of d116_ok d110_l2_ok
private def d117_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setS 0 0) 1 F 4 d117_tl = true := rfl
private def d118 : DesubTree := (DG 0 1)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setS 0 0).setP 1 3) d118 = true := rfl
private def d117_l3 : List DesubTree := d118 :: d117_tl
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setS 0 0) 1 F 3 d117_l3 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DG 0 1)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setS 0 0).setP 1 2) d119 = true := rfl
private def d117_l2 : List DesubTree := d119 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setS 0 0) 1 F 2 d117_l2 = true := checkDesubChildren_cons_of d119_ok d117_l3_ok
private def d120 : DesubTree := (DG 0 1)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setS 0 0).setP 1 1) d120 = true := rfl
private def d117_l1 : List DesubTree := d120 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setS 0 0) 1 F 1 d117_l1 = true := checkDesubChildren_cons_of d120_ok d117_l2_ok
private def d121 : DesubTree := (DG 0 1)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h109_st ((A0.setS 0 0).setP 1 0) d121 = true := rfl
private def d117_l0 : List DesubTree := d121 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl h109_st (A0.setS 0 0) 1 F 0 d117_l0 = true := checkDesubChildren_cons_of d121_ok d117_l1_ok
private def d117 : DesubTree := BP 1 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h109_st (A0.setS 0 0) d117 = true := checkDesubTree_branchP_of rfl d117_l0_ok
private def d110_l0 : List DesubTree := d117 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl h109_st A0 0 T 0 d110_l0 = true := checkDesubChildren_cons_of d117_ok d110_l1_ok
private def d110 : DesubTree := BS 0 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h109_st A0 d110 = true := checkDesubTree_branchS_of rfl d110_l0_ok
private def h109 : HereWit := HD d110
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F] h109 = true := checkHereWit_deadDesub_of (st' := h109_st) rfl d110_ok
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,F] t122 = true := rfl
private def h124 : HereWit := (HS (SW 2328 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T] h124 = true := rfl
private def h126_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d127_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d127_tl_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 7 d127_tl = true := rfl
private def d128 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 6) d128 = true := rfl
private def d127_l6 : List DesubTree := d128 :: d127_tl
private theorem d127_l6_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 6 d127_l6 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d129 : DesubTree := (DL 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 5) d129 = true := rfl
private def d127_l5 : List DesubTree := d129 :: d127_l6
private theorem d127_l5_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 5 d127_l5 = true := checkDesubChildren_cons_of d129_ok d127_l6_ok
private def d130 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 4) d130 = true := rfl
private def d127_l4 : List DesubTree := d130 :: d127_l5
private theorem d127_l4_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 4 d127_l4 = true := checkDesubChildren_cons_of d130_ok d127_l5_ok
private def d131 : DesubTree := (DL 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 3) d131 = true := rfl
private def d127_l3 : List DesubTree := d131 :: d127_l4
private theorem d127_l3_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 3 d127_l3 = true := checkDesubChildren_cons_of d131_ok d127_l4_ok
private def d132 : DesubTree := (DL 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 2) d132 = true := rfl
private def d127_l2 : List DesubTree := d132 :: d127_l3
private theorem d127_l2_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 2 d127_l2 = true := checkDesubChildren_cons_of d132_ok d127_l3_ok
private def d133 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 1) d133 = true := rfl
private def d127_l1 : List DesubTree := d133 :: d127_l2
private theorem d127_l1_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 1 d127_l1 = true := checkDesubChildren_cons_of d133_ok d127_l2_ok
private def d134_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d134_tl_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setS 0 0) 1 F 4 d134_tl = true := rfl
private def d135 : DesubTree := (DG 0 1)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setS 0 0).setP 1 3) d135 = true := rfl
private def d134_l3 : List DesubTree := d135 :: d134_tl
private theorem d134_l3_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setS 0 0) 1 F 3 d134_l3 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d136 : DesubTree := (DG 0 1)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setS 0 0).setP 1 2) d136 = true := rfl
private def d134_l2 : List DesubTree := d136 :: d134_l3
private theorem d134_l2_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setS 0 0) 1 F 2 d134_l2 = true := checkDesubChildren_cons_of d136_ok d134_l3_ok
private def d137 : DesubTree := (DG 0 1)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setS 0 0).setP 1 1) d137 = true := rfl
private def d134_l1 : List DesubTree := d137 :: d134_l2
private theorem d134_l1_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setS 0 0) 1 F 1 d134_l1 = true := checkDesubChildren_cons_of d137_ok d134_l2_ok
private def d138 : DesubTree := (DG 0 1)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h126_st ((A0.setS 0 0).setP 1 0) d138 = true := rfl
private def d134_l0 : List DesubTree := d138 :: d134_l1
private theorem d134_l0_ok : checkDesubChildren certSigmaS1Tbl h126_st (A0.setS 0 0) 1 F 0 d134_l0 = true := checkDesubChildren_cons_of d138_ok d134_l1_ok
private def d134 : DesubTree := BP 1 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h126_st (A0.setS 0 0) d134 = true := checkDesubTree_branchP_of rfl d134_l0_ok
private def d127_l0 : List DesubTree := d134 :: d127_l1
private theorem d127_l0_ok : checkDesubChildren certSigmaS1Tbl h126_st A0 0 T 0 d127_l0 = true := checkDesubChildren_cons_of d134_ok d127_l1_ok
private def d127 : DesubTree := BS 0 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h126_st A0 d127 = true := checkDesubTree_branchS_of rfl d127_l0_ok
private def h126 : HereWit := HD d127
private theorem h126_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,F] h126 = true := checkHereWit_deadDesub_of (st' := h126_st) rfl d127_ok
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,F] t139 = true := rfl
private def h141_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d142_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d142_tl_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 7 d142_tl = true := rfl
private def d143 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 6) d143 = true := rfl
private def d142_l6 : List DesubTree := d143 :: d142_tl
private theorem d142_l6_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 6 d142_l6 = true := checkDesubChildren_cons_of d143_ok d142_tl_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 5) d144 = true := rfl
private def d142_l5 : List DesubTree := d144 :: d142_l6
private theorem d142_l5_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 5 d142_l5 = true := checkDesubChildren_cons_of d144_ok d142_l6_ok
private def d145 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 4) d145 = true := rfl
private def d142_l4 : List DesubTree := d145 :: d142_l5
private theorem d142_l4_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 4 d142_l4 = true := checkDesubChildren_cons_of d145_ok d142_l5_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 3) d146 = true := rfl
private def d142_l3 : List DesubTree := d146 :: d142_l4
private theorem d142_l3_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 3 d142_l3 = true := checkDesubChildren_cons_of d146_ok d142_l4_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 2) d147 = true := rfl
private def d142_l2 : List DesubTree := d147 :: d142_l3
private theorem d142_l2_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 2 d142_l2 = true := checkDesubChildren_cons_of d147_ok d142_l3_ok
private def d148 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 1) d148 = true := rfl
private def d142_l1 : List DesubTree := d148 :: d142_l2
private theorem d142_l1_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 1 d142_l1 = true := checkDesubChildren_cons_of d148_ok d142_l2_ok
private def d149_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d149_tl_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setS 0 0) 1 F 4 d149_tl = true := rfl
private def d150 : DesubTree := (DG 0 1)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setS 0 0).setP 1 3) d150 = true := rfl
private def d149_l3 : List DesubTree := d150 :: d149_tl
private theorem d149_l3_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setS 0 0) 1 F 3 d149_l3 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d151 : DesubTree := (DG 0 1)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setS 0 0).setP 1 2) d151 = true := rfl
private def d149_l2 : List DesubTree := d151 :: d149_l3
private theorem d149_l2_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setS 0 0) 1 F 2 d149_l2 = true := checkDesubChildren_cons_of d151_ok d149_l3_ok
private def d152 : DesubTree := (DG 0 1)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setS 0 0).setP 1 1) d152 = true := rfl
private def d149_l1 : List DesubTree := d152 :: d149_l2
private theorem d149_l1_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setS 0 0) 1 F 1 d149_l1 = true := checkDesubChildren_cons_of d152_ok d149_l2_ok
private def d153 : DesubTree := (DG 0 1)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h141_st ((A0.setS 0 0).setP 1 0) d153 = true := rfl
private def d149_l0 : List DesubTree := d153 :: d149_l1
private theorem d149_l0_ok : checkDesubChildren certSigmaS1Tbl h141_st (A0.setS 0 0) 1 F 0 d149_l0 = true := checkDesubChildren_cons_of d153_ok d149_l1_ok
private def d149 : DesubTree := BP 1 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS1Tbl h141_st (A0.setS 0 0) d149 = true := checkDesubTree_branchP_of rfl d149_l0_ok
private def d142_l0 : List DesubTree := d149 :: d142_l1
private theorem d142_l0_ok : checkDesubChildren certSigmaS1Tbl h141_st A0 0 T 0 d142_l0 = true := checkDesubChildren_cons_of d149_ok d142_l1_ok
private def d142 : DesubTree := BS 0 d142_l0
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h141_st A0 d142 = true := checkDesubTree_branchS_of rfl d142_l0_ok
private def h141 : HereWit := HD d142
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,F,T] h141 = true := checkHereWit_deadDesub_of (st' := h141_st) rfl d142_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,F] t154 = true := rfl
private def h156 : HereWit := (DF 2)
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,F,T,T] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,F,T,T,F] h158 = true := rfl
private def h160_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d161_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d161_tl_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 7 d161_tl = true := rfl
private def d162 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 6) d162 = true := rfl
private def d161_l6 : List DesubTree := d162 :: d161_tl
private theorem d161_l6_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 6 d161_l6 = true := checkDesubChildren_cons_of d162_ok d161_tl_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 5) d163 = true := rfl
private def d161_l5 : List DesubTree := d163 :: d161_l6
private theorem d161_l5_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 5 d161_l5 = true := checkDesubChildren_cons_of d163_ok d161_l6_ok
private def d164 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d164_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 4) d164 = true := rfl
private def d161_l4 : List DesubTree := d164 :: d161_l5
private theorem d161_l4_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 4 d161_l4 = true := checkDesubChildren_cons_of d164_ok d161_l5_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 3) d165 = true := rfl
private def d161_l3 : List DesubTree := d165 :: d161_l4
private theorem d161_l3_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 3 d161_l3 = true := checkDesubChildren_cons_of d165_ok d161_l4_ok
private def d166 : DesubTree := (DL 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 2) d166 = true := rfl
private def d161_l2 : List DesubTree := d166 :: d161_l3
private theorem d161_l2_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 2 d161_l2 = true := checkDesubChildren_cons_of d166_ok d161_l3_ok
private def d167 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 1) d167 = true := rfl
private def d161_l1 : List DesubTree := d167 :: d161_l2
private theorem d161_l1_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 1 d161_l1 = true := checkDesubChildren_cons_of d167_ok d161_l2_ok
private def d168_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setS 0 0) 1 F 4 d168_tl = true := rfl
private def d169 : DesubTree := (DG 0 1)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setS 0 0).setP 1 3) d169 = true := rfl
private def d168_l3 : List DesubTree := d169 :: d168_tl
private theorem d168_l3_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setS 0 0) 1 F 3 d168_l3 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d170 : DesubTree := (DG 0 1)
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setS 0 0).setP 1 2) d170 = true := rfl
private def d168_l2 : List DesubTree := d170 :: d168_l3
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setS 0 0) 1 F 2 d168_l2 = true := checkDesubChildren_cons_of d170_ok d168_l3_ok
private def d171 : DesubTree := (DG 0 1)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setS 0 0).setP 1 1) d171 = true := rfl
private def d168_l1 : List DesubTree := d171 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setS 0 0) 1 F 1 d168_l1 = true := checkDesubChildren_cons_of d171_ok d168_l2_ok
private def d172 : DesubTree := (DG 0 1)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h160_st ((A0.setS 0 0).setP 1 0) d172 = true := rfl
private def d168_l0 : List DesubTree := d172 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl h160_st (A0.setS 0 0) 1 F 0 d168_l0 = true := checkDesubChildren_cons_of d172_ok d168_l1_ok
private def d168 : DesubTree := BP 1 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h160_st (A0.setS 0 0) d168 = true := checkDesubTree_branchP_of rfl d168_l0_ok
private def d161_l0 : List DesubTree := d168 :: d161_l1
private theorem d161_l0_ok : checkDesubChildren certSigmaS1Tbl h160_st A0 0 T 0 d161_l0 = true := checkDesubChildren_cons_of d168_ok d161_l1_ok
private def d161 : DesubTree := BS 0 d161_l0
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h160_st A0 d161 = true := checkDesubTree_branchS_of rfl d161_l0_ok
private def h160 : HereWit := HD d161
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,F,T,T,F,F] h160 = true := checkHereWit_deadDesub_of (st' := h160_st) rfl d161_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t173 = true := rfl
private def t174 : ShortTree := (SL (HS (SW 2329 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t174 = true := rfl
private def t159 : ShortTree := SN (some h160) t173 t174
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,F,F] t159 = true := checkShortTree_node_of h160_ok t173_ok t174_ok
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,F,T] t175 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t175
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t175_ok
private def t176 : ShortTree := PF
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T,T] t176 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t176
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t176_ok
private def t140 : ShortTree := SN (some h141) t154 t155
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F,T] t140 = true := checkShortTree_node_of h141_ok t154_ok t155_ok
private def t125 : ShortTree := SN (some h126) t139 t140
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,F] t125 = true := checkShortTree_node_of h126_ok t139_ok t140_ok
private def h178 : HereWit := (DF 2)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T] h178 = true := rfl
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T,F] h180 = true := rfl
private def h182_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d183_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d183_tl_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 7 d183_tl = true := rfl
private def d184 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 6) d184 = true := rfl
private def d183_l6 : List DesubTree := d184 :: d183_tl
private theorem d183_l6_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 6 d183_l6 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 5) d185 = true := rfl
private def d183_l5 : List DesubTree := d185 :: d183_l6
private theorem d183_l5_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 5 d183_l5 = true := checkDesubChildren_cons_of d185_ok d183_l6_ok
private def d186 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 4) d186 = true := rfl
private def d183_l4 : List DesubTree := d186 :: d183_l5
private theorem d183_l4_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 4 d183_l4 = true := checkDesubChildren_cons_of d186_ok d183_l5_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 3) d187 = true := rfl
private def d183_l3 : List DesubTree := d187 :: d183_l4
private theorem d183_l3_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 3 d183_l3 = true := checkDesubChildren_cons_of d187_ok d183_l4_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 2) d188 = true := rfl
private def d183_l2 : List DesubTree := d188 :: d183_l3
private theorem d183_l2_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 2 d183_l2 = true := checkDesubChildren_cons_of d188_ok d183_l3_ok
private def d189 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 1) d189 = true := rfl
private def d183_l1 : List DesubTree := d189 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 1 d183_l1 = true := checkDesubChildren_cons_of d189_ok d183_l2_ok
private def d190_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d190_tl_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setS 0 0) 1 F 4 d190_tl = true := rfl
private def d191 : DesubTree := (DG 0 1)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setS 0 0).setP 1 3) d191 = true := rfl
private def d190_l3 : List DesubTree := d191 :: d190_tl
private theorem d190_l3_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setS 0 0) 1 F 3 d190_l3 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d192 : DesubTree := (DG 0 1)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setS 0 0).setP 1 2) d192 = true := rfl
private def d190_l2 : List DesubTree := d192 :: d190_l3
private theorem d190_l2_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setS 0 0) 1 F 2 d190_l2 = true := checkDesubChildren_cons_of d192_ok d190_l3_ok
private def d193 : DesubTree := (DG 0 1)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setS 0 0).setP 1 1) d193 = true := rfl
private def d190_l1 : List DesubTree := d193 :: d190_l2
private theorem d190_l1_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setS 0 0) 1 F 1 d190_l1 = true := checkDesubChildren_cons_of d193_ok d190_l2_ok
private def d194 : DesubTree := (DG 0 1)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h182_st ((A0.setS 0 0).setP 1 0) d194 = true := rfl
private def d190_l0 : List DesubTree := d194 :: d190_l1
private theorem d190_l0_ok : checkDesubChildren certSigmaS1Tbl h182_st (A0.setS 0 0) 1 F 0 d190_l0 = true := checkDesubChildren_cons_of d194_ok d190_l1_ok
private def d190 : DesubTree := BP 1 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h182_st (A0.setS 0 0) d190 = true := checkDesubTree_branchP_of rfl d190_l0_ok
private def d183_l0 : List DesubTree := d190 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS1Tbl h182_st A0 0 T 0 d183_l0 = true := checkDesubChildren_cons_of d190_ok d183_l1_ok
private def d183 : DesubTree := BS 0 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS1Tbl h182_st A0 d183 = true := checkDesubTree_branchS_of rfl d183_l0_ok
private def h182 : HereWit := HD d183
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T,F,F] h182 = true := checkHereWit_deadDesub_of (st' := h182_st) rfl d183_ok
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,F] t195 = true := rfl
private def h197 : HereWit := (DF 2)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T,F,F,T] h197 = true := rfl
private def h199 : HereWit := (DF 2)
private theorem h199_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T,F,F,T,F] h199 = true := rfl
private def h201_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d202_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 7 d202_tl = true := rfl
private def d203 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 6) d203 = true := rfl
private def d202_l6 : List DesubTree := d203 :: d202_tl
private theorem d202_l6_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 6 d202_l6 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d204 : DesubTree := (DL 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 5) d204 = true := rfl
private def d202_l5 : List DesubTree := d204 :: d202_l6
private theorem d202_l5_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 5 d202_l5 = true := checkDesubChildren_cons_of d204_ok d202_l6_ok
private def d205 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 4) d205 = true := rfl
private def d202_l4 : List DesubTree := d205 :: d202_l5
private theorem d202_l4_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 4 d202_l4 = true := checkDesubChildren_cons_of d205_ok d202_l5_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 3) d206 = true := rfl
private def d202_l3 : List DesubTree := d206 :: d202_l4
private theorem d202_l3_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 3 d202_l3 = true := checkDesubChildren_cons_of d206_ok d202_l4_ok
private def d207 : DesubTree := (DL 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 2) d207 = true := rfl
private def d202_l2 : List DesubTree := d207 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 2 d202_l2 = true := checkDesubChildren_cons_of d207_ok d202_l3_ok
private def d208 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 1) d208 = true := rfl
private def d202_l1 : List DesubTree := d208 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 1 d202_l1 = true := checkDesubChildren_cons_of d208_ok d202_l2_ok
private def d209_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d209_tl_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setS 0 0) 1 F 4 d209_tl = true := rfl
private def d210 : DesubTree := (DG 0 1)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setS 0 0).setP 1 3) d210 = true := rfl
private def d209_l3 : List DesubTree := d210 :: d209_tl
private theorem d209_l3_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setS 0 0) 1 F 3 d209_l3 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d211 : DesubTree := (DG 0 1)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setS 0 0).setP 1 2) d211 = true := rfl
private def d209_l2 : List DesubTree := d211 :: d209_l3
private theorem d209_l2_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setS 0 0) 1 F 2 d209_l2 = true := checkDesubChildren_cons_of d211_ok d209_l3_ok
private def d212 : DesubTree := (DG 0 1)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setS 0 0).setP 1 1) d212 = true := rfl
private def d209_l1 : List DesubTree := d212 :: d209_l2
private theorem d209_l1_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setS 0 0) 1 F 1 d209_l1 = true := checkDesubChildren_cons_of d212_ok d209_l2_ok
private def d213 : DesubTree := (DG 0 1)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h201_st ((A0.setS 0 0).setP 1 0) d213 = true := rfl
private def d209_l0 : List DesubTree := d213 :: d209_l1
private theorem d209_l0_ok : checkDesubChildren certSigmaS1Tbl h201_st (A0.setS 0 0) 1 F 0 d209_l0 = true := checkDesubChildren_cons_of d213_ok d209_l1_ok
private def d209 : DesubTree := BP 1 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h201_st (A0.setS 0 0) d209 = true := checkDesubTree_branchP_of rfl d209_l0_ok
private def d202_l0 : List DesubTree := d209 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl h201_st A0 0 T 0 d202_l0 = true := checkDesubChildren_cons_of d209_ok d202_l1_ok
private def d202 : DesubTree := BS 0 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h201_st A0 d202 = true := checkDesubTree_branchS_of rfl d202_l0_ok
private def h201 : HereWit := HD d202
private theorem h201_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,F,T,T,F,F,T,F,F] h201 = true := checkHereWit_deadDesub_of (st' := h201_st) rfl d202_ok
private def t200 : ShortTree := SL h201
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t200 = true := checkShortTree_leaf_of rfl h201_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t214 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t214
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,T,F] t198 = true := checkShortTree_node_of h199_ok t200_ok t214_ok
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,T,T] t215 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t215
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t215_ok
private def t181 : ShortTree := SN (some h182) t195 t196
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,F] t181 = true := checkShortTree_node_of h182_ok t195_ok t196_ok
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F,T] t216 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t216
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t216_ok
private def t217 : ShortTree := PF
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T,T] t217 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t217
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t217_ok
private def t123 : ShortTree := SN (some h124) t125 t177
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t177_ok
private def t108 : ShortTree := SN (some h109) t122 t123
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,F] t108 = true := checkShortTree_node_of h109_ok t122_ok t123_ok
private def h219 : HereWit := (HS (SW 2330 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h219_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T] h219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,F] t220 = true := rfl
private def h222 : HereWit := (DF 2)
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T,T] h222 = true := rfl
private def h224 : HereWit := (DF 2)
private theorem h224_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T,T,F] h224 = true := rfl
private def h226_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d227_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d227_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 7 d227_tl = true := rfl
private def d228 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 6) d228 = true := rfl
private def d227_l6 : List DesubTree := d228 :: d227_tl
private theorem d227_l6_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 6 d227_l6 = true := checkDesubChildren_cons_of d228_ok d227_tl_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 5) d229 = true := rfl
private def d227_l5 : List DesubTree := d229 :: d227_l6
private theorem d227_l5_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 5 d227_l5 = true := checkDesubChildren_cons_of d229_ok d227_l6_ok
private def d230 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 4) d230 = true := rfl
private def d227_l4 : List DesubTree := d230 :: d227_l5
private theorem d227_l4_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 4 d227_l4 = true := checkDesubChildren_cons_of d230_ok d227_l5_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 3) d231 = true := rfl
private def d227_l3 : List DesubTree := d231 :: d227_l4
private theorem d227_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 3 d227_l3 = true := checkDesubChildren_cons_of d231_ok d227_l4_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 2) d232 = true := rfl
private def d227_l2 : List DesubTree := d232 :: d227_l3
private theorem d227_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 2 d227_l2 = true := checkDesubChildren_cons_of d232_ok d227_l3_ok
private def d233 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 1) d233 = true := rfl
private def d227_l1 : List DesubTree := d233 :: d227_l2
private theorem d227_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 1 d227_l1 = true := checkDesubChildren_cons_of d233_ok d227_l2_ok
private def d234_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d234_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setS 0 0) 1 F 4 d234_tl = true := rfl
private def d235 : DesubTree := (DG 0 1)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setS 0 0).setP 1 3) d235 = true := rfl
private def d234_l3 : List DesubTree := d235 :: d234_tl
private theorem d234_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setS 0 0) 1 F 3 d234_l3 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d236 : DesubTree := (DG 0 1)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setS 0 0).setP 1 2) d236 = true := rfl
private def d234_l2 : List DesubTree := d236 :: d234_l3
private theorem d234_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setS 0 0) 1 F 2 d234_l2 = true := checkDesubChildren_cons_of d236_ok d234_l3_ok
private def d237 : DesubTree := (DG 0 1)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setS 0 0).setP 1 1) d237 = true := rfl
private def d234_l1 : List DesubTree := d237 :: d234_l2
private theorem d234_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setS 0 0) 1 F 1 d234_l1 = true := checkDesubChildren_cons_of d237_ok d234_l2_ok
private def d238 : DesubTree := (DG 0 1)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setS 0 0).setP 1 0) d238 = true := rfl
private def d234_l0 : List DesubTree := d238 :: d234_l1
private theorem d234_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setS 0 0) 1 F 0 d234_l0 = true := checkDesubChildren_cons_of d238_ok d234_l1_ok
private def d234 : DesubTree := BP 1 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setS 0 0) d234 = true := checkDesubTree_branchP_of rfl d234_l0_ok
private def d227_l0 : List DesubTree := d234 :: d227_l1
private theorem d227_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 T 0 d227_l0 = true := checkDesubChildren_cons_of d234_ok d227_l1_ok
private def d227 : DesubTree := BS 0 d227_l0
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h226_st A0 d227 = true := checkDesubTree_branchS_of rfl d227_l0_ok
private def h226 : HereWit := HD d227
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T,T,F,F] h226 = true := checkHereWit_deadDesub_of (st' := h226_st) rfl d227_ok
private def t239 : ShortTree := PF
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,F] t239 = true := rfl
private def h241_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d242_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 7 d242_tl = true := rfl
private def d243 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 6) d243 = true := rfl
private def d242_l6 : List DesubTree := d243 :: d242_tl
private theorem d242_l6_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 6 d242_l6 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 5) d244 = true := rfl
private def d242_l5 : List DesubTree := d244 :: d242_l6
private theorem d242_l5_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 5 d242_l5 = true := checkDesubChildren_cons_of d244_ok d242_l6_ok
private def d245 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 4) d245 = true := rfl
private def d242_l4 : List DesubTree := d245 :: d242_l5
private theorem d242_l4_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 4 d242_l4 = true := checkDesubChildren_cons_of d245_ok d242_l5_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 3) d246 = true := rfl
private def d242_l3 : List DesubTree := d246 :: d242_l4
private theorem d242_l3_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 3 d242_l3 = true := checkDesubChildren_cons_of d246_ok d242_l4_ok
private def d247 : DesubTree := (DL 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 2) d247 = true := rfl
private def d242_l2 : List DesubTree := d247 :: d242_l3
private theorem d242_l2_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 2 d242_l2 = true := checkDesubChildren_cons_of d247_ok d242_l3_ok
private def d248 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 1) d248 = true := rfl
private def d242_l1 : List DesubTree := d248 :: d242_l2
private theorem d242_l1_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 1 d242_l1 = true := checkDesubChildren_cons_of d248_ok d242_l2_ok
private def d249_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d249_tl_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setS 0 0) 1 F 4 d249_tl = true := rfl
private def d250 : DesubTree := (DG 0 1)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setS 0 0).setP 1 3) d250 = true := rfl
private def d249_l3 : List DesubTree := d250 :: d249_tl
private theorem d249_l3_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setS 0 0) 1 F 3 d249_l3 = true := checkDesubChildren_cons_of d250_ok d249_tl_ok
private def d251 : DesubTree := (DG 0 1)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setS 0 0).setP 1 2) d251 = true := rfl
private def d249_l2 : List DesubTree := d251 :: d249_l3
private theorem d249_l2_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setS 0 0) 1 F 2 d249_l2 = true := checkDesubChildren_cons_of d251_ok d249_l3_ok
private def d252 : DesubTree := (DG 0 1)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setS 0 0).setP 1 1) d252 = true := rfl
private def d249_l1 : List DesubTree := d252 :: d249_l2
private theorem d249_l1_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setS 0 0) 1 F 1 d249_l1 = true := checkDesubChildren_cons_of d252_ok d249_l2_ok
private def d253 : DesubTree := (DG 0 1)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h241_st ((A0.setS 0 0).setP 1 0) d253 = true := rfl
private def d249_l0 : List DesubTree := d253 :: d249_l1
private theorem d249_l0_ok : checkDesubChildren certSigmaS1Tbl h241_st (A0.setS 0 0) 1 F 0 d249_l0 = true := checkDesubChildren_cons_of d253_ok d249_l1_ok
private def d249 : DesubTree := BP 1 d249_l0
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 0) d249 = true := checkDesubTree_branchP_of rfl d249_l0_ok
private def d242_l0 : List DesubTree := d249 :: d242_l1
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 0 d242_l0 = true := checkDesubChildren_cons_of d249_ok d242_l1_ok
private def d242 : DesubTree := BS 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h241_st A0 d242 = true := checkDesubTree_branchS_of rfl d242_l0_ok
private def h241 : HereWit := HD d242
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T,T,F,F,T] h241 = true := checkHereWit_deadDesub_of (st' := h241_st) rfl d242_ok
private def h255_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d256_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d256_tl_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 7 d256_tl = true := rfl
private def d257 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 6) d257 = true := rfl
private def d256_l6 : List DesubTree := d257 :: d256_tl
private theorem d256_l6_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 6 d256_l6 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 5) d258 = true := rfl
private def d256_l5 : List DesubTree := d258 :: d256_l6
private theorem d256_l5_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 5 d256_l5 = true := checkDesubChildren_cons_of d258_ok d256_l6_ok
private def d259 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 4) d259 = true := rfl
private def d256_l4 : List DesubTree := d259 :: d256_l5
private theorem d256_l4_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 4 d256_l4 = true := checkDesubChildren_cons_of d259_ok d256_l5_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 3) d260 = true := rfl
private def d256_l3 : List DesubTree := d260 :: d256_l4
private theorem d256_l3_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 3 d256_l3 = true := checkDesubChildren_cons_of d260_ok d256_l4_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 2) d261 = true := rfl
private def d256_l2 : List DesubTree := d261 :: d256_l3
private theorem d256_l2_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 2 d256_l2 = true := checkDesubChildren_cons_of d261_ok d256_l3_ok
private def d262 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 1) d262 = true := rfl
private def d256_l1 : List DesubTree := d262 :: d256_l2
private theorem d256_l1_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 1 d256_l1 = true := checkDesubChildren_cons_of d262_ok d256_l2_ok
private def d263_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d263_tl_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setS 0 0) 1 F 4 d263_tl = true := rfl
private def d264 : DesubTree := (DG 0 1)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setS 0 0).setP 1 3) d264 = true := rfl
private def d263_l3 : List DesubTree := d264 :: d263_tl
private theorem d263_l3_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setS 0 0) 1 F 3 d263_l3 = true := checkDesubChildren_cons_of d264_ok d263_tl_ok
private def d265 : DesubTree := (DG 0 1)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setS 0 0).setP 1 2) d265 = true := rfl
private def d263_l2 : List DesubTree := d265 :: d263_l3
private theorem d263_l2_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setS 0 0) 1 F 2 d263_l2 = true := checkDesubChildren_cons_of d265_ok d263_l3_ok
private def d266 : DesubTree := (DG 0 1)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setS 0 0).setP 1 1) d266 = true := rfl
private def d263_l1 : List DesubTree := d266 :: d263_l2
private theorem d263_l1_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setS 0 0) 1 F 1 d263_l1 = true := checkDesubChildren_cons_of d266_ok d263_l2_ok
private def d267 : DesubTree := (DG 0 1)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h255_st ((A0.setS 0 0).setP 1 0) d267 = true := rfl
private def d263_l0 : List DesubTree := d267 :: d263_l1
private theorem d263_l0_ok : checkDesubChildren certSigmaS1Tbl h255_st (A0.setS 0 0) 1 F 0 d263_l0 = true := checkDesubChildren_cons_of d267_ok d263_l1_ok
private def d263 : DesubTree := BP 1 d263_l0
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h255_st (A0.setS 0 0) d263 = true := checkDesubTree_branchP_of rfl d263_l0_ok
private def d256_l0 : List DesubTree := d263 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS1Tbl h255_st A0 0 T 0 d256_l0 = true := checkDesubChildren_cons_of d263_ok d256_l1_ok
private def d256 : DesubTree := BS 0 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h255_st A0 d256 = true := checkDesubTree_branchS_of rfl d256_l0_ok
private def h255 : HereWit := HD d256
private theorem h255_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,F,T,T,F,F,T,F] h255 = true := checkHereWit_deadDesub_of (st' := h255_st) rfl d256_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,T,F,F] t268 = true := rfl
private def t269 : ShortTree := (SN (some (HS (SW 2331 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SL (DF 2)))
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,T,F,T] t269 = true := rfl
private def t254 : ShortTree := SN (some h255) t268 t269
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,T,F] t254 = true := checkShortTree_node_of h255_ok t268_ok t269_ok
private def t270 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2332 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,T,T] t270 = true := rfl
private def t240 : ShortTree := SN (some h241) t254 t270
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F,T] t240 = true := checkShortTree_node_of h241_ok t254_ok t270_ok
private def t225 : ShortTree := SN (some h226) t239 t240
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,F] t225 = true := checkShortTree_node_of h226_ok t239_ok t240_ok
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F,T] t271 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t271
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t271_ok
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T,T] t272 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t272
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t272_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F,T] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t94 : ShortTree := SN (some h95) t108 t218
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,F] t94 = true := checkShortTree_node_of h95_ok t108_ok t218_ok
private def h274 : HereWit := (DF 2)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T] h274 = true := rfl
private def h276 : HereWit := (DF 2)
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F] h276 = true := rfl
private def h278 : HereWit := (HS (SW 2333 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,F] t279 = true := rfl
private def h281 : HereWit := (DF 2)
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F,T] h281 = true := rfl
private def h283 : HereWit := (DF 2)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F,T,F] h283 = true := rfl
private def h285_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d286_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 7 d286_tl = true := rfl
private def d287 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 6) d287 = true := rfl
private def d286_l6 : List DesubTree := d287 :: d286_tl
private theorem d286_l6_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 6 d286_l6 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d288 : DesubTree := (DL 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 5) d288 = true := rfl
private def d286_l5 : List DesubTree := d288 :: d286_l6
private theorem d286_l5_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 5 d286_l5 = true := checkDesubChildren_cons_of d288_ok d286_l6_ok
private def d289 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 4) d289 = true := rfl
private def d286_l4 : List DesubTree := d289 :: d286_l5
private theorem d286_l4_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 4 d286_l4 = true := checkDesubChildren_cons_of d289_ok d286_l5_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 3) d290 = true := rfl
private def d286_l3 : List DesubTree := d290 :: d286_l4
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 3 d286_l3 = true := checkDesubChildren_cons_of d290_ok d286_l4_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 2) d291 = true := rfl
private def d286_l2 : List DesubTree := d291 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 2 d286_l2 = true := checkDesubChildren_cons_of d291_ok d286_l3_ok
private def d292 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 1) d292 = true := rfl
private def d286_l1 : List DesubTree := d292 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 1 d286_l1 = true := checkDesubChildren_cons_of d292_ok d286_l2_ok
private def d293_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d293_tl_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setS 0 0) 1 F 4 d293_tl = true := rfl
private def d294 : DesubTree := (DG 0 1)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setS 0 0).setP 1 3) d294 = true := rfl
private def d293_l3 : List DesubTree := d294 :: d293_tl
private theorem d293_l3_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setS 0 0) 1 F 3 d293_l3 = true := checkDesubChildren_cons_of d294_ok d293_tl_ok
private def d295 : DesubTree := (DG 0 1)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setS 0 0).setP 1 2) d295 = true := rfl
private def d293_l2 : List DesubTree := d295 :: d293_l3
private theorem d293_l2_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setS 0 0) 1 F 2 d293_l2 = true := checkDesubChildren_cons_of d295_ok d293_l3_ok
private def d296 : DesubTree := (DG 0 1)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setS 0 0).setP 1 1) d296 = true := rfl
private def d293_l1 : List DesubTree := d296 :: d293_l2
private theorem d293_l1_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setS 0 0) 1 F 1 d293_l1 = true := checkDesubChildren_cons_of d296_ok d293_l2_ok
private def d297 : DesubTree := (DG 0 1)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h285_st ((A0.setS 0 0).setP 1 0) d297 = true := rfl
private def d293_l0 : List DesubTree := d297 :: d293_l1
private theorem d293_l0_ok : checkDesubChildren certSigmaS1Tbl h285_st (A0.setS 0 0) 1 F 0 d293_l0 = true := checkDesubChildren_cons_of d297_ok d293_l1_ok
private def d293 : DesubTree := BP 1 d293_l0
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h285_st (A0.setS 0 0) d293 = true := checkDesubTree_branchP_of rfl d293_l0_ok
private def d286_l0 : List DesubTree := d293 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl h285_st A0 0 T 0 d286_l0 = true := checkDesubChildren_cons_of d293_ok d286_l1_ok
private def d286 : DesubTree := BS 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h285_st A0 d286 = true := checkDesubTree_branchS_of rfl d286_l0_ok
private def h285 : HereWit := HD d286
private theorem h285_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F,T,F,F] h285 = true := checkHereWit_deadDesub_of (st' := h285_st) rfl d286_ok
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,F] t298 = true := rfl
private def h300_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d301_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d301_tl_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 7 d301_tl = true := rfl
private def d302 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 6) d302 = true := rfl
private def d301_l6 : List DesubTree := d302 :: d301_tl
private theorem d301_l6_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 6 d301_l6 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (DL 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 5) d303 = true := rfl
private def d301_l5 : List DesubTree := d303 :: d301_l6
private theorem d301_l5_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 5 d301_l5 = true := checkDesubChildren_cons_of d303_ok d301_l6_ok
private def d304 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 4) d304 = true := rfl
private def d301_l4 : List DesubTree := d304 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 4 d301_l4 = true := checkDesubChildren_cons_of d304_ok d301_l5_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 3) d305 = true := rfl
private def d301_l3 : List DesubTree := d305 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 3 d301_l3 = true := checkDesubChildren_cons_of d305_ok d301_l4_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 2) d306 = true := rfl
private def d301_l2 : List DesubTree := d306 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 2 d301_l2 = true := checkDesubChildren_cons_of d306_ok d301_l3_ok
private def d307 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 1) d307 = true := rfl
private def d301_l1 : List DesubTree := d307 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 1 d301_l1 = true := checkDesubChildren_cons_of d307_ok d301_l2_ok
private def d308_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d308_tl_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setS 0 0) 1 F 4 d308_tl = true := rfl
private def d309 : DesubTree := (DG 0 1)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setS 0 0).setP 1 3) d309 = true := rfl
private def d308_l3 : List DesubTree := d309 :: d308_tl
private theorem d308_l3_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setS 0 0) 1 F 3 d308_l3 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d310 : DesubTree := (DG 0 1)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setS 0 0).setP 1 2) d310 = true := rfl
private def d308_l2 : List DesubTree := d310 :: d308_l3
private theorem d308_l2_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setS 0 0) 1 F 2 d308_l2 = true := checkDesubChildren_cons_of d310_ok d308_l3_ok
private def d311 : DesubTree := (DG 0 1)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setS 0 0).setP 1 1) d311 = true := rfl
private def d308_l1 : List DesubTree := d311 :: d308_l2
private theorem d308_l1_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setS 0 0) 1 F 1 d308_l1 = true := checkDesubChildren_cons_of d311_ok d308_l2_ok
private def d312 : DesubTree := (DG 0 1)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h300_st ((A0.setS 0 0).setP 1 0) d312 = true := rfl
private def d308_l0 : List DesubTree := d312 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS1Tbl h300_st (A0.setS 0 0) 1 F 0 d308_l0 = true := checkDesubChildren_cons_of d312_ok d308_l1_ok
private def d308 : DesubTree := BP 1 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 0) d308 = true := checkDesubTree_branchP_of rfl d308_l0_ok
private def d301_l0 : List DesubTree := d308 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 0 d301_l0 = true := checkDesubChildren_cons_of d308_ok d301_l1_ok
private def d301 : DesubTree := BS 0 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h300_st A0 d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def h300 : HereWit := HD d301
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F,T,F,F,T] h300 = true := checkHereWit_deadDesub_of (st' := h300_st) rfl d301_ok
private def h314_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d315_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 7 d315_tl = true := rfl
private def d316 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 6) d316 = true := rfl
private def d315_l6 : List DesubTree := d316 :: d315_tl
private theorem d315_l6_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 6 d315_l6 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 5) d317 = true := rfl
private def d315_l5 : List DesubTree := d317 :: d315_l6
private theorem d315_l5_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 5 d315_l5 = true := checkDesubChildren_cons_of d317_ok d315_l6_ok
private def d318 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 4) d318 = true := rfl
private def d315_l4 : List DesubTree := d318 :: d315_l5
private theorem d315_l4_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 4 d315_l4 = true := checkDesubChildren_cons_of d318_ok d315_l5_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 3) d319 = true := rfl
private def d315_l3 : List DesubTree := d319 :: d315_l4
private theorem d315_l3_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 3 d315_l3 = true := checkDesubChildren_cons_of d319_ok d315_l4_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 2) d320 = true := rfl
private def d315_l2 : List DesubTree := d320 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 2 d315_l2 = true := checkDesubChildren_cons_of d320_ok d315_l3_ok
private def d321 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 1) d321 = true := rfl
private def d315_l1 : List DesubTree := d321 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 1 d315_l1 = true := checkDesubChildren_cons_of d321_ok d315_l2_ok
private def d322_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d322_tl_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setS 0 0) 1 F 4 d322_tl = true := rfl
private def d323 : DesubTree := (DG 0 1)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setS 0 0).setP 1 3) d323 = true := rfl
private def d322_l3 : List DesubTree := d323 :: d322_tl
private theorem d322_l3_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setS 0 0) 1 F 3 d322_l3 = true := checkDesubChildren_cons_of d323_ok d322_tl_ok
private def d324 : DesubTree := (DG 0 1)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setS 0 0).setP 1 2) d324 = true := rfl
private def d322_l2 : List DesubTree := d324 :: d322_l3
private theorem d322_l2_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setS 0 0) 1 F 2 d322_l2 = true := checkDesubChildren_cons_of d324_ok d322_l3_ok
private def d325 : DesubTree := (DG 0 1)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setS 0 0).setP 1 1) d325 = true := rfl
private def d322_l1 : List DesubTree := d325 :: d322_l2
private theorem d322_l1_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setS 0 0) 1 F 1 d322_l1 = true := checkDesubChildren_cons_of d325_ok d322_l2_ok
private def d326 : DesubTree := (DG 0 1)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl h314_st ((A0.setS 0 0).setP 1 0) d326 = true := rfl
private def d322_l0 : List DesubTree := d326 :: d322_l1
private theorem d322_l0_ok : checkDesubChildren certSigmaS1Tbl h314_st (A0.setS 0 0) 1 F 0 d322_l0 = true := checkDesubChildren_cons_of d326_ok d322_l1_ok
private def d322 : DesubTree := BP 1 d322_l0
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h314_st (A0.setS 0 0) d322 = true := checkDesubTree_branchP_of rfl d322_l0_ok
private def d315_l0 : List DesubTree := d322 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl h314_st A0 0 T 0 d315_l0 = true := checkDesubChildren_cons_of d322_ok d315_l1_ok
private def d315 : DesubTree := BS 0 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h314_st A0 d315 = true := checkDesubTree_branchS_of rfl d315_l0_ok
private def h314 : HereWit := HD d315
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,F,T,T,F,F,T,F,F,T,F] h314 = true := checkHereWit_deadDesub_of (st' := h314_st) rfl d315_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,T,F,F] t327 = true := rfl
private def t328 : ShortTree := (SL (HS (SW 2334 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,T,F,T] t328 = true := rfl
private def t313 : ShortTree := SN (some h314) t327 t328
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,T,F] t313 = true := checkShortTree_node_of h314_ok t327_ok t328_ok
private def t329 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,T,T] t329 = true := rfl
private def t299 : ShortTree := SN (some h300) t313 t329
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F,T] t299 = true := checkShortTree_node_of h300_ok t313_ok t329_ok
private def t284 : ShortTree := SN (some h285) t298 t299
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,F] t284 = true := checkShortTree_node_of h285_ok t298_ok t299_ok
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F,T] t330 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t330
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t330_ok
private def t331 : ShortTree := PF
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T,T] t331 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t331
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t331_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F,T] t332 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t332
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t332_ok
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T,T] t333 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t333
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t333_ok
private def t80 : ShortTree := SN (some h81) t94 t273
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F,T] t80 = true := checkShortTree_node_of h81_ok t94_ok t273_ok
private def t65 : ShortTree := SN (some h66) t79 t80
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,F] t65 = true := checkShortTree_node_of h66_ok t79_ok t80_ok
private def h335_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T]] [T] [])] 7)
private def d336_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d336_tl_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 7 d336_tl = true := rfl
private def d337 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 6) d337 = true := rfl
private def d336_l6 : List DesubTree := d337 :: d336_tl
private theorem d336_l6_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 6 d336_l6 = true := checkDesubChildren_cons_of d337_ok d336_tl_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 5) d338 = true := rfl
private def d336_l5 : List DesubTree := d338 :: d336_l6
private theorem d336_l5_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 5 d336_l5 = true := checkDesubChildren_cons_of d338_ok d336_l6_ok
private def d339 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 4) d339 = true := rfl
private def d336_l4 : List DesubTree := d339 :: d336_l5
private theorem d336_l4_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 4 d336_l4 = true := checkDesubChildren_cons_of d339_ok d336_l5_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 3) d340 = true := rfl
private def d336_l3 : List DesubTree := d340 :: d336_l4
private theorem d336_l3_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 3 d336_l3 = true := checkDesubChildren_cons_of d340_ok d336_l4_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 2) d341 = true := rfl
private def d336_l2 : List DesubTree := d341 :: d336_l3
private theorem d336_l2_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 2 d336_l2 = true := checkDesubChildren_cons_of d341_ok d336_l3_ok
private def d342 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 1) d342 = true := rfl
private def d336_l1 : List DesubTree := d342 :: d336_l2
private theorem d336_l1_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 1 d336_l1 = true := checkDesubChildren_cons_of d342_ok d336_l2_ok
private def d343_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d343_tl_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setS 0 0) 1 F 4 d343_tl = true := rfl
private def d344 : DesubTree := (DG 0 1)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setS 0 0).setP 1 3) d344 = true := rfl
private def d343_l3 : List DesubTree := d344 :: d343_tl
private theorem d343_l3_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setS 0 0) 1 F 3 d343_l3 = true := checkDesubChildren_cons_of d344_ok d343_tl_ok
private def d345 : DesubTree := (DG 0 1)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setS 0 0).setP 1 2) d345 = true := rfl
private def d343_l2 : List DesubTree := d345 :: d343_l3
private theorem d343_l2_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setS 0 0) 1 F 2 d343_l2 = true := checkDesubChildren_cons_of d345_ok d343_l3_ok
private def d346 : DesubTree := (DG 0 1)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setS 0 0).setP 1 1) d346 = true := rfl
private def d343_l1 : List DesubTree := d346 :: d343_l2
private theorem d343_l1_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setS 0 0) 1 F 1 d343_l1 = true := checkDesubChildren_cons_of d346_ok d343_l2_ok
private def d347 : DesubTree := (DG 0 1)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl h335_st ((A0.setS 0 0).setP 1 0) d347 = true := rfl
private def d343_l0 : List DesubTree := d347 :: d343_l1
private theorem d343_l0_ok : checkDesubChildren certSigmaS1Tbl h335_st (A0.setS 0 0) 1 F 0 d343_l0 = true := checkDesubChildren_cons_of d347_ok d343_l1_ok
private def d343 : DesubTree := BP 1 d343_l0
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h335_st (A0.setS 0 0) d343 = true := checkDesubTree_branchP_of rfl d343_l0_ok
private def d336_l0 : List DesubTree := d343 :: d336_l1
private theorem d336_l0_ok : checkDesubChildren certSigmaS1Tbl h335_st A0 0 T 0 d336_l0 = true := checkDesubChildren_cons_of d343_ok d336_l1_ok
private def d336 : DesubTree := BS 0 d336_l0
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h335_st A0 d336 = true := checkDesubTree_branchS_of rfl d336_l0_ok
private def h335 : HereWit := HD d336
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T] h335 = true := checkHereWit_deadDesub_of (st' := h335_st) rfl d336_ok
private def t348 : ShortTree := (PL 2 1)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,F] t348 = true := rfl
private def h350 : HereWit := (DF 2)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T] h350 = true := rfl
private def h352 : HereWit := (DF 2)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F] h352 = true := rfl
private def h354 : HereWit := (HS (SW 2335 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F] h354 = true := rfl
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,F] t355 = true := rfl
private def h357_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d358_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 7 d358_tl = true := rfl
private def d359 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d359_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 6) d359 = true := rfl
private def d358_l6 : List DesubTree := d359 :: d358_tl
private theorem d358_l6_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 6 d358_l6 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d360 : DesubTree := (DL 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 5) d360 = true := rfl
private def d358_l5 : List DesubTree := d360 :: d358_l6
private theorem d358_l5_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 5 d358_l5 = true := checkDesubChildren_cons_of d360_ok d358_l6_ok
private def d361 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d361_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 4) d361 = true := rfl
private def d358_l4 : List DesubTree := d361 :: d358_l5
private theorem d358_l4_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 4 d358_l4 = true := checkDesubChildren_cons_of d361_ok d358_l5_ok
private def d362 : DesubTree := (DL 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 3) d362 = true := rfl
private def d358_l3 : List DesubTree := d362 :: d358_l4
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 3 d358_l3 = true := checkDesubChildren_cons_of d362_ok d358_l4_ok
private def d363 : DesubTree := (DL 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 2) d363 = true := rfl
private def d358_l2 : List DesubTree := d363 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 2 d358_l2 = true := checkDesubChildren_cons_of d363_ok d358_l3_ok
private def d364 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 1) d364 = true := rfl
private def d358_l1 : List DesubTree := d364 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 1 d358_l1 = true := checkDesubChildren_cons_of d364_ok d358_l2_ok
private def d365_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setS 0 0) 1 F 4 d365_tl = true := rfl
private def d366 : DesubTree := (DG 0 1)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setS 0 0).setP 1 3) d366 = true := rfl
private def d365_l3 : List DesubTree := d366 :: d365_tl
private theorem d365_l3_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setS 0 0) 1 F 3 d365_l3 = true := checkDesubChildren_cons_of d366_ok d365_tl_ok
private def d367 : DesubTree := (DG 0 1)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setS 0 0).setP 1 2) d367 = true := rfl
private def d365_l2 : List DesubTree := d367 :: d365_l3
private theorem d365_l2_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setS 0 0) 1 F 2 d365_l2 = true := checkDesubChildren_cons_of d367_ok d365_l3_ok
private def d368 : DesubTree := (DG 0 1)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setS 0 0).setP 1 1) d368 = true := rfl
private def d365_l1 : List DesubTree := d368 :: d365_l2
private theorem d365_l1_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setS 0 0) 1 F 1 d365_l1 = true := checkDesubChildren_cons_of d368_ok d365_l2_ok
private def d369 : DesubTree := (DG 0 1)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h357_st ((A0.setS 0 0).setP 1 0) d369 = true := rfl
private def d365_l0 : List DesubTree := d369 :: d365_l1
private theorem d365_l0_ok : checkDesubChildren certSigmaS1Tbl h357_st (A0.setS 0 0) 1 F 0 d365_l0 = true := checkDesubChildren_cons_of d369_ok d365_l1_ok
private def d365 : DesubTree := BP 1 d365_l0
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h357_st (A0.setS 0 0) d365 = true := checkDesubTree_branchP_of rfl d365_l0_ok
private def d358_l0 : List DesubTree := d365 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl h357_st A0 0 T 0 d358_l0 = true := checkDesubChildren_cons_of d365_ok d358_l1_ok
private def d358 : DesubTree := BS 0 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl h357_st A0 d358 = true := checkDesubTree_branchS_of rfl d358_l0_ok
private def h357 : HereWit := HD d358
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T] h357 = true := checkHereWit_deadDesub_of (st' := h357_st) rfl d358_ok
private def h371_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d372_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d372_tl_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 7 d372_tl = true := rfl
private def d373 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 6) d373 = true := rfl
private def d372_l6 : List DesubTree := d373 :: d372_tl
private theorem d372_l6_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 6 d372_l6 = true := checkDesubChildren_cons_of d373_ok d372_tl_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 5) d374 = true := rfl
private def d372_l5 : List DesubTree := d374 :: d372_l6
private theorem d372_l5_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 5 d372_l5 = true := checkDesubChildren_cons_of d374_ok d372_l6_ok
private def d375 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 4) d375 = true := rfl
private def d372_l4 : List DesubTree := d375 :: d372_l5
private theorem d372_l4_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 4 d372_l4 = true := checkDesubChildren_cons_of d375_ok d372_l5_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 3) d376 = true := rfl
private def d372_l3 : List DesubTree := d376 :: d372_l4
private theorem d372_l3_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 3 d372_l3 = true := checkDesubChildren_cons_of d376_ok d372_l4_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 2) d377 = true := rfl
private def d372_l2 : List DesubTree := d377 :: d372_l3
private theorem d372_l2_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 2 d372_l2 = true := checkDesubChildren_cons_of d377_ok d372_l3_ok
private def d378 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 1) d378 = true := rfl
private def d372_l1 : List DesubTree := d378 :: d372_l2
private theorem d372_l1_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 1 d372_l1 = true := checkDesubChildren_cons_of d378_ok d372_l2_ok
private def d379_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d379_tl_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setS 0 0) 1 F 4 d379_tl = true := rfl
private def d380 : DesubTree := (DG 0 1)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setS 0 0).setP 1 3) d380 = true := rfl
private def d379_l3 : List DesubTree := d380 :: d379_tl
private theorem d379_l3_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setS 0 0) 1 F 3 d379_l3 = true := checkDesubChildren_cons_of d380_ok d379_tl_ok
private def d381 : DesubTree := (DG 0 1)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setS 0 0).setP 1 2) d381 = true := rfl
private def d379_l2 : List DesubTree := d381 :: d379_l3
private theorem d379_l2_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setS 0 0) 1 F 2 d379_l2 = true := checkDesubChildren_cons_of d381_ok d379_l3_ok
private def d382 : DesubTree := (DG 0 1)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setS 0 0).setP 1 1) d382 = true := rfl
private def d379_l1 : List DesubTree := d382 :: d379_l2
private theorem d379_l1_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setS 0 0) 1 F 1 d379_l1 = true := checkDesubChildren_cons_of d382_ok d379_l2_ok
private def d383 : DesubTree := (DG 0 1)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h371_st ((A0.setS 0 0).setP 1 0) d383 = true := rfl
private def d379_l0 : List DesubTree := d383 :: d379_l1
private theorem d379_l0_ok : checkDesubChildren certSigmaS1Tbl h371_st (A0.setS 0 0) 1 F 0 d379_l0 = true := checkDesubChildren_cons_of d383_ok d379_l1_ok
private def d379 : DesubTree := BP 1 d379_l0
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h371_st (A0.setS 0 0) d379 = true := checkDesubTree_branchP_of rfl d379_l0_ok
private def d372_l0 : List DesubTree := d379 :: d372_l1
private theorem d372_l0_ok : checkDesubChildren certSigmaS1Tbl h371_st A0 0 T 0 d372_l0 = true := checkDesubChildren_cons_of d379_ok d372_l1_ok
private def d372 : DesubTree := BS 0 d372_l0
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h371_st A0 d372 = true := checkDesubTree_branchS_of rfl d372_l0_ok
private def h371 : HereWit := HD d372
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F] h371 = true := checkHereWit_deadDesub_of (st' := h371_st) rfl d372_ok
private def t384 : ShortTree := (PL 2 1)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,F] t384 = true := rfl
private def h386_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d387_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d387_tl_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 7 d387_tl = true := rfl
private def d388 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 6) d388 = true := rfl
private def d387_l6 : List DesubTree := d388 :: d387_tl
private theorem d387_l6_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 6 d387_l6 = true := checkDesubChildren_cons_of d388_ok d387_tl_ok
private def d389 : DesubTree := (DL 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 5) d389 = true := rfl
private def d387_l5 : List DesubTree := d389 :: d387_l6
private theorem d387_l5_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 5 d387_l5 = true := checkDesubChildren_cons_of d389_ok d387_l6_ok
private def d390 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 4) d390 = true := rfl
private def d387_l4 : List DesubTree := d390 :: d387_l5
private theorem d387_l4_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 4 d387_l4 = true := checkDesubChildren_cons_of d390_ok d387_l5_ok
private def d391 : DesubTree := (DL 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 3) d391 = true := rfl
private def d387_l3 : List DesubTree := d391 :: d387_l4
private theorem d387_l3_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 3 d387_l3 = true := checkDesubChildren_cons_of d391_ok d387_l4_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 2) d392 = true := rfl
private def d387_l2 : List DesubTree := d392 :: d387_l3
private theorem d387_l2_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 2 d387_l2 = true := checkDesubChildren_cons_of d392_ok d387_l3_ok
private def d393 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 1) d393 = true := rfl
private def d387_l1 : List DesubTree := d393 :: d387_l2
private theorem d387_l1_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 1 d387_l1 = true := checkDesubChildren_cons_of d393_ok d387_l2_ok
private def d394_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d394_tl_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setS 0 0) 1 F 4 d394_tl = true := rfl
private def d395 : DesubTree := (DG 0 1)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setS 0 0).setP 1 3) d395 = true := rfl
private def d394_l3 : List DesubTree := d395 :: d394_tl
private theorem d394_l3_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setS 0 0) 1 F 3 d394_l3 = true := checkDesubChildren_cons_of d395_ok d394_tl_ok
private def d396 : DesubTree := (DG 0 1)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setS 0 0).setP 1 2) d396 = true := rfl
private def d394_l2 : List DesubTree := d396 :: d394_l3
private theorem d394_l2_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setS 0 0) 1 F 2 d394_l2 = true := checkDesubChildren_cons_of d396_ok d394_l3_ok
private def d397 : DesubTree := (DG 0 1)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setS 0 0).setP 1 1) d397 = true := rfl
private def d394_l1 : List DesubTree := d397 :: d394_l2
private theorem d394_l1_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setS 0 0) 1 F 1 d394_l1 = true := checkDesubChildren_cons_of d397_ok d394_l2_ok
private def d398 : DesubTree := (DG 0 1)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h386_st ((A0.setS 0 0).setP 1 0) d398 = true := rfl
private def d394_l0 : List DesubTree := d398 :: d394_l1
private theorem d394_l0_ok : checkDesubChildren certSigmaS1Tbl h386_st (A0.setS 0 0) 1 F 0 d394_l0 = true := checkDesubChildren_cons_of d398_ok d394_l1_ok
private def d394 : DesubTree := BP 1 d394_l0
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h386_st (A0.setS 0 0) d394 = true := checkDesubTree_branchP_of rfl d394_l0_ok
private def d387_l0 : List DesubTree := d394 :: d387_l1
private theorem d387_l0_ok : checkDesubChildren certSigmaS1Tbl h386_st A0 0 T 0 d387_l0 = true := checkDesubChildren_cons_of d394_ok d387_l1_ok
private def d387 : DesubTree := BS 0 d387_l0
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h386_st A0 d387 = true := checkDesubTree_branchS_of rfl d387_l0_ok
private def h386 : HereWit := HD d387
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F,T] h386 = true := checkHereWit_deadDesub_of (st' := h386_st) rfl d387_ok
private def t399 : ShortTree := PF
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,F] t399 = true := rfl
private def h401 : HereWit := (DF 2)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F,T,T] h401 = true := rfl
private def h403 : HereWit := (DF 2)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F,T,T,F] h403 = true := rfl
private def h405 : HereWit := (HS (SW 2336 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h405_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F,T,T,F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,F,F,F] t406 = true := rfl
private def h408_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d409_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d409_tl_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 7 d409_tl = true := rfl
private def d410 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 6) d410 = true := rfl
private def d409_l6 : List DesubTree := d410 :: d409_tl
private theorem d409_l6_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 6 d409_l6 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 5) d411 = true := rfl
private def d409_l5 : List DesubTree := d411 :: d409_l6
private theorem d409_l5_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 5 d409_l5 = true := checkDesubChildren_cons_of d411_ok d409_l6_ok
private def d412 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 4) d412 = true := rfl
private def d409_l4 : List DesubTree := d412 :: d409_l5
private theorem d409_l4_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 4 d409_l4 = true := checkDesubChildren_cons_of d412_ok d409_l5_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 3) d413 = true := rfl
private def d409_l3 : List DesubTree := d413 :: d409_l4
private theorem d409_l3_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 3 d409_l3 = true := checkDesubChildren_cons_of d413_ok d409_l4_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 2) d414 = true := rfl
private def d409_l2 : List DesubTree := d414 :: d409_l3
private theorem d409_l2_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 2 d409_l2 = true := checkDesubChildren_cons_of d414_ok d409_l3_ok
private def d415 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 1) d415 = true := rfl
private def d409_l1 : List DesubTree := d415 :: d409_l2
private theorem d409_l1_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 1 d409_l1 = true := checkDesubChildren_cons_of d415_ok d409_l2_ok
private def d416_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d416_tl_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setS 0 0) 1 F 4 d416_tl = true := rfl
private def d417 : DesubTree := (DG 0 1)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setS 0 0).setP 1 3) d417 = true := rfl
private def d416_l3 : List DesubTree := d417 :: d416_tl
private theorem d416_l3_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setS 0 0) 1 F 3 d416_l3 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d418 : DesubTree := (DG 0 1)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setS 0 0).setP 1 2) d418 = true := rfl
private def d416_l2 : List DesubTree := d418 :: d416_l3
private theorem d416_l2_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setS 0 0) 1 F 2 d416_l2 = true := checkDesubChildren_cons_of d418_ok d416_l3_ok
private def d419 : DesubTree := (DG 0 1)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setS 0 0).setP 1 1) d419 = true := rfl
private def d416_l1 : List DesubTree := d419 :: d416_l2
private theorem d416_l1_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setS 0 0) 1 F 1 d416_l1 = true := checkDesubChildren_cons_of d419_ok d416_l2_ok
private def d420 : DesubTree := (DG 0 1)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h408_st ((A0.setS 0 0).setP 1 0) d420 = true := rfl
private def d416_l0 : List DesubTree := d420 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS1Tbl h408_st (A0.setS 0 0) 1 F 0 d416_l0 = true := checkDesubChildren_cons_of d420_ok d416_l1_ok
private def d416 : DesubTree := BP 1 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h408_st (A0.setS 0 0) d416 = true := checkDesubTree_branchP_of rfl d416_l0_ok
private def d409_l0 : List DesubTree := d416 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS1Tbl h408_st A0 0 T 0 d409_l0 = true := checkDesubChildren_cons_of d416_ok d409_l1_ok
private def d409 : DesubTree := BS 0 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h408_st A0 d409 = true := checkDesubTree_branchS_of rfl d409_l0_ok
private def h408 : HereWit := HD d409
private theorem h408_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,F,T,T,F,F,T] h408 = true := checkHereWit_deadDesub_of (st' := h408_st) rfl d409_ok
private def t407 : ShortTree := SL h408
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,F,F,T] t407 = true := checkShortTree_leaf_of rfl h408_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t421 : ShortTree := PF
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,F,T] t421 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t421
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t421_ok
private def t422 : ShortTree := PF
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T,T] t422 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t422
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T,T] t400 = true := checkShortTree_node_of h401_ok t402_ok t422_ok
private def t385 : ShortTree := SN (some h386) t399 t400
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F,T] t385 = true := checkShortTree_node_of h386_ok t399_ok t400_ok
private def t370 : ShortTree := SN (some h371) t384 t385
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,F] t370 = true := checkShortTree_node_of h371_ok t384_ok t385_ok
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,T] h424 = true := rfl
private def h426 : HereWit := (DF 2)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,T,F] h426 = true := rfl
private def h428_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d429_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d429_tl_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 7 d429_tl = true := rfl
private def d430 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 6) d430 = true := rfl
private def d429_l6 : List DesubTree := d430 :: d429_tl
private theorem d429_l6_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 6 d429_l6 = true := checkDesubChildren_cons_of d430_ok d429_tl_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 5) d431 = true := rfl
private def d429_l5 : List DesubTree := d431 :: d429_l6
private theorem d429_l5_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 5 d429_l5 = true := checkDesubChildren_cons_of d431_ok d429_l6_ok
private def d432 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 4) d432 = true := rfl
private def d429_l4 : List DesubTree := d432 :: d429_l5
private theorem d429_l4_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 4 d429_l4 = true := checkDesubChildren_cons_of d432_ok d429_l5_ok
private def d433 : DesubTree := (DL 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 3) d433 = true := rfl
private def d429_l3 : List DesubTree := d433 :: d429_l4
private theorem d429_l3_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 3 d429_l3 = true := checkDesubChildren_cons_of d433_ok d429_l4_ok
private def d434 : DesubTree := (DL 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 2) d434 = true := rfl
private def d429_l2 : List DesubTree := d434 :: d429_l3
private theorem d429_l2_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 2 d429_l2 = true := checkDesubChildren_cons_of d434_ok d429_l3_ok
private def d435 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 1) d435 = true := rfl
private def d429_l1 : List DesubTree := d435 :: d429_l2
private theorem d429_l1_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 1 d429_l1 = true := checkDesubChildren_cons_of d435_ok d429_l2_ok
private def d436_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d436_tl_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setS 0 0) 1 F 4 d436_tl = true := rfl
private def d437 : DesubTree := (DG 0 1)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setS 0 0).setP 1 3) d437 = true := rfl
private def d436_l3 : List DesubTree := d437 :: d436_tl
private theorem d436_l3_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setS 0 0) 1 F 3 d436_l3 = true := checkDesubChildren_cons_of d437_ok d436_tl_ok
private def d438 : DesubTree := (DG 0 1)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setS 0 0).setP 1 2) d438 = true := rfl
private def d436_l2 : List DesubTree := d438 :: d436_l3
private theorem d436_l2_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setS 0 0) 1 F 2 d436_l2 = true := checkDesubChildren_cons_of d438_ok d436_l3_ok
private def d439 : DesubTree := (DG 0 1)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setS 0 0).setP 1 1) d439 = true := rfl
private def d436_l1 : List DesubTree := d439 :: d436_l2
private theorem d436_l1_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setS 0 0) 1 F 1 d436_l1 = true := checkDesubChildren_cons_of d439_ok d436_l2_ok
private def d440 : DesubTree := (DG 0 1)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl h428_st ((A0.setS 0 0).setP 1 0) d440 = true := rfl
private def d436_l0 : List DesubTree := d440 :: d436_l1
private theorem d436_l0_ok : checkDesubChildren certSigmaS1Tbl h428_st (A0.setS 0 0) 1 F 0 d436_l0 = true := checkDesubChildren_cons_of d440_ok d436_l1_ok
private def d436 : DesubTree := BP 1 d436_l0
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h428_st (A0.setS 0 0) d436 = true := checkDesubTree_branchP_of rfl d436_l0_ok
private def d429_l0 : List DesubTree := d436 :: d429_l1
private theorem d429_l0_ok : checkDesubChildren certSigmaS1Tbl h428_st A0 0 T 0 d429_l0 = true := checkDesubChildren_cons_of d436_ok d429_l1_ok
private def d429 : DesubTree := BS 0 d429_l0
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h428_st A0 d429 = true := checkDesubTree_branchS_of rfl d429_l0_ok
private def h428 : HereWit := HD d429
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_2009 3 [F,T,T,F,F,T,T,F,F] h428 = true := checkHereWit_deadDesub_of (st' := h428_st) rfl d429_ok
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,F,F,F] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2337 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,F,F,T] t442 = true := rfl
private def t427 : ShortTree := SN (some h428) t441 t442
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,F,F] t427 = true := checkShortTree_node_of h428_ok t441_ok t442_ok
private def t443 : ShortTree := PF
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,F,T] t443 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t443
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,F] t425 = true := checkShortTree_node_of h426_ok t427_ok t443_ok
private def t444 : ShortTree := PF
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T,T] t444 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t444
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T,T] t423 = true := checkShortTree_node_of h424_ok t425_ok t444_ok
private def t356 : ShortTree := SN (some h357) t370 t423
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F,T] t356 = true := checkShortTree_node_of h357_ok t370_ok t423_ok
private def t353 : ShortTree := SN (some h354) t355 t356
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,F] t353 = true := checkShortTree_node_of h354_ok t355_ok t356_ok
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F,T] t445 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t445
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t445_ok
private def t446 : ShortTree := PF
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T,T] t446 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t446
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t446_ok
private def t334 : ShortTree := SN (some h335) t348 t349
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F,T] t334 = true := checkShortTree_node_of h335_ok t348_ok t349_ok
private def t63 : ShortTree := SN (some h64) t65 t334
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [F] t63 = true := checkShortTree_node_of h64_ok t65_ok t334_ok
private def h448 : HereWit := (DF 2)
private theorem h448_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T] h448 = true := rfl
private def h450 : HereWit := (DF 2)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F] h450 = true := rfl
private def h452_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T]] [T] [])] 7)
private def d453_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 7 d453_tl = true := rfl
private def d454 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 6) d454 = true := rfl
private def d453_l6 : List DesubTree := d454 :: d453_tl
private theorem d453_l6_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 6 d453_l6 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 5) d455 = true := rfl
private def d453_l5 : List DesubTree := d455 :: d453_l6
private theorem d453_l5_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 5 d453_l5 = true := checkDesubChildren_cons_of d455_ok d453_l6_ok
private def d456 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 4) d456 = true := rfl
private def d453_l4 : List DesubTree := d456 :: d453_l5
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 4 d453_l4 = true := checkDesubChildren_cons_of d456_ok d453_l5_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 3) d457 = true := rfl
private def d453_l3 : List DesubTree := d457 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 3 d453_l3 = true := checkDesubChildren_cons_of d457_ok d453_l4_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 2) d458 = true := rfl
private def d453_l2 : List DesubTree := d458 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 2 d453_l2 = true := checkDesubChildren_cons_of d458_ok d453_l3_ok
private def d459 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 1) d459 = true := rfl
private def d453_l1 : List DesubTree := d459 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 1 d453_l1 = true := checkDesubChildren_cons_of d459_ok d453_l2_ok
private def d460_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setS 0 0) 1 F 4 d460_tl = true := rfl
private def d461 : DesubTree := (DG 0 1)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setS 0 0).setP 1 3) d461 = true := rfl
private def d460_l3 : List DesubTree := d461 :: d460_tl
private theorem d460_l3_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setS 0 0) 1 F 3 d460_l3 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d462 : DesubTree := (DG 0 1)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setS 0 0).setP 1 2) d462 = true := rfl
private def d460_l2 : List DesubTree := d462 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setS 0 0) 1 F 2 d460_l2 = true := checkDesubChildren_cons_of d462_ok d460_l3_ok
private def d463 : DesubTree := (DG 0 1)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setS 0 0).setP 1 1) d463 = true := rfl
private def d460_l1 : List DesubTree := d463 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setS 0 0) 1 F 1 d460_l1 = true := checkDesubChildren_cons_of d463_ok d460_l2_ok
private def d464 : DesubTree := (DG 0 1)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h452_st ((A0.setS 0 0).setP 1 0) d464 = true := rfl
private def d460_l0 : List DesubTree := d464 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl h452_st (A0.setS 0 0) 1 F 0 d460_l0 = true := checkDesubChildren_cons_of d464_ok d460_l1_ok
private def d460 : DesubTree := BP 1 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h452_st (A0.setS 0 0) d460 = true := checkDesubTree_branchP_of rfl d460_l0_ok
private def d453_l0 : List DesubTree := d460 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl h452_st A0 0 T 0 d453_l0 = true := checkDesubChildren_cons_of d460_ok d453_l1_ok
private def d453 : DesubTree := BS 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h452_st A0 d453 = true := checkDesubTree_branchS_of rfl d453_l0_ok
private def h452 : HereWit := HD d453
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F] h452 = true := checkHereWit_deadDesub_of (st' := h452_st) rfl d453_ok
private def t465 : ShortTree := PF
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,F] t465 = true := rfl
private def h467_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 7)
private def d468_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 7 d468_tl = true := rfl
private def d469 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 6) d469 = true := rfl
private def d468_l6 : List DesubTree := d469 :: d468_tl
private theorem d468_l6_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 6 d468_l6 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (DL 0)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 5) d470 = true := rfl
private def d468_l5 : List DesubTree := d470 :: d468_l6
private theorem d468_l5_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 5 d468_l5 = true := checkDesubChildren_cons_of d470_ok d468_l6_ok
private def d471 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 4) d471 = true := rfl
private def d468_l4 : List DesubTree := d471 :: d468_l5
private theorem d468_l4_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 4 d468_l4 = true := checkDesubChildren_cons_of d471_ok d468_l5_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 3) d472 = true := rfl
private def d468_l3 : List DesubTree := d472 :: d468_l4
private theorem d468_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 3 d468_l3 = true := checkDesubChildren_cons_of d472_ok d468_l4_ok
private def d473 : DesubTree := (DL 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 2) d473 = true := rfl
private def d468_l2 : List DesubTree := d473 :: d468_l3
private theorem d468_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 2 d468_l2 = true := checkDesubChildren_cons_of d473_ok d468_l3_ok
private def d474 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 1) d474 = true := rfl
private def d468_l1 : List DesubTree := d474 :: d468_l2
private theorem d468_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 1 d468_l1 = true := checkDesubChildren_cons_of d474_ok d468_l2_ok
private def d475_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d475_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setS 0 0) 1 F 4 d475_tl = true := rfl
private def d476 : DesubTree := (DG 0 1)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setS 0 0).setP 1 3) d476 = true := rfl
private def d475_l3 : List DesubTree := d476 :: d475_tl
private theorem d475_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setS 0 0) 1 F 3 d475_l3 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DG 0 1)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setS 0 0).setP 1 2) d477 = true := rfl
private def d475_l2 : List DesubTree := d477 :: d475_l3
private theorem d475_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setS 0 0) 1 F 2 d475_l2 = true := checkDesubChildren_cons_of d477_ok d475_l3_ok
private def d478 : DesubTree := (DG 0 1)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setS 0 0).setP 1 1) d478 = true := rfl
private def d475_l1 : List DesubTree := d478 :: d475_l2
private theorem d475_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setS 0 0) 1 F 1 d475_l1 = true := checkDesubChildren_cons_of d478_ok d475_l2_ok
private def d479 : DesubTree := (DG 0 1)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setS 0 0).setP 1 0) d479 = true := rfl
private def d475_l0 : List DesubTree := d479 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setS 0 0) 1 F 0 d475_l0 = true := checkDesubChildren_cons_of d479_ok d475_l1_ok
private def d475 : DesubTree := BP 1 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setS 0 0) d475 = true := checkDesubTree_branchP_of rfl d475_l0_ok
private def d468_l0 : List DesubTree := d475 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 T 0 d468_l0 = true := checkDesubChildren_cons_of d475_ok d468_l1_ok
private def d468 : DesubTree := BS 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h467_st A0 d468 = true := checkDesubTree_branchS_of rfl d468_l0_ok
private def h467 : HereWit := HD d468
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T] h467 = true := checkHereWit_deadDesub_of (st' := h467_st) rfl d468_ok
private def h481 : HereWit := (HS (SW 2338 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F] h481 = true := rfl
private def h483 : HereWit := (HS (SW 2339 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h483_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F] h483 = true := rfl
private def t484 : ShortTree := PF
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,F] t484 = true := rfl
private def h486_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d487_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 7 d487_tl = true := rfl
private def d488 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 6) d488 = true := rfl
private def d487_l6 : List DesubTree := d488 :: d487_tl
private theorem d487_l6_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 6 d487_l6 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (DL 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 5) d489 = true := rfl
private def d487_l5 : List DesubTree := d489 :: d487_l6
private theorem d487_l5_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 5 d487_l5 = true := checkDesubChildren_cons_of d489_ok d487_l6_ok
private def d490 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 4) d490 = true := rfl
private def d487_l4 : List DesubTree := d490 :: d487_l5
private theorem d487_l4_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 4 d487_l4 = true := checkDesubChildren_cons_of d490_ok d487_l5_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 3) d491 = true := rfl
private def d487_l3 : List DesubTree := d491 :: d487_l4
private theorem d487_l3_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 3 d487_l3 = true := checkDesubChildren_cons_of d491_ok d487_l4_ok
private def d492 : DesubTree := (DL 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 2) d492 = true := rfl
private def d487_l2 : List DesubTree := d492 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 2 d487_l2 = true := checkDesubChildren_cons_of d492_ok d487_l3_ok
private def d493 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 1) d493 = true := rfl
private def d487_l1 : List DesubTree := d493 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 1 d487_l1 = true := checkDesubChildren_cons_of d493_ok d487_l2_ok
private def d494_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setS 0 0) 1 F 4 d494_tl = true := rfl
private def d495 : DesubTree := (DG 0 1)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setS 0 0).setP 1 3) d495 = true := rfl
private def d494_l3 : List DesubTree := d495 :: d494_tl
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setS 0 0) 1 F 3 d494_l3 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DG 0 1)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setS 0 0).setP 1 2) d496 = true := rfl
private def d494_l2 : List DesubTree := d496 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setS 0 0) 1 F 2 d494_l2 = true := checkDesubChildren_cons_of d496_ok d494_l3_ok
private def d497 : DesubTree := (DG 0 1)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setS 0 0).setP 1 1) d497 = true := rfl
private def d494_l1 : List DesubTree := d497 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setS 0 0) 1 F 1 d494_l1 = true := checkDesubChildren_cons_of d497_ok d494_l2_ok
private def d498 : DesubTree := (DG 0 1)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h486_st ((A0.setS 0 0).setP 1 0) d498 = true := rfl
private def d494_l0 : List DesubTree := d498 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl h486_st (A0.setS 0 0) 1 F 0 d494_l0 = true := checkDesubChildren_cons_of d498_ok d494_l1_ok
private def d494 : DesubTree := BP 1 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 0) d494 = true := checkDesubTree_branchP_of rfl d494_l0_ok
private def d487_l0 : List DesubTree := d494 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 0 d487_l0 = true := checkDesubChildren_cons_of d494_ok d487_l1_ok
private def d487 : DesubTree := BS 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h486_st A0 d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def h486 : HereWit := HD d487
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T] h486 = true := checkHereWit_deadDesub_of (st' := h486_st) rfl d487_ok
private def h500_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d501_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 7 d501_tl = true := rfl
private def d502 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 6) d502 = true := rfl
private def d501_l6 : List DesubTree := d502 :: d501_tl
private theorem d501_l6_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 6 d501_l6 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 5) d503 = true := rfl
private def d501_l5 : List DesubTree := d503 :: d501_l6
private theorem d501_l5_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 5 d501_l5 = true := checkDesubChildren_cons_of d503_ok d501_l6_ok
private def d504 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 4) d504 = true := rfl
private def d501_l4 : List DesubTree := d504 :: d501_l5
private theorem d501_l4_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 4 d501_l4 = true := checkDesubChildren_cons_of d504_ok d501_l5_ok
private def d505 : DesubTree := (DL 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 3) d505 = true := rfl
private def d501_l3 : List DesubTree := d505 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 3 d501_l3 = true := checkDesubChildren_cons_of d505_ok d501_l4_ok
private def d506 : DesubTree := (DL 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 2) d506 = true := rfl
private def d501_l2 : List DesubTree := d506 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 2 d501_l2 = true := checkDesubChildren_cons_of d506_ok d501_l3_ok
private def d507 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 1) d507 = true := rfl
private def d501_l1 : List DesubTree := d507 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 1 d501_l1 = true := checkDesubChildren_cons_of d507_ok d501_l2_ok
private def d508_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d508_tl_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setS 0 0) 1 F 4 d508_tl = true := rfl
private def d509 : DesubTree := (DG 0 1)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setS 0 0).setP 1 3) d509 = true := rfl
private def d508_l3 : List DesubTree := d509 :: d508_tl
private theorem d508_l3_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setS 0 0) 1 F 3 d508_l3 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d510 : DesubTree := (DG 0 1)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setS 0 0).setP 1 2) d510 = true := rfl
private def d508_l2 : List DesubTree := d510 :: d508_l3
private theorem d508_l2_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setS 0 0) 1 F 2 d508_l2 = true := checkDesubChildren_cons_of d510_ok d508_l3_ok
private def d511 : DesubTree := (DG 0 1)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setS 0 0).setP 1 1) d511 = true := rfl
private def d508_l1 : List DesubTree := d511 :: d508_l2
private theorem d508_l1_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setS 0 0) 1 F 1 d508_l1 = true := checkDesubChildren_cons_of d511_ok d508_l2_ok
private def d512 : DesubTree := (DG 0 1)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h500_st ((A0.setS 0 0).setP 1 0) d512 = true := rfl
private def d508_l0 : List DesubTree := d512 :: d508_l1
private theorem d508_l0_ok : checkDesubChildren certSigmaS1Tbl h500_st (A0.setS 0 0) 1 F 0 d508_l0 = true := checkDesubChildren_cons_of d512_ok d508_l1_ok
private def d508 : DesubTree := BP 1 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h500_st (A0.setS 0 0) d508 = true := checkDesubTree_branchP_of rfl d508_l0_ok
private def d501_l0 : List DesubTree := d508 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS1Tbl h500_st A0 0 T 0 d501_l0 = true := checkDesubChildren_cons_of d508_ok d501_l1_ok
private def d501 : DesubTree := BS 0 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h500_st A0 d501 = true := checkDesubTree_branchS_of rfl d501_l0_ok
private def h500 : HereWit := HD d501
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T,F] h500 = true := checkHereWit_deadDesub_of (st' := h500_st) rfl d501_ok
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,F,F] t513 = true := rfl
private def h515_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d516_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 7 d516_tl = true := rfl
private def d517 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 6) d517 = true := rfl
private def d516_l6 : List DesubTree := d517 :: d516_tl
private theorem d516_l6_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 6 d516_l6 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (DL 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 5) d518 = true := rfl
private def d516_l5 : List DesubTree := d518 :: d516_l6
private theorem d516_l5_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 5 d516_l5 = true := checkDesubChildren_cons_of d518_ok d516_l6_ok
private def d519 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 4) d519 = true := rfl
private def d516_l4 : List DesubTree := d519 :: d516_l5
private theorem d516_l4_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 4 d516_l4 = true := checkDesubChildren_cons_of d519_ok d516_l5_ok
private def d520 : DesubTree := (DL 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 3) d520 = true := rfl
private def d516_l3 : List DesubTree := d520 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 3 d516_l3 = true := checkDesubChildren_cons_of d520_ok d516_l4_ok
private def d521 : DesubTree := (DL 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 2) d521 = true := rfl
private def d516_l2 : List DesubTree := d521 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 2 d516_l2 = true := checkDesubChildren_cons_of d521_ok d516_l3_ok
private def d522 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 1) d522 = true := rfl
private def d516_l1 : List DesubTree := d522 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 1 d516_l1 = true := checkDesubChildren_cons_of d522_ok d516_l2_ok
private def d523_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d523_tl_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setS 0 0) 1 F 4 d523_tl = true := rfl
private def d524 : DesubTree := (DG 0 1)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setS 0 0).setP 1 3) d524 = true := rfl
private def d523_l3 : List DesubTree := d524 :: d523_tl
private theorem d523_l3_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setS 0 0) 1 F 3 d523_l3 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d525 : DesubTree := (DG 0 1)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setS 0 0).setP 1 2) d525 = true := rfl
private def d523_l2 : List DesubTree := d525 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setS 0 0) 1 F 2 d523_l2 = true := checkDesubChildren_cons_of d525_ok d523_l3_ok
private def d526 : DesubTree := (DG 0 1)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setS 0 0).setP 1 1) d526 = true := rfl
private def d523_l1 : List DesubTree := d526 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setS 0 0) 1 F 1 d523_l1 = true := checkDesubChildren_cons_of d526_ok d523_l2_ok
private def d527 : DesubTree := (DG 0 1)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h515_st ((A0.setS 0 0).setP 1 0) d527 = true := rfl
private def d523_l0 : List DesubTree := d527 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS1Tbl h515_st (A0.setS 0 0) 1 F 0 d523_l0 = true := checkDesubChildren_cons_of d527_ok d523_l1_ok
private def d523 : DesubTree := BP 1 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 0) d523 = true := checkDesubTree_branchP_of rfl d523_l0_ok
private def d516_l0 : List DesubTree := d523 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 0 d516_l0 = true := checkDesubChildren_cons_of d523_ok d516_l1_ok
private def d516 : DesubTree := BS 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h515_st A0 d516 = true := checkDesubTree_branchS_of rfl d516_l0_ok
private def h515 : HereWit := HD d516
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T,F,T] h515 = true := checkHereWit_deadDesub_of (st' := h515_st) rfl d516_ok
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,F,T,F] t528 = true := rfl
private def t529 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2340 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF) PF)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,F,T,T] t529 = true := rfl
private def t514 : ShortTree := SN (some h515) t528 t529
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,F,T] t514 = true := checkShortTree_node_of h515_ok t528_ok t529_ok
private def t499 : ShortTree := SN (some h500) t513 t514
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,F] t499 = true := checkShortTree_node_of h500_ok t513_ok t514_ok
private def h531 : HereWit := (DF 2)
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T,T] h531 = true := rfl
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T,T,F] h533 = true := rfl
private def h535_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d536_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 7 d536_tl = true := rfl
private def d537 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 6) d537 = true := rfl
private def d536_l6 : List DesubTree := d537 :: d536_tl
private theorem d536_l6_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 6 d536_l6 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 5) d538 = true := rfl
private def d536_l5 : List DesubTree := d538 :: d536_l6
private theorem d536_l5_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 5 d536_l5 = true := checkDesubChildren_cons_of d538_ok d536_l6_ok
private def d539 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 4) d539 = true := rfl
private def d536_l4 : List DesubTree := d539 :: d536_l5
private theorem d536_l4_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 4 d536_l4 = true := checkDesubChildren_cons_of d539_ok d536_l5_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 3) d540 = true := rfl
private def d536_l3 : List DesubTree := d540 :: d536_l4
private theorem d536_l3_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 3 d536_l3 = true := checkDesubChildren_cons_of d540_ok d536_l4_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 2) d541 = true := rfl
private def d536_l2 : List DesubTree := d541 :: d536_l3
private theorem d536_l2_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 2 d536_l2 = true := checkDesubChildren_cons_of d541_ok d536_l3_ok
private def d542 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 1) d542 = true := rfl
private def d536_l1 : List DesubTree := d542 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 1 d536_l1 = true := checkDesubChildren_cons_of d542_ok d536_l2_ok
private def d543_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d543_tl_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setS 0 0) 1 F 4 d543_tl = true := rfl
private def d544 : DesubTree := (DG 0 1)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setS 0 0).setP 1 3) d544 = true := rfl
private def d543_l3 : List DesubTree := d544 :: d543_tl
private theorem d543_l3_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setS 0 0) 1 F 3 d543_l3 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d545 : DesubTree := (DG 0 1)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setS 0 0).setP 1 2) d545 = true := rfl
private def d543_l2 : List DesubTree := d545 :: d543_l3
private theorem d543_l2_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setS 0 0) 1 F 2 d543_l2 = true := checkDesubChildren_cons_of d545_ok d543_l3_ok
private def d546 : DesubTree := (DG 0 1)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setS 0 0).setP 1 1) d546 = true := rfl
private def d543_l1 : List DesubTree := d546 :: d543_l2
private theorem d543_l1_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setS 0 0) 1 F 1 d543_l1 = true := checkDesubChildren_cons_of d546_ok d543_l2_ok
private def d547 : DesubTree := (DG 0 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h535_st ((A0.setS 0 0).setP 1 0) d547 = true := rfl
private def d543_l0 : List DesubTree := d547 :: d543_l1
private theorem d543_l0_ok : checkDesubChildren certSigmaS1Tbl h535_st (A0.setS 0 0) 1 F 0 d543_l0 = true := checkDesubChildren_cons_of d547_ok d543_l1_ok
private def d543 : DesubTree := BP 1 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h535_st (A0.setS 0 0) d543 = true := checkDesubTree_branchP_of rfl d543_l0_ok
private def d536_l0 : List DesubTree := d543 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS1Tbl h535_st A0 0 T 0 d536_l0 = true := checkDesubChildren_cons_of d543_ok d536_l1_ok
private def d536 : DesubTree := BS 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h535_st A0 d536 = true := checkDesubTree_branchS_of rfl d536_l0_ok
private def h535 : HereWit := HD d536
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,F,T,T,F,F] h535 = true := checkHereWit_deadDesub_of (st' := h535_st) rfl d536_ok
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,F,F,F] t548 = true := rfl
private def t549 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,F,F,T] t549 = true := rfl
private def t534 : ShortTree := SN (some h535) t548 t549
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,F,F] t534 = true := checkShortTree_node_of h535_ok t548_ok t549_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,F,T] t550 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t550
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T,T] t551 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t551
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T,T] t530 = true := checkShortTree_node_of h531_ok t532_ok t551_ok
private def t485 : ShortTree := SN (some h486) t499 t530
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F,T] t485 = true := checkShortTree_node_of h486_ok t499_ok t530_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def h553_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d554_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d554_tl_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 7 d554_tl = true := rfl
private def d555 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 6) d555 = true := rfl
private def d554_l6 : List DesubTree := d555 :: d554_tl
private theorem d554_l6_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 6 d554_l6 = true := checkDesubChildren_cons_of d555_ok d554_tl_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 5) d556 = true := rfl
private def d554_l5 : List DesubTree := d556 :: d554_l6
private theorem d554_l5_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 5 d554_l5 = true := checkDesubChildren_cons_of d556_ok d554_l6_ok
private def d557 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 4) d557 = true := rfl
private def d554_l4 : List DesubTree := d557 :: d554_l5
private theorem d554_l4_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 4 d554_l4 = true := checkDesubChildren_cons_of d557_ok d554_l5_ok
private def d558 : DesubTree := (DL 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 3) d558 = true := rfl
private def d554_l3 : List DesubTree := d558 :: d554_l4
private theorem d554_l3_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 3 d554_l3 = true := checkDesubChildren_cons_of d558_ok d554_l4_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 2) d559 = true := rfl
private def d554_l2 : List DesubTree := d559 :: d554_l3
private theorem d554_l2_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 2 d554_l2 = true := checkDesubChildren_cons_of d559_ok d554_l3_ok
private def d560 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 1) d560 = true := rfl
private def d554_l1 : List DesubTree := d560 :: d554_l2
private theorem d554_l1_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 1 d554_l1 = true := checkDesubChildren_cons_of d560_ok d554_l2_ok
private def d561_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d561_tl_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setS 0 0) 1 F 4 d561_tl = true := rfl
private def d562 : DesubTree := (DG 0 1)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setS 0 0).setP 1 3) d562 = true := rfl
private def d561_l3 : List DesubTree := d562 :: d561_tl
private theorem d561_l3_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setS 0 0) 1 F 3 d561_l3 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (DG 0 1)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setS 0 0).setP 1 2) d563 = true := rfl
private def d561_l2 : List DesubTree := d563 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setS 0 0) 1 F 2 d561_l2 = true := checkDesubChildren_cons_of d563_ok d561_l3_ok
private def d564 : DesubTree := (DG 0 1)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setS 0 0).setP 1 1) d564 = true := rfl
private def d561_l1 : List DesubTree := d564 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setS 0 0) 1 F 1 d561_l1 = true := checkDesubChildren_cons_of d564_ok d561_l2_ok
private def d565 : DesubTree := (DG 0 1)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h553_st ((A0.setS 0 0).setP 1 0) d565 = true := rfl
private def d561_l0 : List DesubTree := d565 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS1Tbl h553_st (A0.setS 0 0) 1 F 0 d561_l0 = true := checkDesubChildren_cons_of d565_ok d561_l1_ok
private def d561 : DesubTree := BP 1 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h553_st (A0.setS 0 0) d561 = true := checkDesubTree_branchP_of rfl d561_l0_ok
private def d554_l0 : List DesubTree := d561 :: d554_l1
private theorem d554_l0_ok : checkDesubChildren certSigmaS1Tbl h553_st A0 0 T 0 d554_l0 = true := checkDesubChildren_cons_of d561_ok d554_l1_ok
private def d554 : DesubTree := BS 0 d554_l0
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h553_st A0 d554 = true := checkDesubTree_branchS_of rfl d554_l0_ok
private def h553 : HereWit := HD d554
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,T] h553 = true := checkHereWit_deadDesub_of (st' := h553_st) rfl d554_ok
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,F] t566 = true := rfl
private def h568 : HereWit := (DF 2)
private theorem h568_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,T,T] h568 = true := rfl
private def h570 : HereWit := (DF 2)
private theorem h570_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,T,T,F] h570 = true := rfl
private def h572_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d573_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d573_tl_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 7 d573_tl = true := rfl
private def d574 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 6) d574 = true := rfl
private def d573_l6 : List DesubTree := d574 :: d573_tl
private theorem d573_l6_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 6 d573_l6 = true := checkDesubChildren_cons_of d574_ok d573_tl_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 5) d575 = true := rfl
private def d573_l5 : List DesubTree := d575 :: d573_l6
private theorem d573_l5_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 5 d573_l5 = true := checkDesubChildren_cons_of d575_ok d573_l6_ok
private def d576 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 4) d576 = true := rfl
private def d573_l4 : List DesubTree := d576 :: d573_l5
private theorem d573_l4_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 4 d573_l4 = true := checkDesubChildren_cons_of d576_ok d573_l5_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 3) d577 = true := rfl
private def d573_l3 : List DesubTree := d577 :: d573_l4
private theorem d573_l3_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 3 d573_l3 = true := checkDesubChildren_cons_of d577_ok d573_l4_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 2) d578 = true := rfl
private def d573_l2 : List DesubTree := d578 :: d573_l3
private theorem d573_l2_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 2 d573_l2 = true := checkDesubChildren_cons_of d578_ok d573_l3_ok
private def d579 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 1) d579 = true := rfl
private def d573_l1 : List DesubTree := d579 :: d573_l2
private theorem d573_l1_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 1 d573_l1 = true := checkDesubChildren_cons_of d579_ok d573_l2_ok
private def d580_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d580_tl_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setS 0 0) 1 F 4 d580_tl = true := rfl
private def d581 : DesubTree := (DG 0 1)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setS 0 0).setP 1 3) d581 = true := rfl
private def d580_l3 : List DesubTree := d581 :: d580_tl
private theorem d580_l3_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setS 0 0) 1 F 3 d580_l3 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d582 : DesubTree := (DG 0 1)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setS 0 0).setP 1 2) d582 = true := rfl
private def d580_l2 : List DesubTree := d582 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setS 0 0) 1 F 2 d580_l2 = true := checkDesubChildren_cons_of d582_ok d580_l3_ok
private def d583 : DesubTree := (DG 0 1)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setS 0 0).setP 1 1) d583 = true := rfl
private def d580_l1 : List DesubTree := d583 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setS 0 0) 1 F 1 d580_l1 = true := checkDesubChildren_cons_of d583_ok d580_l2_ok
private def d584 : DesubTree := (DG 0 1)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h572_st ((A0.setS 0 0).setP 1 0) d584 = true := rfl
private def d580_l0 : List DesubTree := d584 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS1Tbl h572_st (A0.setS 0 0) 1 F 0 d580_l0 = true := checkDesubChildren_cons_of d584_ok d580_l1_ok
private def d580 : DesubTree := BP 1 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h572_st (A0.setS 0 0) d580 = true := checkDesubTree_branchP_of rfl d580_l0_ok
private def d573_l0 : List DesubTree := d580 :: d573_l1
private theorem d573_l0_ok : checkDesubChildren certSigmaS1Tbl h572_st A0 0 T 0 d573_l0 = true := checkDesubChildren_cons_of d580_ok d573_l1_ok
private def d573 : DesubTree := BS 0 d573_l0
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h572_st A0 d573 = true := checkDesubTree_branchS_of rfl d573_l0_ok
private def h572 : HereWit := HD d573
private theorem h572_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,T,T,F,F] h572 = true := checkHereWit_deadDesub_of (st' := h572_st) rfl d573_ok
private def t585 : ShortTree := PF
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,F,F] t585 = true := rfl
private def h587_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d588_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 7 d588_tl = true := rfl
private def d589 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 6) d589 = true := rfl
private def d588_l6 : List DesubTree := d589 :: d588_tl
private theorem d588_l6_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 6 d588_l6 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 5) d590 = true := rfl
private def d588_l5 : List DesubTree := d590 :: d588_l6
private theorem d588_l5_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 5 d588_l5 = true := checkDesubChildren_cons_of d590_ok d588_l6_ok
private def d591 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 4) d591 = true := rfl
private def d588_l4 : List DesubTree := d591 :: d588_l5
private theorem d588_l4_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 4 d588_l4 = true := checkDesubChildren_cons_of d591_ok d588_l5_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 3) d592 = true := rfl
private def d588_l3 : List DesubTree := d592 :: d588_l4
private theorem d588_l3_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 3 d588_l3 = true := checkDesubChildren_cons_of d592_ok d588_l4_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 2) d593 = true := rfl
private def d588_l2 : List DesubTree := d593 :: d588_l3
private theorem d588_l2_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 2 d588_l2 = true := checkDesubChildren_cons_of d593_ok d588_l3_ok
private def d594 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 1) d594 = true := rfl
private def d588_l1 : List DesubTree := d594 :: d588_l2
private theorem d588_l1_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 1 d588_l1 = true := checkDesubChildren_cons_of d594_ok d588_l2_ok
private def d595_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d595_tl_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setS 0 0) 1 F 4 d595_tl = true := rfl
private def d596 : DesubTree := (DG 0 1)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setS 0 0).setP 1 3) d596 = true := rfl
private def d595_l3 : List DesubTree := d596 :: d595_tl
private theorem d595_l3_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setS 0 0) 1 F 3 d595_l3 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d597 : DesubTree := (DG 0 1)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setS 0 0).setP 1 2) d597 = true := rfl
private def d595_l2 : List DesubTree := d597 :: d595_l3
private theorem d595_l2_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setS 0 0) 1 F 2 d595_l2 = true := checkDesubChildren_cons_of d597_ok d595_l3_ok
private def d598 : DesubTree := (DG 0 1)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setS 0 0).setP 1 1) d598 = true := rfl
private def d595_l1 : List DesubTree := d598 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setS 0 0) 1 F 1 d595_l1 = true := checkDesubChildren_cons_of d598_ok d595_l2_ok
private def d599 : DesubTree := (DG 0 1)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h587_st ((A0.setS 0 0).setP 1 0) d599 = true := rfl
private def d595_l0 : List DesubTree := d599 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS1Tbl h587_st (A0.setS 0 0) 1 F 0 d595_l0 = true := checkDesubChildren_cons_of d599_ok d595_l1_ok
private def d595 : DesubTree := BP 1 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h587_st (A0.setS 0 0) d595 = true := checkDesubTree_branchP_of rfl d595_l0_ok
private def d588_l0 : List DesubTree := d595 :: d588_l1
private theorem d588_l0_ok : checkDesubChildren certSigmaS1Tbl h587_st A0 0 T 0 d588_l0 = true := checkDesubChildren_cons_of d595_ok d588_l1_ok
private def d588 : DesubTree := BS 0 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h587_st A0 d588 = true := checkDesubTree_branchS_of rfl d588_l0_ok
private def h587 : HereWit := HD d588
private theorem h587_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,F,T,T,F,F,T] h587 = true := checkHereWit_deadDesub_of (st' := h587_st) rfl d588_ok
private def t600 : ShortTree := (PL 2 1)
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,F,T,F] t600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,F,T,T] t601 = true := rfl
private def t586 : ShortTree := SN (some h587) t600 t601
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,F,T] t586 = true := checkShortTree_node_of h587_ok t600_ok t601_ok
private def t571 : ShortTree := SN (some h572) t585 t586
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,F] t571 = true := checkShortTree_node_of h572_ok t585_ok t586_ok
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F,T] t602 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t602
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t602_ok
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T,T] t603 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t603
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t603_ok
private def t552 : ShortTree := SN (some h553) t566 t567
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F,T] t552 = true := checkShortTree_node_of h553_ok t566_ok t567_ok
private def t480 : ShortTree := SN (some h481) t482 t552
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t552_ok
private def h605 : HereWit := (DF 2)
private theorem h605_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T] h605 = true := rfl
private def h607 : HereWit := (DF 2)
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F] h607 = true := rfl
private def h609_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d610_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 7 d610_tl = true := rfl
private def d611 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 6) d611 = true := rfl
private def d610_l6 : List DesubTree := d611 :: d610_tl
private theorem d610_l6_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 6 d610_l6 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 5) d612 = true := rfl
private def d610_l5 : List DesubTree := d612 :: d610_l6
private theorem d610_l5_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 5 d610_l5 = true := checkDesubChildren_cons_of d612_ok d610_l6_ok
private def d613 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 4) d613 = true := rfl
private def d610_l4 : List DesubTree := d613 :: d610_l5
private theorem d610_l4_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 4 d610_l4 = true := checkDesubChildren_cons_of d613_ok d610_l5_ok
private def d614 : DesubTree := (DL 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 3) d614 = true := rfl
private def d610_l3 : List DesubTree := d614 :: d610_l4
private theorem d610_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 3 d610_l3 = true := checkDesubChildren_cons_of d614_ok d610_l4_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 2) d615 = true := rfl
private def d610_l2 : List DesubTree := d615 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 2 d610_l2 = true := checkDesubChildren_cons_of d615_ok d610_l3_ok
private def d616 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 1) d616 = true := rfl
private def d610_l1 : List DesubTree := d616 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 1 d610_l1 = true := checkDesubChildren_cons_of d616_ok d610_l2_ok
private def d617_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 4 d617_tl = true := rfl
private def d618 : DesubTree := (DG 0 1)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 3) d618 = true := rfl
private def d617_l3 : List DesubTree := d618 :: d617_tl
private theorem d617_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 3 d617_l3 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DG 0 1)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 2) d619 = true := rfl
private def d617_l2 : List DesubTree := d619 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 2 d617_l2 = true := checkDesubChildren_cons_of d619_ok d617_l3_ok
private def d620 : DesubTree := (DG 0 1)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 1) d620 = true := rfl
private def d617_l1 : List DesubTree := d620 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 1 d617_l1 = true := checkDesubChildren_cons_of d620_ok d617_l2_ok
private def d621 : DesubTree := (DG 0 1)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 0) d621 = true := rfl
private def d617_l0 : List DesubTree := d621 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 0 d617_l0 = true := checkDesubChildren_cons_of d621_ok d617_l1_ok
private def d617 : DesubTree := BP 1 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 0) d617 = true := checkDesubTree_branchP_of rfl d617_l0_ok
private def d610_l0 : List DesubTree := d617 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 0 d610_l0 = true := checkDesubChildren_cons_of d617_ok d610_l1_ok
private def d610 : DesubTree := BS 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h609_st A0 d610 = true := checkDesubTree_branchS_of rfl d610_l0_ok
private def h609 : HereWit := HD d610
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F,F] h609 = true := checkHereWit_deadDesub_of (st' := h609_st) rfl d610_ok
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,F] t622 = true := rfl
private def h624 : HereWit := (DF 2)
private theorem h624_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F,F,T] h624 = true := rfl
private def h626 : HereWit := (DF 2)
private theorem h626_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F,F,T,F] h626 = true := rfl
private def h628_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d629_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 7 d629_tl = true := rfl
private def d630 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 6) d630 = true := rfl
private def d629_l6 : List DesubTree := d630 :: d629_tl
private theorem d629_l6_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 6 d629_l6 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 5) d631 = true := rfl
private def d629_l5 : List DesubTree := d631 :: d629_l6
private theorem d629_l5_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 5 d629_l5 = true := checkDesubChildren_cons_of d631_ok d629_l6_ok
private def d632 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 4) d632 = true := rfl
private def d629_l4 : List DesubTree := d632 :: d629_l5
private theorem d629_l4_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 4 d629_l4 = true := checkDesubChildren_cons_of d632_ok d629_l5_ok
private def d633 : DesubTree := (DL 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 3) d633 = true := rfl
private def d629_l3 : List DesubTree := d633 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 3 d629_l3 = true := checkDesubChildren_cons_of d633_ok d629_l4_ok
private def d634 : DesubTree := (DL 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 2) d634 = true := rfl
private def d629_l2 : List DesubTree := d634 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 2 d629_l2 = true := checkDesubChildren_cons_of d634_ok d629_l3_ok
private def d635 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 1) d635 = true := rfl
private def d629_l1 : List DesubTree := d635 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 1 d629_l1 = true := checkDesubChildren_cons_of d635_ok d629_l2_ok
private def d636_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d636_tl_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setS 0 0) 1 F 4 d636_tl = true := rfl
private def d637 : DesubTree := (DG 0 1)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setS 0 0).setP 1 3) d637 = true := rfl
private def d636_l3 : List DesubTree := d637 :: d636_tl
private theorem d636_l3_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setS 0 0) 1 F 3 d636_l3 = true := checkDesubChildren_cons_of d637_ok d636_tl_ok
private def d638 : DesubTree := (DG 0 1)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setS 0 0).setP 1 2) d638 = true := rfl
private def d636_l2 : List DesubTree := d638 :: d636_l3
private theorem d636_l2_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setS 0 0) 1 F 2 d636_l2 = true := checkDesubChildren_cons_of d638_ok d636_l3_ok
private def d639 : DesubTree := (DG 0 1)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setS 0 0).setP 1 1) d639 = true := rfl
private def d636_l1 : List DesubTree := d639 :: d636_l2
private theorem d636_l1_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setS 0 0) 1 F 1 d636_l1 = true := checkDesubChildren_cons_of d639_ok d636_l2_ok
private def d640 : DesubTree := (DG 0 1)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h628_st ((A0.setS 0 0).setP 1 0) d640 = true := rfl
private def d636_l0 : List DesubTree := d640 :: d636_l1
private theorem d636_l0_ok : checkDesubChildren certSigmaS1Tbl h628_st (A0.setS 0 0) 1 F 0 d636_l0 = true := checkDesubChildren_cons_of d640_ok d636_l1_ok
private def d636 : DesubTree := BP 1 d636_l0
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 0) d636 = true := checkDesubTree_branchP_of rfl d636_l0_ok
private def d629_l0 : List DesubTree := d636 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 0 d629_l0 = true := checkDesubChildren_cons_of d636_ok d629_l1_ok
private def d629 : DesubTree := BS 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h628_st A0 d629 = true := checkDesubTree_branchS_of rfl d629_l0_ok
private def h628 : HereWit := HD d629
private theorem h628_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F,F,T,F,F] h628 = true := checkHereWit_deadDesub_of (st' := h628_st) rfl d629_ok
private def t641 : ShortTree := PF
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,F,F] t641 = true := rfl
private def h643_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d644_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 7 d644_tl = true := rfl
private def d645 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 6) d645 = true := rfl
private def d644_l6 : List DesubTree := d645 :: d644_tl
private theorem d644_l6_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 6 d644_l6 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 5) d646 = true := rfl
private def d644_l5 : List DesubTree := d646 :: d644_l6
private theorem d644_l5_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 5 d644_l5 = true := checkDesubChildren_cons_of d646_ok d644_l6_ok
private def d647 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 4) d647 = true := rfl
private def d644_l4 : List DesubTree := d647 :: d644_l5
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 4 d644_l4 = true := checkDesubChildren_cons_of d647_ok d644_l5_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 3) d648 = true := rfl
private def d644_l3 : List DesubTree := d648 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 3 d644_l3 = true := checkDesubChildren_cons_of d648_ok d644_l4_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 2) d649 = true := rfl
private def d644_l2 : List DesubTree := d649 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 2 d644_l2 = true := checkDesubChildren_cons_of d649_ok d644_l3_ok
private def d650 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 1) d650 = true := rfl
private def d644_l1 : List DesubTree := d650 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 1 d644_l1 = true := checkDesubChildren_cons_of d650_ok d644_l2_ok
private def d651_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d651_tl_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setS 0 0) 1 F 4 d651_tl = true := rfl
private def d652 : DesubTree := (DG 0 1)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setS 0 0).setP 1 3) d652 = true := rfl
private def d651_l3 : List DesubTree := d652 :: d651_tl
private theorem d651_l3_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setS 0 0) 1 F 3 d651_l3 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d653 : DesubTree := (DG 0 1)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setS 0 0).setP 1 2) d653 = true := rfl
private def d651_l2 : List DesubTree := d653 :: d651_l3
private theorem d651_l2_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setS 0 0) 1 F 2 d651_l2 = true := checkDesubChildren_cons_of d653_ok d651_l3_ok
private def d654 : DesubTree := (DG 0 1)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setS 0 0).setP 1 1) d654 = true := rfl
private def d651_l1 : List DesubTree := d654 :: d651_l2
private theorem d651_l1_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setS 0 0) 1 F 1 d651_l1 = true := checkDesubChildren_cons_of d654_ok d651_l2_ok
private def d655 : DesubTree := (DG 0 1)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h643_st ((A0.setS 0 0).setP 1 0) d655 = true := rfl
private def d651_l0 : List DesubTree := d655 :: d651_l1
private theorem d651_l0_ok : checkDesubChildren certSigmaS1Tbl h643_st (A0.setS 0 0) 1 F 0 d651_l0 = true := checkDesubChildren_cons_of d655_ok d651_l1_ok
private def d651 : DesubTree := BP 1 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h643_st (A0.setS 0 0) d651 = true := checkDesubTree_branchP_of rfl d651_l0_ok
private def d644_l0 : List DesubTree := d651 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl h643_st A0 0 T 0 d644_l0 = true := checkDesubChildren_cons_of d651_ok d644_l1_ok
private def d644 : DesubTree := BS 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h643_st A0 d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private def h643 : HereWit := HD d644
private theorem h643_ok : checkHereWit certSigmaS1Tbl st_2009 3 [T,F,F,T,T,F,F,T,F,F,T] h643 = true := checkHereWit_deadDesub_of (st' := h643_st) rfl d644_ok
private def t656 : ShortTree := (SL (HS (SW 2341 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t656 = true := rfl
private def t657 : ShortTree := (SL (DF 2))
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t657 = true := rfl
private def t642 : ShortTree := SN (some h643) t656 t657
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,F,T] t642 = true := checkShortTree_node_of h643_ok t656_ok t657_ok
private def t627 : ShortTree := SN (some h628) t641 t642
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,F] t627 = true := checkShortTree_node_of h628_ok t641_ok t642_ok
private def t658 : ShortTree := PF
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F,T] t658 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t658
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,F] t625 = true := checkShortTree_node_of h626_ok t627_ok t658_ok
private def t659 : ShortTree := PF
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T,T] t659 = true := rfl
private def t623 : ShortTree := SN (some h624) t625 t659
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F,T] t623 = true := checkShortTree_node_of h624_ok t625_ok t659_ok
private def t608 : ShortTree := SN (some h609) t622 t623
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,F] t608 = true := checkShortTree_node_of h609_ok t622_ok t623_ok
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F,T] t660 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t660
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,F] t606 = true := checkShortTree_node_of h607_ok t608_ok t660_ok
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T,T] t661 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t661
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T,T] t604 = true := checkShortTree_node_of h605_ok t606_ok t661_ok
private def t466 : ShortTree := SN (some h467) t480 t604
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F,T] t466 = true := checkShortTree_node_of h467_ok t480_ok t604_ok
private def t451 : ShortTree := SN (some h452) t465 t466
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,F] t451 = true := checkShortTree_node_of h452_ok t465_ok t466_ok
private def t662 : ShortTree := (PL 2 1)
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F,T] t662 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t662
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t662_ok
private def t663 : ShortTree := (PL 2 1)
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T,T] t663 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t663
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [T] t447 = true := checkShortTree_node_of h448_ok t449_ok t663_ok
private def t62 : ShortTree := SN none t63 t447
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_2009 3 T [] t62 = true := checkShortTree_node_of rfl t63_ok t447_ok
private theorem st_2009_ok : ∃ st mv, certSigmaS1Tbl.get 2009 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2009) (mv := MF 3 T (LS (SW 2327 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t62) rfl (checkSigmaMove_freeze_of rfl rfl t62_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 2342 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2010 sl0 = true := rfl

private def st_2011 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def t664 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 2344 0 1 0 0 [0,1,3,2,4,5,6,7]))) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 8)) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)) (PL 8 0))
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_2011 2 T [] t664 = true := rfl
private theorem st_2011_ok : ∃ st mv, certSigmaS1Tbl.get 2011 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2011) (mv := MF 2 T (LS (SW 2343 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t664) rfl (checkSigmaMove_freeze_of rfl rfl t664_ok)

private def st_2012 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T])] 3)
private def h667 : HereWit := (DF 8)
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_2012 2 [F] h667 = true := rfl
private def h669 : HereWit := (DF 8)
private theorem h669_ok : checkHereWit certSigmaS1Tbl st_2012 2 [F,F] h669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,F,F] t670 = true := rfl
private def h672 : HereWit := (DF 8)
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_2012 2 [F,F,T] h672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2346 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF) PF))) PF) PF)))
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,F,T,F] t673 = true := rfl
private def t674 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2347 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 2348 0 1 0 0 [0,1,3,2,4,5,6,7])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,F,T,T] t674 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t674
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,F,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t674_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,F] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t675 : ShortTree := (PL 8 0)
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F,T] t675 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t675
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [F] t666 = true := checkShortTree_node_of h667_ok t668_ok t675_ok
private def t676 : ShortTree := (PL 8 0)
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [T] t676 = true := rfl
private def t665 : ShortTree := SN none t666 t676
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_2012 2 T [] t665 = true := checkShortTree_node_of rfl t666_ok t676_ok
private theorem st_2012_ok : ∃ st mv, certSigmaS1Tbl.get 2012 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2012) (mv := MF 2 T (LS (SW 2345 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t665) rfl (checkSigmaMove_freeze_of rfl rfl t665_ok)

private def st_2013 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 1)
private def h679 : HereWit := (DF 5)
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_2013 1 [F] h679 = true := rfl
private def h681 : HereWit := (DF 5)
private theorem h681_ok : checkHereWit certSigmaS1Tbl st_2013 1 [F,F] h681 = true := rfl
private def t682 : ShortTree := PF
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,F,F] t682 = true := rfl
private def h684 : HereWit := (DF 5)
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_2013 1 [F,F,T] h684 = true := rfl
private def t685 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,F,T,F] t685 = true := rfl
private def t686 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (HS (SW 2350 0 0 0 0 [0,1,2,3,4])))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,F,T,T] t686 = true := rfl
private def t683 : ShortTree := SN (some h684) t685 t686
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,F,T] t683 = true := checkShortTree_node_of h684_ok t685_ok t686_ok
private def t680 : ShortTree := SN (some h681) t682 t683
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t683_ok
private def t687 : ShortTree := (PL 5 0)
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F,T] t687 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t687
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [F] t678 = true := checkShortTree_node_of h679_ok t680_ok t687_ok
private def t688 : ShortTree := (PL 5 0)
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [T] t688 = true := rfl
private def t677 : ShortTree := SN none t678 t688
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_2013 1 T [] t677 = true := checkShortTree_node_of rfl t678_ok t688_ok
private theorem st_2013_ok : ∃ st mv, certSigmaS1Tbl.get 2013 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2013) (mv := MF 1 T (LS (SW 2349 0 1 0 0 [0,1,2,3,4,5,6])) t677) rfl (checkSigmaMove_freeze_of rfl rfl t677_ok)

private def st_2014 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t690 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_2014 0 F [F] t690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_2014 0 F [T] t691 = true := rfl
private def t689 : ShortTree := SN none t690 t691
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_2014 0 F [] t689 = true := checkShortTree_node_of rfl t690_ok t691_ok
private theorem st_2014_ok : ∃ st mv, certSigmaS1Tbl.get 2014 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2014) (mv := MF 0 F (LS (SW 2351 0 0 0 0 [0,1,2])) t689) rfl (checkSigmaMove_freeze_of rfl rfl t689_ok)

private def st_2015 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 1)
private def h694 : HereWit := (DF 5)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_2015 1 [F] h694 = true := rfl
private def h696 : HereWit := (DF 5)
private theorem h696_ok : checkHereWit certSigmaS1Tbl st_2015 1 [F,F] h696 = true := rfl
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,F,F] t697 = true := rfl
private def h699 : HereWit := (DF 5)
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_2015 1 [F,F,T] h699 = true := rfl
private def t700 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 2353 0 0 0 0 [0,1,2,4,3]))) PF) PF))) PF) PF)))
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,F,T,F] t700 = true := rfl
private def t701 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 6))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,F,T,T] t701 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t702 : ShortTree := (PL 5 0)
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F,T] t702 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t702
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [F] t693 = true := checkShortTree_node_of h694_ok t695_ok t702_ok
private def t703 : ShortTree := (PL 5 0)
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [T] t703 = true := rfl
private def t692 : ShortTree := SN none t693 t703
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_2015 1 T [] t692 = true := checkShortTree_node_of rfl t693_ok t703_ok
private theorem st_2015_ok : ∃ st mv, certSigmaS1Tbl.get 2015 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2015) (mv := MF 1 T (LS (SW 2352 0 1 0 0 [0,1,2,3,4,5,6])) t692) rfl (checkSigmaMove_freeze_of rfl rfl t692_ok)

private def st_2016 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t705 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (HS (SW 2355 0 0 0 0 [0,1,2,4,3]))) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 2356 0 0 0 0 [0,1,2,4,3]))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_2016 1 F [F] t705 = true := rfl
private def t706 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_2016 1 F [T] t706 = true := rfl
private def t704 : ShortTree := SN none t705 t706
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_2016 1 F [] t704 = true := checkShortTree_node_of rfl t705_ok t706_ok
private theorem st_2016_ok : ∃ st mv, certSigmaS1Tbl.get 2016 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2016) (mv := MF 1 F (LS (SW 2354 0 1 0 0 [0,1,2,3,4,5,6])) t704) rfl (checkSigmaMove_freeze_of rfl rfl t704_ok)

private def st_2017 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 3)
private def t707 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2358 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_2017 2 T [] t707 = true := rfl
private theorem st_2017_ok : ∃ st mv, certSigmaS1Tbl.get 2017 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2017) (mv := MF 2 T (LS (SW 2357 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t707) rfl (checkSigmaMove_freeze_of rfl rfl t707_ok)

private def sl1 : List SigmaMove := [
  (MF 1 T (LS (SW 2359 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2018 sl1 = true := rfl

private def st_2019 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def h710 : HereWit := (DF 8)
private theorem h710_ok : checkHereWit certSigmaS1Tbl st_2019 2 [F] h710 = true := rfl
private def h712 : HereWit := (DF 8)
private theorem h712_ok : checkHereWit certSigmaS1Tbl st_2019 2 [F,F] h712 = true := rfl
private def t713 : ShortTree := PF
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,F,F] t713 = true := rfl
private def h715 : HereWit := (DF 8)
private theorem h715_ok : checkHereWit certSigmaS1Tbl st_2019 2 [F,F,T] h715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2361 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,F,T,F] t716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (HS (SW 2362 0 1 0 0 [0,1,3,2,4,5,6,7])))) (PL 8 0))) PF) PF)) PF) PF)
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,F,T,T] t717 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t717
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,F,T] t714 = true := checkShortTree_node_of h715_ok t716_ok t717_ok
private def t711 : ShortTree := SN (some h712) t713 t714
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,F] t711 = true := checkShortTree_node_of h712_ok t713_ok t714_ok
private def t718 : ShortTree := (PL 8 0)
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F,T] t718 = true := rfl
private def t709 : ShortTree := SN (some h710) t711 t718
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [F] t709 = true := checkShortTree_node_of h710_ok t711_ok t718_ok
private def t719 : ShortTree := (PL 8 0)
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [T] t719 = true := rfl
private def t708 : ShortTree := SN none t709 t719
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_2019 2 T [] t708 = true := checkShortTree_node_of rfl t709_ok t719_ok
private theorem st_2019_ok : ∃ st mv, certSigmaS1Tbl.get 2019 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2019) (mv := MF 2 T (LS (SW 2360 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t708) rfl (checkSigmaMove_freeze_of rfl rfl t708_ok)

private def st_2020 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t721 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_2020 1 F [F] t721 = true := rfl
private def t722 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 2364 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_2020 1 F [T] t722 = true := rfl
private def t720 : ShortTree := SN none t721 t722
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_2020 1 F [] t720 = true := checkShortTree_node_of rfl t721_ok t722_ok
private theorem st_2020_ok : ∃ st mv, certSigmaS1Tbl.get 2020 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2020) (mv := MF 1 F (LS (SW 2363 0 1 0 0 [0,1,2,3,4,5,6])) t720) rfl (checkSigmaMove_freeze_of rfl rfl t720_ok)

private def st_2021 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 3)
private def h725 : HereWit := (DF 8)
private theorem h725_ok : checkHereWit certSigmaS1Tbl st_2021 2 [F] h725 = true := rfl
private def h727 : HereWit := (DF 8)
private theorem h727_ok : checkHereWit certSigmaS1Tbl st_2021 2 [F,F] h727 = true := rfl
private def t728 : ShortTree := PF
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,F,F] t728 = true := rfl
private def h730 : HereWit := (DF 8)
private theorem h730_ok : checkHereWit certSigmaS1Tbl st_2021 2 [F,F,T] h730 = true := rfl
private def t731 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2366 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (HS (SW 2367 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2368 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF) PF))) PF) PF)))
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,F,T,F] t731 = true := rfl
private def t732 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) PF (SL (DF 8))) (PL 8 0))) PF) PF)) PF) PF)
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,F,T,T] t732 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t732
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,F,T] t729 = true := checkShortTree_node_of h730_ok t731_ok t732_ok
private def t726 : ShortTree := SN (some h727) t728 t729
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t729_ok
private def t733 : ShortTree := (PL 8 0)
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F,T] t733 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t733
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [F] t724 = true := checkShortTree_node_of h725_ok t726_ok t733_ok
private def t734 : ShortTree := (PL 8 0)
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [T] t734 = true := rfl
private def t723 : ShortTree := SN none t724 t734
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_2021 2 T [] t723 = true := checkShortTree_node_of rfl t724_ok t734_ok
private theorem st_2021_ok : ∃ st mv, certSigmaS1Tbl.get 2021 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2021) (mv := MF 2 T (LS (SW 2365 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def st_2022 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def h737 : HereWit := (DF 8)
private theorem h737_ok : checkHereWit certSigmaS1Tbl st_2022 2 [F] h737 = true := rfl
private def h739 : HereWit := (DF 8)
private theorem h739_ok : checkHereWit certSigmaS1Tbl st_2022 2 [F,F] h739 = true := rfl
private def t740 : ShortTree := PF
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,F,F] t740 = true := rfl
private def h742 : HereWit := (DF 8)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_2022 2 [F,F,T] h742 = true := rfl
private def t743 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (HS (SW 2370 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2371 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF) PF))) PF) PF)))
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,F,T,F] t743 = true := rfl
private def t744 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2372 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,F,T,T] t744 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,F,T] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,F] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t745 : ShortTree := (PL 8 0)
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F,T] t745 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t745
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [F] t736 = true := checkShortTree_node_of h737_ok t738_ok t745_ok
private def t746 : ShortTree := (PL 8 0)
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [T] t746 = true := rfl
private def t735 : ShortTree := SN none t736 t746
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_2022 2 T [] t735 = true := checkShortTree_node_of rfl t736_ok t746_ok
private theorem st_2022_ok : ∃ st mv, certSigmaS1Tbl.get 2022 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2022) (mv := MF 2 T (LS (SW 2369 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t735) rfl (checkSigmaMove_freeze_of rfl rfl t735_ok)

private def st_2023 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F])] 3)
private def h749 : HereWit := (DF 8)
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_2023 2 [F] h749 = true := rfl
private def h751 : HereWit := (DF 8)
private theorem h751_ok : checkHereWit certSigmaS1Tbl st_2023 2 [F,F] h751 = true := rfl
private def t752 : ShortTree := PF
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [F,F,F] t752 = true := rfl
private def h754 : HereWit := (DF 8)
private theorem h754_ok : checkHereWit certSigmaS1Tbl st_2023 2 [T,F,F] h754 = true := rfl
private def t755 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2374 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SL (DF 8)) PF) (SN (some (DF 3)) (SL (HS (SW 2375 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF))) PF) PF))) PF)
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [F,T,F,F] t755 = true := rfl
private def t756 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2376 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [T,T,F,F] t756 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [T,F,F] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [F,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t757 : ShortTree := (PR 8 0)
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [T,F] t757 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t757
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [F] t748 = true := checkShortTree_node_of h749_ok t750_ok t757_ok
private def t758 : ShortTree := (PR 8 0)
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [T] t758 = true := rfl
private def t747 : ShortTree := SN none t748 t758
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_2023 2 F [] t747 = true := checkShortTree_node_of rfl t748_ok t758_ok
private theorem st_2023_ok : ∃ st mv, certSigmaS1Tbl.get 2023 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2023) (mv := MF 2 F (LS (SW 2373 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t747) rfl (checkSigmaMove_freeze_of rfl rfl t747_ok)

private def st_2024 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 1)
private def h761 : HereWit := (DF 5)
private theorem h761_ok : checkHereWit certSigmaS1Tbl st_2024 1 [F] h761 = true := rfl
private def h763 : HereWit := (DF 5)
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_2024 1 [F,F] h763 = true := rfl
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [F,F,F] t764 = true := rfl
private def h766 : HereWit := (DF 5)
private theorem h766_ok : checkHereWit certSigmaS1Tbl st_2024 1 [T,F,F] h766 = true := rfl
private def t767 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (HS (SW 2378 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) PF)
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [F,T,F,F] t767 = true := rfl
private def t768 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 6))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [T,T,F,F] t768 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [T,F,F] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [F,F] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t769 : ShortTree := (PR 5 0)
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [T,F] t769 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t769
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [F] t760 = true := checkShortTree_node_of h761_ok t762_ok t769_ok
private def t770 : ShortTree := (PR 5 0)
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [T] t770 = true := rfl
private def t759 : ShortTree := SN none t760 t770
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_2024 1 F [] t759 = true := checkShortTree_node_of rfl t760_ok t770_ok
private theorem st_2024_ok : ∃ st mv, certSigmaS1Tbl.get 2024 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2024) (mv := MF 1 F (LS (SW 2377 0 1 0 0 [0,1,2,3,4,5,6])) t759) rfl (checkSigmaMove_freeze_of rfl rfl t759_ok)

private def st_2025 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h773 : HereWit := (DF 5)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_2025 1 [F] h773 = true := rfl
private def h775 : HereWit := (DF 5)
private theorem h775_ok : checkHereWit certSigmaS1Tbl st_2025 1 [F,F] h775 = true := rfl
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [F,F,F] t776 = true := rfl
private def h778 : HereWit := (DF 5)
private theorem h778_ok : checkHereWit certSigmaS1Tbl st_2025 1 [T,F,F] h778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [F,T,F,F] t779 = true := rfl
private def t780 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2380 0 0 0 0 [0,1,2,3,4])))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [T,T,F,F] t780 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [T,F,F] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [F,F] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t781 : ShortTree := (PR 5 0)
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [T,F] t781 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t781
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [F] t772 = true := checkShortTree_node_of h773_ok t774_ok t781_ok
private def t782 : ShortTree := (PR 5 0)
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [T] t782 = true := rfl
private def t771 : ShortTree := SN none t772 t782
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_2025 1 F [] t771 = true := checkShortTree_node_of rfl t772_ok t782_ok
private theorem st_2025_ok : ∃ st mv, certSigmaS1Tbl.get 2025 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2025) (mv := MF 1 F (LS (SW 2379 0 1 0 0 [0,1,2,3,4,5,6])) t771) rfl (checkSigmaMove_freeze_of rfl rfl t771_ok)

private def st_2026 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h785 : HereWit := (DF 0)
private theorem h785_ok : checkHereWit certSigmaS1Tbl st_2026 0 [F] h785 = true := rfl
private def h787 : HereWit := (DF 0)
private theorem h787_ok : checkHereWit certSigmaS1Tbl st_2026 0 [F,F] h787 = true := rfl
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [F,F,F] t788 = true := rfl
private def h790 : HereWit := (DF 0)
private theorem h790_ok : checkHereWit certSigmaS1Tbl st_2026 0 [T,F,F] h790 = true := rfl
private def t791 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [F,T,F,F] t791 = true := rfl
private def t792 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [T,T,F,F] t792 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t792
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [T,F,F] t789 = true := checkShortTree_node_of h790_ok t791_ok t792_ok
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [F,F] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def t793 : ShortTree := (PR 0 0)
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [T,F] t793 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t793
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [F] t784 = true := checkShortTree_node_of h785_ok t786_ok t793_ok
private def t794 : ShortTree := (PR 0 0)
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [T] t794 = true := rfl
private def t783 : ShortTree := SN none t784 t794
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_2026 0 F [] t783 = true := checkShortTree_node_of rfl t784_ok t794_ok
private theorem st_2026_ok : ∃ st mv, certSigmaS1Tbl.get 2026 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2026) (mv := MF 0 F (LS (SW 2381 0 0 0 0 [0,1,2])) t783) rfl (checkSigmaMove_freeze_of rfl rfl t783_ok)

private def st_2027 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h797 : HereWit := (DF 5)
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_2027 1 [F] h797 = true := rfl
private def h799 : HereWit := (DF 5)
private theorem h799_ok : checkHereWit certSigmaS1Tbl st_2027 1 [F,F] h799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [F,F,F] t800 = true := rfl
private def h802 : HereWit := (DF 5)
private theorem h802_ok : checkHereWit certSigmaS1Tbl st_2027 1 [T,F,F] h802 = true := rfl
private def t803 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (HS (SW 2383 0 0 0 0 [0,1,2,4,3]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (HS (SW 2384 0 0 0 0 [0,1,2,4,3]))) PF))) PF) PF))) PF)
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [F,T,F,F] t803 = true := rfl
private def t804 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [T,T,F,F] t804 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t804
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [T,F,F] t801 = true := checkShortTree_node_of h802_ok t803_ok t804_ok
private def t798 : ShortTree := SN (some h799) t800 t801
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [F,F] t798 = true := checkShortTree_node_of h799_ok t800_ok t801_ok
private def t805 : ShortTree := (PR 5 0)
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [T,F] t805 = true := rfl
private def t796 : ShortTree := SN (some h797) t798 t805
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [F] t796 = true := checkShortTree_node_of h797_ok t798_ok t805_ok
private def t806 : ShortTree := (PR 5 0)
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [T] t806 = true := rfl
private def t795 : ShortTree := SN none t796 t806
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_2027 1 F [] t795 = true := checkShortTree_node_of rfl t796_ok t806_ok
private theorem st_2027_ok : ∃ st mv, certSigmaS1Tbl.get 2027 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2027) (mv := MF 1 F (LS (SW 2382 0 1 0 0 [0,1,2,3,4,5,6])) t795) rfl (checkSigmaMove_freeze_of rfl rfl t795_ok)

private def st_2028 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F])] 3)
private def t807 : ShortTree := (SN none (SN (some (DF 8)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2386 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SL (DF 8)) PF) (SN (some (DF 3)) (SL (DF 8)) PF))) PF) PF))) PF) (PR 8 0))) (PR 8 0)) (PR 8 0))
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_2028 2 F [] t807 = true := rfl
private theorem st_2028_ok : ∃ st mv, certSigmaS1Tbl.get 2028 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2028) (mv := MF 2 F (LS (SW 2385 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t807) rfl (checkSigmaMove_freeze_of rfl rfl t807_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 2387 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 4 1)) (PL 4 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2029 sl2 = true := rfl

private def st_2030 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 3)
private def h810 : HereWit := (DF 8)
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_2030 2 [F] h810 = true := rfl
private def h812 : HereWit := (DF 8)
private theorem h812_ok : checkHereWit certSigmaS1Tbl st_2030 2 [F,F] h812 = true := rfl
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [F,F,F] t813 = true := rfl
private def h815 : HereWit := (DF 8)
private theorem h815_ok : checkHereWit certSigmaS1Tbl st_2030 2 [T,F,F] h815 = true := rfl
private def t816 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (DF 8)) PF))) PF) PF))) PF)
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [F,T,F,F] t816 = true := rfl
private def t817 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2389 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (HS (SW 2390 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [T,T,F,F] t817 = true := rfl
private def t814 : ShortTree := SN (some h815) t816 t817
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [T,F,F] t814 = true := checkShortTree_node_of h815_ok t816_ok t817_ok
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [F,F] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t818 : ShortTree := (PR 8 0)
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [T,F] t818 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t818
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [F] t809 = true := checkShortTree_node_of h810_ok t811_ok t818_ok
private def t819 : ShortTree := (PR 8 0)
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [T] t819 = true := rfl
private def t808 : ShortTree := SN none t809 t819
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_2030 2 F [] t808 = true := checkShortTree_node_of rfl t809_ok t819_ok
private theorem st_2030_ok : ∃ st mv, certSigmaS1Tbl.get 2030 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2030) (mv := MF 2 F (LS (SW 2388 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t808) rfl (checkSigmaMove_freeze_of rfl rfl t808_ok)

private def st_2031 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h822 : HereWit := (DF 5)
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_2031 1 [F] h822 = true := rfl
private def h824 : HereWit := (DF 5)
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_2031 1 [F,F] h824 = true := rfl
private def t825 : ShortTree := PF
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [F,F,F] t825 = true := rfl
private def h827 : HereWit := (DF 5)
private theorem h827_ok : checkHereWit certSigmaS1Tbl st_2031 1 [T,F,F] h827 = true := rfl
private def t828 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [F,T,F,F] t828 = true := rfl
private def t829 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 2392 0 0 0 0 [0,1,4,2,3]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [T,T,F,F] t829 = true := rfl
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [T,F,F] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [F,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t830 : ShortTree := (PR 5 0)
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [T,F] t830 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t830
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [F] t821 = true := checkShortTree_node_of h822_ok t823_ok t830_ok
private def t831 : ShortTree := (PR 5 0)
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [T] t831 = true := rfl
private def t820 : ShortTree := SN none t821 t831
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_2031 1 F [] t820 = true := checkShortTree_node_of rfl t821_ok t831_ok
private theorem st_2031_ok : ∃ st mv, certSigmaS1Tbl.get 2031 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2031) (mv := MF 1 F (LS (SW 2391 0 1 0 0 [0,1,2,3,4,5,6])) t820) rfl (checkSigmaMove_freeze_of rfl rfl t820_ok)

private def st_2032 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F])] 3)
private def t833 : ShortTree := (PL 8 0)
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [F] t833 = true := rfl
private def h835 : HereWit := (DF 3)
private theorem h835_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T] h835 = true := rfl
private def h837 : HereWit := (DF 3)
private theorem h837_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T,F] h837 = true := rfl
private def h839 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T,F,F] h839 = true := rfl
private def t840 : ShortTree := PF
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,F] t840 = true := rfl
private def h842 : HereWit := (DF 8)
private theorem h842_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T,F,F,T] h842 = true := rfl
private def t843 : ShortTree := (PL 8 0)
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,F] t843 = true := rfl
private def h845 : HereWit := (DF 3)
private theorem h845_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T,F,F,T,T] h845 = true := rfl
private def h847 : HereWit := (DF 3)
private theorem h847_ok : checkHereWit certSigmaS1Tbl st_2032 2 [T,F,F,T,T,F] h847 = true := rfl
private def t848 : ShortTree := (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 8)) (SL (HS (SW 2394 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SL (DF 3)))) PF) PF))
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,T,F,F] t848 = true := rfl
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,T,F,T] t849 = true := rfl
private def t846 : ShortTree := SN (some h847) t848 t849
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,T,F] t846 = true := checkShortTree_node_of h847_ok t848_ok t849_ok
private def t850 : ShortTree := PF
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,T,T] t850 = true := rfl
private def t844 : ShortTree := SN (some h845) t846 t850
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T,T] t844 = true := checkShortTree_node_of h845_ok t846_ok t850_ok
private def t841 : ShortTree := SN (some h842) t843 t844
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F,T] t841 = true := checkShortTree_node_of h842_ok t843_ok t844_ok
private def t838 : ShortTree := SN (some h839) t840 t841
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,F] t838 = true := checkShortTree_node_of h839_ok t840_ok t841_ok
private def t851 : ShortTree := (PL 3 1)
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F,T] t851 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t851
private theorem t836_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,F] t836 = true := checkShortTree_node_of h837_ok t838_ok t851_ok
private def t852 : ShortTree := (PL 3 1)
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T,T] t852 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t852
private theorem t834_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [T] t834 = true := checkShortTree_node_of h835_ok t836_ok t852_ok
private def t832 : ShortTree := SN none t833 t834
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_2032 2 T [] t832 = true := checkShortTree_node_of rfl t833_ok t834_ok
private theorem st_2032_ok : ∃ st mv, certSigmaS1Tbl.get 2032 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2032) (mv := MF 2 T (LS (SW 2393 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t832) rfl (checkSigmaMove_freeze_of rfl rfl t832_ok)

private def sl3 : List SigmaMove := [
  (MF 1 F (LS (SW 2395 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2033 sl3 = true := rfl

private def st_2034 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 3)
private def h855 : HereWit := (DF 8)
private theorem h855_ok : checkHereWit certSigmaS1Tbl st_2034 2 [F] h855 = true := rfl
private def h857 : HereWit := (DF 8)
private theorem h857_ok : checkHereWit certSigmaS1Tbl st_2034 2 [F,F] h857 = true := rfl
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [F,F,F] t858 = true := rfl
private def h860 : HereWit := (DF 8)
private theorem h860_ok : checkHereWit certSigmaS1Tbl st_2034 2 [T,F,F] h860 = true := rfl
private def t861 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (HS (SW 2397 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) PF) PF))) PF)
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [F,T,F,F] t861 = true := rfl
private def t862 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2398 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2399 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [T,T,F,F] t862 = true := rfl
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [T,F,F] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t856 : ShortTree := SN (some h857) t858 t859
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [F,F] t856 = true := checkShortTree_node_of h857_ok t858_ok t859_ok
private def t863 : ShortTree := (PR 8 0)
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [T,F] t863 = true := rfl
private def t854 : ShortTree := SN (some h855) t856 t863
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [F] t854 = true := checkShortTree_node_of h855_ok t856_ok t863_ok
private def t864 : ShortTree := (PR 8 0)
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [T] t864 = true := rfl
private def t853 : ShortTree := SN none t854 t864
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_2034 2 F [] t853 = true := checkShortTree_node_of rfl t854_ok t864_ok
private theorem st_2034_ok : ∃ st mv, certSigmaS1Tbl.get 2034 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2034) (mv := MF 2 F (LS (SW 2396 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t853) rfl (checkSigmaMove_freeze_of rfl rfl t853_ok)

private def st_2035 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def h867 : HereWit := (DF 8)
private theorem h867_ok : checkHereWit certSigmaS1Tbl st_2035 2 [F] h867 = true := rfl
private def h869 : HereWit := (DF 8)
private theorem h869_ok : checkHereWit certSigmaS1Tbl st_2035 2 [F,F] h869 = true := rfl
private def t870 : ShortTree := PF
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [F,F,F] t870 = true := rfl
private def h872 : HereWit := (DF 8)
private theorem h872_ok : checkHereWit certSigmaS1Tbl st_2035 2 [T,F,F] h872 = true := rfl
private def t873 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2401 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SL (HS (SW 2402 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF))) PF) PF))) PF)
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [F,T,F,F] t873 = true := rfl
private def t874 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2403 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [T,T,F,F] t874 = true := rfl
private def t871 : ShortTree := SN (some h872) t873 t874
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [T,F,F] t871 = true := checkShortTree_node_of h872_ok t873_ok t874_ok
private def t868 : ShortTree := SN (some h869) t870 t871
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [F,F] t868 = true := checkShortTree_node_of h869_ok t870_ok t871_ok
private def t875 : ShortTree := (PR 8 0)
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [T,F] t875 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t875
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [F] t866 = true := checkShortTree_node_of h867_ok t868_ok t875_ok
private def t876 : ShortTree := (PR 8 0)
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [T] t876 = true := rfl
private def t865 : ShortTree := SN none t866 t876
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_2035 2 F [] t865 = true := checkShortTree_node_of rfl t866_ok t876_ok
private theorem st_2035_ok : ∃ st mv, certSigmaS1Tbl.get 2035 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2035) (mv := MF 2 F (LS (SW 2400 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t865) rfl (checkSigmaMove_freeze_of rfl rfl t865_ok)

private def st_2036 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F])] 3)
private def t877 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 2405 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 8)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 8 0))
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_2036 2 F [] t877 = true := rfl
private theorem st_2036_ok : ∃ st mv, certSigmaS1Tbl.get 2036 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2036) (mv := MF 2 F (LS (SW 2404 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t877) rfl (checkSigmaMove_freeze_of rfl rfl t877_ok)

theorem sigmaS1P24_ok :
    ∀ i, 2006 ≤ i → i < 2037 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2021
  · 
    by_cases h1 : i < 2013
    · 
      by_cases h2 : i < 2009
      · 
        by_cases h3 : i < 2007
        · exact (by omega : 2006 = i) ▸ st_2006_ok
        · 
          by_cases h4 : i < 2008
          · exact (by omega : 2007 = i) ▸ st_2007_ok
          · exact (by omega : 2008 = i) ▸ st_2008_ok
      · 
        by_cases h5 : i < 2011
        · 
          by_cases h6 : i < 2010
          · exact (by omega : 2009 = i) ▸ st_2009_ok
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2011; omega)
        · 
          by_cases h7 : i < 2012
          · exact (by omega : 2011 = i) ▸ st_2011_ok
          · exact (by omega : 2012 = i) ▸ st_2012_ok
    · 
      by_cases h8 : i < 2017
      · 
        by_cases h9 : i < 2015
        · 
          by_cases h10 : i < 2014
          · exact (by omega : 2013 = i) ▸ st_2013_ok
          · exact (by omega : 2014 = i) ▸ st_2014_ok
        · 
          by_cases h11 : i < 2016
          · exact (by omega : 2015 = i) ▸ st_2015_ok
          · exact (by omega : 2016 = i) ▸ st_2016_ok
      · 
        by_cases h12 : i < 2019
        · 
          by_cases h13 : i < 2018
          · exact (by omega : 2017 = i) ▸ st_2017_ok
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2019; omega)
        · 
          by_cases h14 : i < 2020
          · exact (by omega : 2019 = i) ▸ st_2019_ok
          · exact (by omega : 2020 = i) ▸ st_2020_ok
  · 
    by_cases h15 : i < 2029
    · 
      by_cases h16 : i < 2025
      · 
        by_cases h17 : i < 2023
        · 
          by_cases h18 : i < 2022
          · exact (by omega : 2021 = i) ▸ st_2021_ok
          · exact (by omega : 2022 = i) ▸ st_2022_ok
        · 
          by_cases h19 : i < 2024
          · exact (by omega : 2023 = i) ▸ st_2023_ok
          · exact (by omega : 2024 = i) ▸ st_2024_ok
      · 
        by_cases h20 : i < 2027
        · 
          by_cases h21 : i < 2026
          · exact (by omega : 2025 = i) ▸ st_2025_ok
          · exact (by omega : 2026 = i) ▸ st_2026_ok
        · 
          by_cases h22 : i < 2028
          · exact (by omega : 2027 = i) ▸ st_2027_ok
          · exact (by omega : 2028 = i) ▸ st_2028_ok
    · 
      by_cases h23 : i < 2033
      · 
        by_cases h24 : i < 2031
        · 
          by_cases h25 : i < 2030
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2030; omega)
          · exact (by omega : 2030 = i) ▸ st_2030_ok
        · 
          by_cases h26 : i < 2032
          · exact (by omega : 2031 = i) ▸ st_2031_ok
          · exact (by omega : 2032 = i) ▸ st_2032_ok
      · 
        by_cases h27 : i < 2035
        · 
          by_cases h28 : i < 2034
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2034; omega)
          · exact (by omega : 2034 = i) ▸ st_2034_ok
        · 
          by_cases h29 : i < 2036
          · exact (by omega : 2035 = i) ▸ st_2035_ok
          · exact (by omega : 2036 = i) ▸ st_2036_ok

end SigmaS1P24

end XYXAvoid
