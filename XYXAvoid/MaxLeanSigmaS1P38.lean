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
# Pure-Kernel `W_sigma` Verification Part 38 for `S1` (states 2680..2828)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P38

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

private def st_2680 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T])] 0)
private def t1 : ShortTree := (SN (some (HS (SW 2690 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2791 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [F] t1 = true := rfl
private def h3 : HereWit := (DF 0)
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_2680 0 [T] h3 = true := rfl
private def h5 : HereWit := (DF 0)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_2680 0 [F,T] h5 = true := rfl
private def h7 : HereWit := (HS (SW 2792 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_2680 0 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [F,F,F,T] t8 = true := rfl
private def h10 : HereWit := (DF 0)
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_2680 0 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2793 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [F,T,F,F,T] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [T,T,F,F,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PR 0 0)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PR 0 0)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2680 0 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_2680_ok : ∃ st mv, certSigmaS1Tbl.get 2680 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2680) (mv := MF 0 F (LS (SW 2790 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2681 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t15 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 1)) (PR 1 1))
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_2681 0 F [] t15 = true := rfl
private theorem st_2681_ok : ∃ st mv, certSigmaS1Tbl.get 2681 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2681) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(BP 1 [(DR 4),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 7 1) (PL 4 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2682 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2683 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 4 1) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2685 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 1))),
  (MF 1 T (LD (BS 1 [(DL 6),(DL 6),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)])) (SN none (PL 6 0) (PL 5 0))),
  (MF 1 T (LD (BS 1 [(DL 3),(DL 3),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)])) (SN none (PL 3 0) (PL 2 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2687 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2690 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2692 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2693 sl6 = true := rfl

private def st_2694 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def lst_2694 : SState := ⟨st_2694.frags, setBit4 st_2694.lmask 0⟩
private def d16_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2694 A0 0 T 1 d16_tl = true := rfl
private def d17 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d17_ok : checkDesubTree certSigmaS1Tbl lst_2694 (A0.setS 0 0) d17 = true := rfl
private def d16_l0 : List DesubTree := d17 :: d16_tl
private theorem d16_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2694 A0 0 T 0 d16_l0 = true := checkDesubChildren_cons_of d17_ok d16_tl_ok
private def d16 : DesubTree := BS 0 d16_l0
private theorem d16_ok : checkDesubTree certSigmaS1Tbl lst_2694 A0 d16 = true := checkDesubTree_branchS_of rfl d16_l0_ok
private def h20 : HereWit := (HS (SW 2702 1 0 0 0 [1,0,3,4,2]))
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_2694 0 [F] h20 = true := rfl
private def h22 : HereWit := (DF 0)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_2694 0 [F,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,F,F] t23 = true := rfl
private def h25 : HereWit := (DF 1)
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_2694 0 [F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 2 1) (SN (some (DF 1)) (SN (some (DF 2)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,F,T,F] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,F,T,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := (PL 2 1)
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [F] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := (PL 2 1)
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [T] t29 = true := rfl
private def t18 : ShortTree := SN none t19 t29
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_2694 0 T [] t18 = true := checkShortTree_node_of rfl t19_ok t29_ok
private theorem st_2694_ok : ∃ st mv, certSigmaS1Tbl.get 2694 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2694) (mv := MF 0 T (LD d16) t18) rfl (checkSigmaMove_freeze_of rfl d16_ok t18_ok)

private def st_2695 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t30 : ShortTree := (SN none (PR 1 1) (SN (some (HS (SW 2684 1 0 0 0 [1,0,3,2,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (DF 2)) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_2695 0 F [] t30 = true := rfl
private theorem st_2695_ok : ∃ st mv, certSigmaS1Tbl.get 2695 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2695) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_2696 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,F,T]] [T] [])] 0)
private def lst_2696 : SState := ⟨st_2696.frags, setBit4 st_2696.lmask 1⟩
private def d31_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2696 A0 1 T 1 d31_tl = true := rfl
private def d32 : DesubTree := (BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4)])
private theorem d32_ok : checkDesubTree certSigmaS1Tbl lst_2696 (A0.setS 1 0) d32 = true := rfl
private def d31_l0 : List DesubTree := d32 :: d31_tl
private theorem d31_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2696 A0 1 T 0 d31_l0 = true := checkDesubChildren_cons_of d32_ok d31_tl_ok
private def d31 : DesubTree := BS 1 d31_l0
private theorem d31_ok : checkDesubTree certSigmaS1Tbl lst_2696 A0 d31 = true := checkDesubTree_branchS_of rfl d31_l0_ok
private def t33 : ShortTree := (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 1)) (PR 7 1))
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_2696 1 F [] t33 = true := rfl
private theorem st_2696_ok : ∃ st mv, certSigmaS1Tbl.get 2696 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2696) (mv := MF 1 F (LD d31) t33) rfl (checkSigmaMove_freeze_of rfl d31_ok t33_ok)

private def st_2697 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,F,T]] [T] [])] 0)
private def lst_2697 : SState := ⟨st_2697.frags, setBit4 st_2697.lmask 0⟩
private def d34_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2697 A0 0 T 1 d34_tl = true := rfl
private def d35 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d35_ok : checkDesubTree certSigmaS1Tbl lst_2697 (A0.setS 0 0) d35 = true := rfl
private def d34_l0 : List DesubTree := d35 :: d34_tl
private theorem d34_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2697 A0 0 T 0 d34_l0 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d34 : DesubTree := BS 0 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS1Tbl lst_2697 A0 d34 = true := checkDesubTree_branchS_of rfl d34_l0_ok
private def t36 : ShortTree := (SN none (SN (some (DF 2)) (PR 0 0) (PR 2 1)) (PR 2 1))
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2697 0 F [] t36 = true := rfl
private theorem st_2697_ok : ∃ st mv, certSigmaS1Tbl.get 2697 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2697) (mv := MF 0 F (LD d34) t36) rfl (checkSigmaMove_freeze_of rfl d34_ok t36_ok)

private def st_2698 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1] [] [T,F,F] [T,F])] 0)
private def t37 : ShortTree := (SN none (PR 2 1) (SN (some (HS (SW 2686 1 0 0 0 [1,0,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0)) (PR 1 0)))
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2698 0 F [] t37 = true := rfl
private theorem st_2698_ok : ∃ st mv, certSigmaS1Tbl.get 2698 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2698) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def st_2699 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,F,T] [T,F])] 0)
private def t38 : ShortTree := (SN none (PR 2 1) (SN (some (HS (SW 1924 1 0 0 0 [1,0,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0)) (PR 1 0)))
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_2699 0 F [] t38 = true := rfl
private theorem st_2699_ok : ∃ st mv, certSigmaS1Tbl.get 2699 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2699) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t38) rfl (checkSigmaMove_freeze_of rfl rfl t38_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 3 1) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2700 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 3 1)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 2701 sl8 = true := rfl

private def st_2703 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F])] 0)
private def t40 : ShortTree := (SN (some (DF 0)) (PR 2 1) (PR 0 0))
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [F] t40 = true := rfl
private def h42 : HereWit := (HS (SW 2687 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_2703 0 [T] h42 = true := rfl
private def h44 : HereWit := (DF 0)
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_2703 0 [F,T] h44 = true := rfl
private def h46 : HereWit := (DF 0)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_2703 0 [F,F,T] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [F,F,F,T] t47 = true := rfl
private def h49 : HereWit := (HS (SW 2795 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_2703 0 [T,F,F,T] h49 = true := rfl
private def t50 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [F,T,F,F,T] t50 = true := rfl
private def t51 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [T,T,F,F,T] t51 = true := rfl
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [T,F,F,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t52 : ShortTree := (PR 2 1)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [T,F,T] t52 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t52
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [F,T] t43 = true := checkShortTree_node_of h44_ok t45_ok t52_ok
private def t53 : ShortTree := (PR 0 0)
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [T,T] t53 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t53
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [T] t41 = true := checkShortTree_node_of h42_ok t43_ok t53_ok
private def t39 : ShortTree := SN none t40 t41
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_2703 0 F [] t39 = true := checkShortTree_node_of rfl t40_ok t41_ok
private theorem st_2703_ok : ∃ st mv, certSigmaS1Tbl.get 2703 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2703) (mv := MF 0 F (LS (SW 2794 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t39) rfl (checkSigmaMove_freeze_of rfl rfl t39_ok)

private def st_2704 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t54 : ShortTree := (SN none (SN (some (DF 0)) (PR 1 1) (PR 0 0)) (PR 1 1))
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2704 0 F [] t54 = true := rfl
private theorem st_2704_ok : ∃ st mv, certSigmaS1Tbl.get 2704 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2704) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def sl9 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 6 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 2705 sl9 = true := rfl

private def st_2707 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t55 : ShortTree := (SN none (PR 1 1) (SN (some (HS (SW 2691 1 0 0 0 [0,1,3,2,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) PF))) (PR 1 1)) (PR 0 0)))
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_2707 0 F [] t55 = true := rfl
private theorem st_2707_ok : ∃ st mv, certSigmaS1Tbl.get 2707 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2707) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])) t55) rfl (checkSigmaMove_freeze_of rfl rfl t55_ok)

private def sl10 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (PR 3 2) (PR 4 0)) (PR 7 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 3 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 2708 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 F (LS (SW 2796 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2797 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 2710 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 2711 sl12 = true := rfl

private def st_2712 : SState := (SS [(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 0)
private def t57 : ShortTree := (SN (some (DF 0)) (PL 1 2) (SN (some (DF 0)) (PL 0 1) (SN (some (HS (SW 2799 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2800 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PL 0 1) (PL 1 2)) (PL 1 2))) PF) PF)))
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_2712 0 T [F] t57 = true := rfl
private def t58 : ShortTree := (SN (some (HS (SW 2753 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2801 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PL 1 2) (PL 0 1)) (PL 0 1))) (PL 0 1)) (PL 0 1))
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_2712 0 T [T] t58 = true := rfl
private def t56 : ShortTree := SN none t57 t58
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_2712 0 T [] t56 = true := checkShortTree_node_of rfl t57_ok t58_ok
private theorem st_2712_ok : ∃ st mv, certSigmaS1Tbl.get 2712 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2712) (mv := MF 0 T (LS (SW 2798 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t56) rfl (checkSigmaMove_freeze_of rfl rfl t56_ok)

private def st_2713 : SState := (SS [(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t60 : ShortTree := (PL 8 1)
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [F] t60 = true := rfl
private def h62 : HereWit := (DF 8)
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_2713 2 [T] h62 = true := rfl
private def h64 : HereWit := (DF 8)
private theorem h64_ok : checkHereWit certSigmaS1Tbl st_2713 2 [T,F] h64 = true := rfl
private def h66 : HereWit := (HS (SW 2802 0 1 0 0 [6,0,2,1,7,3,4,5]))
private theorem h66_ok : checkHereWit certSigmaS1Tbl st_2713 2 [T,F,F] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,F,F] t67 = true := rfl
private def h69 : HereWit := (DF 8)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_2713 2 [T,F,F,T] h69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 8)) (PL 2 1) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 8 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,F,T,F] t70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2803 0 1 0 0 [6,0,2,1,7,3,4,5]))) PF (SN (some (DF 2)) (SL (DF 8)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,F,T,T] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,F,T] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t72 : ShortTree := (PL 8 1)
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F,T] t72 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t72
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t72_ok
private def t73 : ShortTree := (PL 8 1)
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T,T] t73 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t73
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [T] t61 = true := checkShortTree_node_of h62_ok t63_ok t73_ok
private def t59 : ShortTree := SN none t60 t61
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_2713 2 T [] t59 = true := checkShortTree_node_of rfl t60_ok t61_ok
private theorem st_2713_ok : ∃ st mv, certSigmaS1Tbl.get 2713 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2713) (mv := MF 2 T (LS (SW 1755 2 0 1 0 [8,6,7,2,0,1,5,3,4])) t59) rfl (checkSigmaMove_freeze_of rfl rfl t59_ok)

private def st_2714 : SState := (SS [(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t75 : ShortTree := (PL 4 1)
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [F] t75 = true := rfl
private def h77 : HereWit := (DF 4)
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_2714 1 [T] h77 = true := rfl
private def h79 : HereWit := (DF 4)
private theorem h79_ok : checkHereWit certSigmaS1Tbl st_2714 1 [T,F] h79 = true := rfl
private def h81 : HereWit := (HS (SW 2805 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_2714 1 [T,F,F] h81 = true := rfl
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,F,F] t82 = true := rfl
private def h84 : HereWit := (DF 4)
private theorem h84_ok : checkHereWit certSigmaS1Tbl st_2714 1 [T,F,F,T] h84 = true := rfl
private def t85 : ShortTree := (SN (some (DF 4)) (PL 1 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,F,T,F] t85 = true := rfl
private def t86 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2806 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 1)) (SL (DF 4)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,F,T,T] t86 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t86
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,F,T] t83 = true := checkShortTree_node_of h84_ok t85_ok t86_ok
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t87 : ShortTree := (PL 4 1)
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F,T] t87 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t87
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t87_ok
private def t88 : ShortTree := (PL 4 1)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T,T] t88 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t88
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [T] t76 = true := checkShortTree_node_of h77_ok t78_ok t88_ok
private def t74 : ShortTree := SN none t75 t76
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_2714 1 T [] t74 = true := checkShortTree_node_of rfl t75_ok t76_ok
private theorem st_2714_ok : ∃ st mv, certSigmaS1Tbl.get 2714 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2714) (mv := MF 1 T (LS (SW 2804 1 0 2 0 [4,3,5,1,0,2,7,6,8])) t74) rfl (checkSigmaMove_freeze_of rfl rfl t74_ok)

private def st_2715 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t90 : ShortTree := (PL 0 1)
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [F] t90 = true := rfl
private def h92 : HereWit := (DF 0)
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_2715 0 [T] h92 = true := rfl
private def h94 : HereWit := (DF 0)
private theorem h94_ok : checkHereWit certSigmaS1Tbl st_2715 0 [T,F] h94 = true := rfl
private def h96 : HereWit := (HS (SW 2808 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_2715 0 [T,F,F] h96 = true := rfl
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,F,F] t97 = true := rfl
private def h99 : HereWit := (DF 0)
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_2715 0 [T,F,F,T] h99 = true := rfl
private def t100 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,F,T,F] t100 = true := rfl
private def t101 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2809 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,F,T,T] t101 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,F,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t102 : ShortTree := (PL 0 1)
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F,T] t102 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t102
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t102_ok
private def t103 : ShortTree := (PL 0 1)
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T,T] t103 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t103
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [T] t91 = true := checkShortTree_node_of h92_ok t93_ok t103_ok
private def t89 : ShortTree := SN none t90 t91
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_2715 0 T [] t89 = true := checkShortTree_node_of rfl t90_ok t91_ok
private theorem st_2715_ok : ∃ st mv, certSigmaS1Tbl.get 2715 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2715) (mv := MF 0 T (LS (SW 2807 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t89) rfl (checkSigmaMove_freeze_of rfl rfl t89_ok)

private def st_2716 : SState := (SS [(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 0)
private def h106 : HereWit := (DF 0)
private theorem h106_ok : checkHereWit certSigmaS1Tbl st_2716 0 [F] h106 = true := rfl
private def t107 : ShortTree := (PR 0 0)
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [F,F] t107 = true := rfl
private def h109 : HereWit := (DF 0)
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_2716 0 [T,F] h109 = true := rfl
private def t110 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 2811 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [F,T,F] t110 = true := rfl
private def h112 : HereWit := (HS (SW 2812 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_2716 0 [T,T,F] h112 = true := rfl
private def h114 : HereWit := (HS (SW 2813 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_2716 0 [F,T,T,F] h114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 2814 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [F,F,T,T,F] t115 = true := rfl
private def t116 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 1))) PF) PF)
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [T,F,T,T,F] t116 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [F,T,T,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [T,T,T,F] t117 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t117
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [T,T,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t117_ok
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [T,F] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [F] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def t118 : ShortTree := (PR 0 1)
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [T] t118 = true := rfl
private def t104 : ShortTree := SN none t105 t118
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_2716 0 F [] t104 = true := checkShortTree_node_of rfl t105_ok t118_ok
private theorem st_2716_ok : ∃ st mv, certSigmaS1Tbl.get 2716 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2716) (mv := MF 0 F (LS (SW 2810 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 2815 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (SN (some (HS (SW 2816 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 1)) (PL 0 1))) PF) PF))) (SN (some (DF 0)) (PL 0 1) (PL 2 2))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 2717 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 2817 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (SN none (SN (some (HS (SW 2739 0 2 0 0 [3,1,0,2,4,5,6,7]))) (PL 1 1) (SN (some (DF 4)) (PL 5 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 5 2) (PL 1 1)) (PL 1 1))) PF) PF))) (PL 4 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 2718 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 2818 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (HS (SW 2740 1 2 0 0 [0,2,3,4,1,6,5,7]))) (PL 0 1) (SN (some (DF 0)) (PL 1 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 2) (PL 0 1)) (PL 0 1))) PF) PF))) (PL 0 1)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 2719 sl15 = true := rfl

private def st_2720 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t119 : ShortTree := (SN none (PL 1 1) (SN (some (HS (SW 2734 1 0 0 0 [1,0,3,4,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))) (PL 2 1)) (PL 2 1)))
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_2720 0 T [] t119 = true := rfl
private theorem st_2720_ok : ∃ st mv, certSigmaS1Tbl.get 2720 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2720) (mv := MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) t119) rfl (checkSigmaMove_freeze_of rfl rfl t119_ok)

private def st_2721 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def lst_2721 : SState := ⟨st_2721.frags, setBit4 st_2721.lmask 1⟩
private def d120_tl : List DesubTree := [(BS 1 [(DL 4),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)])]
private theorem d120_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2721 A0 1 F 3 d120_tl = true := rfl
private def d121 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DG 6 0)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl lst_2721 (A0.setP 1 2) d121 = true := rfl
private def d120_l2 : List DesubTree := d121 :: d120_tl
private theorem d120_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2721 A0 1 F 2 d120_l2 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DR 4)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl lst_2721 (A0.setP 1 1) d122 = true := rfl
private def d120_l1 : List DesubTree := d122 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2721 A0 1 F 1 d120_l1 = true := checkDesubChildren_cons_of d122_ok d120_l2_ok
private def d123 : DesubTree := (DR 4)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl lst_2721 (A0.setP 1 0) d123 = true := rfl
private def d120_l0 : List DesubTree := d123 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2721 A0 1 F 0 d120_l0 = true := checkDesubChildren_cons_of d123_ok d120_l1_ok
private def d120 : DesubTree := BP 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS1Tbl lst_2721 A0 d120 = true := checkDesubTree_branchP_of rfl d120_l0_ok
private def t124 : ShortTree := (SN none (PL 7 1) (SN (some (DF 6)) (PL 6 1) (PL 7 1)))
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_2721 1 T [] t124 = true := rfl
private theorem st_2721_ok : ∃ st mv, certSigmaS1Tbl.get 2721 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2721) (mv := MF 1 T (LD d120) t124) rfl (checkSigmaMove_freeze_of rfl d120_ok t124_ok)

private def st_2722 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def lst_2722 : SState := ⟨st_2722.frags, setBit4 st_2722.lmask 0⟩
private def d125_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d125_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2722 A0 0 F 3 d125_tl = true := rfl
private def d126 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d126_ok : checkDesubTree certSigmaS1Tbl lst_2722 (A0.setP 0 2) d126 = true := rfl
private def d125_l2 : List DesubTree := d126 :: d125_tl
private theorem d125_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2722 A0 0 F 2 d125_l2 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d127 : DesubTree := (DR 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl lst_2722 (A0.setP 0 1) d127 = true := rfl
private def d125_l1 : List DesubTree := d127 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2722 A0 0 F 1 d125_l1 = true := checkDesubChildren_cons_of d127_ok d125_l2_ok
private def d128 : DesubTree := (DR 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl lst_2722 (A0.setP 0 0) d128 = true := rfl
private def d125_l0 : List DesubTree := d128 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2722 A0 0 F 0 d125_l0 = true := checkDesubChildren_cons_of d128_ok d125_l1_ok
private def d125 : DesubTree := BP 0 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS1Tbl lst_2722 A0 d125 = true := checkDesubTree_branchP_of rfl d125_l0_ok
private def t129 : ShortTree := (SN none (PL 2 1) (SN (some (DF 1)) (PL 1 1) (PL 2 1)))
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_2722 0 T [] t129 = true := rfl
private theorem st_2722_ok : ∃ st mv, certSigmaS1Tbl.get 2722 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2722) (mv := MF 0 T (LD d125) t129) rfl (checkSigmaMove_freeze_of rfl d125_ok t129_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 2723 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 2724 sl17 = true := rfl

private def st_2725 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 0)
private def lst_2725 : SState := ⟨st_2725.frags, setBit4 st_2725.lmask 0⟩
private def d130_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d130_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2725 A0 0 F 3 d130_tl = true := rfl
private def d131 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d131_ok : checkDesubTree certSigmaS1Tbl lst_2725 (A0.setP 0 2) d131 = true := rfl
private def d130_l2 : List DesubTree := d131 :: d130_tl
private theorem d130_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2725 A0 0 F 2 d130_l2 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d132 : DesubTree := (DR 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl lst_2725 (A0.setP 0 1) d132 = true := rfl
private def d130_l1 : List DesubTree := d132 :: d130_l2
private theorem d130_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2725 A0 0 F 1 d130_l1 = true := checkDesubChildren_cons_of d132_ok d130_l2_ok
private def d133 : DesubTree := (DR 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl lst_2725 (A0.setP 0 0) d133 = true := rfl
private def d130_l0 : List DesubTree := d133 :: d130_l1
private theorem d130_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2725 A0 0 F 0 d130_l0 = true := checkDesubChildren_cons_of d133_ok d130_l1_ok
private def d130 : DesubTree := BP 0 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS1Tbl lst_2725 A0 d130 = true := checkDesubTree_branchP_of rfl d130_l0_ok
private def t134 : ShortTree := (SN none (SN (some (HS (SW 2728 1 0 0 0 [1,0,3,2,4]))) (PL 0 0) (SN (some (DF 2)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 2 1))
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_2725 0 T [] t134 = true := rfl
private theorem st_2725_ok : ∃ st mv, certSigmaS1Tbl.get 2725 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2725) (mv := MF 0 T (LD d130) t134) rfl (checkSigmaMove_freeze_of rfl d130_ok t134_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (SN (some (HS (SW 2729 1 0 0 0 [1,2,0]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 1)) (PL 3 1))) (PL 1 0)) (PL 1 0))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 2726 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 4 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 2727 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 1)) (PL 3 1))) (PL 1 0)) (PL 1 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 2729 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 2731 sl21 = true := rfl

private def st_2732 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1] [] [T,F] [T,T,F])] 0)
private def t135 : ShortTree := (SN none (SN (some (HS (SW 1925 1 0 0 0 [1,0,2]))) (PL 0 0) (SN (some (DF 1)) (PL 4 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 4 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 3 1))
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_2732 0 T [] t135 = true := rfl
private theorem st_2732_ok : ∃ st mv, certSigmaS1Tbl.get 2732 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2732) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) t135) rfl (checkSigmaMove_freeze_of rfl rfl t135_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 3)) (PL 0 0) (PL 3 1)) (PL 3 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 2733 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 2735 sl23 = true := rfl

private def st_2736 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T])] 0)
private def t137 : ShortTree := (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 2820 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_2736 0 T [F] t137 = true := rfl
private def t138 : ShortTree := (SN (some (HS (SW 2741 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2821 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1))) (PL 0 0)) (PL 0 0))
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_2736 0 T [T] t138 = true := rfl
private def t136 : ShortTree := SN none t137 t138
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_2736 0 T [] t136 = true := checkShortTree_node_of rfl t137_ok t138_ok
private theorem st_2736_ok : ∃ st mv, certSigmaS1Tbl.get 2736 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2736) (mv := MF 0 T (LS (SW 2819 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t136) rfl (checkSigmaMove_freeze_of rfl rfl t136_ok)

private def st_2737 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t139 : ShortTree := (SN none (PL 1 1) (SN (some (HS (SW 2744 1 0 0 0 [1,0,3,4,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 1 1) (PL 2 1)) (PL 2 1))) (PL 0 0)) (PL 0 0)))
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_2737 0 T [] t139 = true := rfl
private theorem st_2737_ok : ∃ st mv, certSigmaS1Tbl.get 2737 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2737) (mv := MF 0 T (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t139) rfl (checkSigmaMove_freeze_of rfl rfl t139_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 2738 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 2739 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (PL 3 1)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 2741 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 2744 sl27 = true := rfl

private def st_2746 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t140 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (HS (SW 2822 1 0 0 0 [1,0,3,4,2]))) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 2)) (PR 0 0) (PR 1 1)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2746 0 F [] t140 = true := rfl
private theorem st_2746_ok : ∃ st mv, certSigmaS1Tbl.get 2746 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2746) (mv := MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t140) rfl (checkSigmaMove_freeze_of rfl rfl t140_ok)

private def sl28 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 2747 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 2748 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 1 T (LS (SW 2823 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (HS (SW 1769 0 2 0 0 [4,0,2,1,3,5,6]))) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 7 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 6 1)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 2749 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 1 T (LS (SW 2824 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (HS (SW 2742 0 2 0 0 [1,0,2,3,4,5,6]))) (PL 1 0) (SN (some (DF 1)) (PL 4 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 4 2) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 3 1)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 2750 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 0 T (LS (SW 2825 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (HS (SW 2743 1 2 0 0 [0,2,3,4,5,1,6]))) (PL 0 0) (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 2751 sl32 = true := rfl

private def st_2752 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 0)
private def t141 : ShortTree := (SN none (SN (some (HS (SW 2745 1 0 0 0 [0,1,3,2,4]))) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 2 1))
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_2752 0 T [] t141 = true := rfl
private theorem st_2752_ok : ∃ st mv, certSigmaS1Tbl.get 2752 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2752) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t141) rfl (checkSigmaMove_freeze_of rfl rfl t141_ok)

private def sl33 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 2753 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 2754 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 2755 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 2756 sl36 = true := rfl

private def sl37 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PL 0 0) (PL 1 1)) (PL 1 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 2757 sl37 = true := rfl

private def st_2758 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F] [T,F,F])] 0)
private def t143 : ShortTree := (PL 0 0)
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [F] t143 = true := rfl
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_2758 0 [T] h145 = true := rfl
private def h147 : HereWit := (DF 0)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_2758 0 [T,F] h147 = true := rfl
private def h149 : HereWit := (DF 0)
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_2758 0 [T,F,F] h149 = true := rfl
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,F,F] t150 = true := rfl
private def h152 : HereWit := (HS (SW 2827 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_2758 0 [T,F,F,T] h152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2828 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,F,T,F] t153 = true := rfl
private def t154 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,F,T,T] t154 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,F,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,F] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def t155 : ShortTree := (PL 2 2)
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F,T] t155 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t155
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t155_ok
private def t156 : ShortTree := (PL 2 2)
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T,T] t156 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t156
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [T] t144 = true := checkShortTree_node_of h145_ok t146_ok t156_ok
private def t142 : ShortTree := SN none t143 t144
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_2758 0 T [] t142 = true := checkShortTree_node_of rfl t143_ok t144_ok
private theorem st_2758_ok : ∃ st mv, certSigmaS1Tbl.get 2758 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2758) (mv := MF 0 T (LS (SW 2826 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def sl38 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 0 0) (PL 3 1)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 2759 sl38 = true := rfl

private def st_2761 : SState := (SS [(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 1)
private def lst_2761 : SState := ⟨st_2761.frags, setBit4 st_2761.lmask 1⟩
private def d157_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d157_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 10 d157_tl = true := rfl
private def d158 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d158_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 9) d158 = true := rfl
private def d157_l9 : List DesubTree := d158 :: d157_tl
private theorem d157_l9_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 9 d157_l9 = true := checkDesubChildren_cons_of d158_ok d157_tl_ok
private def d159 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d159_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 8) d159 = true := rfl
private def d157_l8 : List DesubTree := d159 :: d157_l9
private theorem d157_l8_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 8 d157_l8 = true := checkDesubChildren_cons_of d159_ok d157_l9_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 7) d160 = true := rfl
private def d157_l7 : List DesubTree := d160 :: d157_l8
private theorem d157_l7_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 7 d157_l7 = true := checkDesubChildren_cons_of d160_ok d157_l8_ok
private def d161 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d161_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 6) d161 = true := rfl
private def d157_l6 : List DesubTree := d161 :: d157_l7
private theorem d157_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 6 d157_l6 = true := checkDesubChildren_cons_of d161_ok d157_l7_ok
private def d162 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d162_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 5) d162 = true := rfl
private def d157_l5 : List DesubTree := d162 :: d157_l6
private theorem d157_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 5 d157_l5 = true := checkDesubChildren_cons_of d162_ok d157_l6_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 4) d163 = true := rfl
private def d157_l4 : List DesubTree := d163 :: d157_l5
private theorem d157_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 4 d157_l4 = true := checkDesubChildren_cons_of d163_ok d157_l5_ok
private def d164 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d164_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 3) d164 = true := rfl
private def d157_l3 : List DesubTree := d164 :: d157_l4
private theorem d157_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 3 d157_l3 = true := checkDesubChildren_cons_of d164_ok d157_l4_ok
private def d165 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d165_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 2) d165 = true := rfl
private def d157_l2 : List DesubTree := d165 :: d157_l3
private theorem d157_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 2 d157_l2 = true := checkDesubChildren_cons_of d165_ok d157_l3_ok
private def d166 : DesubTree := (DL 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 1) d166 = true := rfl
private def d157_l1 : List DesubTree := d166 :: d157_l2
private theorem d157_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 1 d157_l1 = true := checkDesubChildren_cons_of d166_ok d157_l2_ok
private def d167 : DesubTree := (DL 0)
private theorem d167_ok : checkDesubTree certSigmaS1Tbl lst_2761 (A0.setS 0 0) d167 = true := rfl
private def d157_l0 : List DesubTree := d167 :: d157_l1
private theorem d157_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2761 A0 0 T 0 d157_l0 = true := checkDesubChildren_cons_of d167_ok d157_l1_ok
private def d157 : DesubTree := BS 0 d157_l0
private theorem d157_ok : checkDesubTree certSigmaS1Tbl lst_2761 A0 d157 = true := checkDesubTree_branchS_of rfl d157_l0_ok
private def h170 : HereWit := (DF 1)
private theorem h170_ok : checkHereWit certSigmaS1Tbl st_2761 1 [F] h170 = true := rfl
private def t171 : ShortTree := (PR 1 2)
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [F,F] t171 = true := rfl
private def h173 : HereWit := (DF 4)
private theorem h173_ok : checkHereWit certSigmaS1Tbl st_2761 1 [T,F] h173 = true := rfl
private def t174 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 2762 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SL (DF 1))) PF) (SN (some (HS (SW 2763 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 1)) PF (SL (DF 4))) PF))) (PR 1 2)) PF))) PF)
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [F,T,F] t174 = true := rfl
private def h176 : HereWit := (HS (SW 2764 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h176_ok : checkHereWit certSigmaS1Tbl st_2761 1 [T,T,F] h176 = true := rfl
private def h178 : HereWit := (HS (SW 2765 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_2761 1 [F,T,T,F] h178 = true := rfl
private def t179 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (HS (SW 2766 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 1)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [F,F,T,T,F] t179 = true := rfl
private def t180 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 4)))) PF) (PR 4 1))) PF) PF)
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [T,F,T,T,F] t180 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [F,T,T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [T,T,T,F] t181 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t181
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [T,T,F] t175 = true := checkShortTree_node_of h176_ok t177_ok t181_ok
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def t169 : ShortTree := SN (some h170) t171 t172
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [F] t169 = true := checkShortTree_node_of h170_ok t171_ok t172_ok
private def t182 : ShortTree := (PR 4 1)
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [T] t182 = true := rfl
private def t168 : ShortTree := SN none t169 t182
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_2761 1 F [] t168 = true := checkShortTree_node_of rfl t169_ok t182_ok
private theorem st_2761_ok : ∃ st mv, certSigmaS1Tbl.get 2761 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2761) (mv := MF 1 F (LD d157) t168) rfl (checkSigmaMove_freeze_of rfl d157_ok t168_ok)

private def st_2762 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 0)
private def t183 : ShortTree := (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_2762 0 T [] t183 = true := rfl
private theorem st_2762_ok : ∃ st mv, certSigmaS1Tbl.get 2762 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2762) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])])) t183) rfl (checkSigmaMove_freeze_of rfl rfl t183_ok)

private def sl39 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 1)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 2763 sl39 = true := rfl

private def st_2764 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] [])] 0)
private def t184 : ShortTree := (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 2)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_2764 0 T [] t184 = true := rfl
private theorem st_2764_ok : ∃ st mv, certSigmaS1Tbl.get 2764 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2764) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t184) rfl (checkSigmaMove_freeze_of rfl rfl t184_ok)

private def sl40 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 2765 sl40 = true := rfl

private def st_2767 : SState := (SS [(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_2767 : SState := ⟨st_2767.frags, setBit4 st_2767.lmask 1⟩
private def d185_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d185_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 10 d185_tl = true := rfl
private def d186 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 9) d186 = true := rfl
private def d185_l9 : List DesubTree := d186 :: d185_tl
private theorem d185_l9_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 9 d185_l9 = true := checkDesubChildren_cons_of d186_ok d185_tl_ok
private def d187 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d187_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 8) d187 = true := rfl
private def d185_l8 : List DesubTree := d187 :: d185_l9
private theorem d185_l8_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 8 d185_l8 = true := checkDesubChildren_cons_of d187_ok d185_l9_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 7) d188 = true := rfl
private def d185_l7 : List DesubTree := d188 :: d185_l8
private theorem d185_l7_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 7 d185_l7 = true := checkDesubChildren_cons_of d188_ok d185_l8_ok
private def d189 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 6) d189 = true := rfl
private def d185_l6 : List DesubTree := d189 :: d185_l7
private theorem d185_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 6 d185_l6 = true := checkDesubChildren_cons_of d189_ok d185_l7_ok
private def d190 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 5) d190 = true := rfl
private def d185_l5 : List DesubTree := d190 :: d185_l6
private theorem d185_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 5 d185_l5 = true := checkDesubChildren_cons_of d190_ok d185_l6_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 4) d191 = true := rfl
private def d185_l4 : List DesubTree := d191 :: d185_l5
private theorem d185_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 4 d185_l4 = true := checkDesubChildren_cons_of d191_ok d185_l5_ok
private def d192 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d192_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 3) d192 = true := rfl
private def d185_l3 : List DesubTree := d192 :: d185_l4
private theorem d185_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 3 d185_l3 = true := checkDesubChildren_cons_of d192_ok d185_l4_ok
private def d193 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d193_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 2) d193 = true := rfl
private def d185_l2 : List DesubTree := d193 :: d185_l3
private theorem d185_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 2 d185_l2 = true := checkDesubChildren_cons_of d193_ok d185_l3_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 1) d194 = true := rfl
private def d185_l1 : List DesubTree := d194 :: d185_l2
private theorem d185_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 1 d185_l1 = true := checkDesubChildren_cons_of d194_ok d185_l2_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl lst_2767 (A0.setS 0 0) d195 = true := rfl
private def d185_l0 : List DesubTree := d195 :: d185_l1
private theorem d185_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2767 A0 0 T 0 d185_l0 = true := checkDesubChildren_cons_of d195_ok d185_l1_ok
private def d185 : DesubTree := BS 0 d185_l0
private theorem d185_ok : checkDesubTree certSigmaS1Tbl lst_2767 A0 d185 = true := checkDesubTree_branchS_of rfl d185_l0_ok
private def t196 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 2768 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (PR 5 1) (PR 1 2)) PF))) PF) (PR 5 1))) (PR 4 1))
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_2767 1 F [] t196 = true := rfl
private theorem st_2767_ok : ∃ st mv, certSigmaS1Tbl.get 2767 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2767) (mv := MF 1 F (LD d185) t196) rfl (checkSigmaMove_freeze_of rfl d185_ok t196_ok)

private def sl41 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 6 1)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS1Tbl 2768 sl41 = true := rfl

private def st_2769 : SState := (SS [(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_2769 : SState := ⟨st_2769.frags, setBit4 st_2769.lmask 1⟩
private def d197_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BP 0 [(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 6 d197_tl = true := rfl
private def d198 : DesubTree := (DL 3)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 5) d198 = true := rfl
private def d197_l5 : List DesubTree := d198 :: d197_tl
private theorem d197_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 5 d197_l5 = true := checkDesubChildren_cons_of d198_ok d197_tl_ok
private def d199 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d199_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 4) d199 = true := rfl
private def d197_l4 : List DesubTree := d199 :: d197_l5
private theorem d197_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 4 d197_l4 = true := checkDesubChildren_cons_of d199_ok d197_l5_ok
private def d200 : DesubTree := (DL 3)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 3) d200 = true := rfl
private def d197_l3 : List DesubTree := d200 :: d197_l4
private theorem d197_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 3 d197_l3 = true := checkDesubChildren_cons_of d200_ok d197_l4_ok
private def d201 : DesubTree := (DL 3)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 2) d201 = true := rfl
private def d197_l2 : List DesubTree := d201 :: d197_l3
private theorem d197_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 2 d197_l2 = true := checkDesubChildren_cons_of d201_ok d197_l3_ok
private def d202 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d202_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 1) d202 = true := rfl
private def d197_l1 : List DesubTree := d202 :: d197_l2
private theorem d197_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 1 d197_l1 = true := checkDesubChildren_cons_of d202_ok d197_l2_ok
private def d203 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl lst_2769 (A0.setS 1 0) d203 = true := rfl
private def d197_l0 : List DesubTree := d203 :: d197_l1
private theorem d197_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2769 A0 1 T 0 d197_l0 = true := checkDesubChildren_cons_of d203_ok d197_l1_ok
private def d197 : DesubTree := BS 1 d197_l0
private theorem d197_ok : checkDesubTree certSigmaS1Tbl lst_2769 A0 d197 = true := checkDesubTree_branchS_of rfl d197_l0_ok
private def h206 : HereWit := (HS (SW 2705 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_2769 1 [F] h206 = true := rfl
private def t207 : ShortTree := (PR 1 2)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,F] t207 = true := rfl
private def h209 : HereWit := (DF 4)
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_2769 1 [T,F] h209 = true := rfl
private def h211 : HereWit := (DF 1)
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_2769 1 [F,T,F] h211 = true := rfl
private def t212 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))) PF (SN (some (DF 4)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 5 1) (PR 1 2)) PF)))
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,F,T,F] t212 = true := rfl
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,F,T,F] t213 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t214 : ShortTree := (PR 5 1)
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,T,F] t214 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t214
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,F] t208 = true := checkShortTree_node_of h209_ok t210_ok t214_ok
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def h216 : HereWit := (DF 4)
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_2769 1 [T] h216 = true := rfl
private def h218 : HereWit := (DF 1)
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_2769 1 [F,T] h218 = true := rfl
private def h220 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0)]),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0)]),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_2769 1 [F,F,T] h220 = true := rfl
private def t221 : ShortTree := PF
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,F,F,T] t221 = true := rfl
private def h223 : HereWit := (DF 4)
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_2769 1 [T,F,F,T] h223 = true := rfl
private def h225 : HereWit := (DF 1)
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_2769 1 [F,T,F,F,T] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))) PF (SN (some (DF 4)) (PR 5 1) (SL (DF 1)))) PF) PF)))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,F,T,F,F,T] t226 = true := rfl
private def t227 : ShortTree := PF
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,F,T,F,F,T] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,T,F,F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t228 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,T,F,F,T] t228 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t228
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,F,F,T] t222 = true := checkShortTree_node_of h223_ok t224_ok t228_ok
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t229 : ShortTree := (PR 1 2)
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,F,T] t229 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t229
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [F,T] t217 = true := checkShortTree_node_of h218_ok t219_ok t229_ok
private def t230 : ShortTree := (PR 4 1)
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T,T] t230 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t230
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [T] t215 = true := checkShortTree_node_of h216_ok t217_ok t230_ok
private def t204 : ShortTree := SN none t205 t215
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_2769 1 F [] t204 = true := checkShortTree_node_of rfl t205_ok t215_ok
private theorem st_2769_ok : ∃ st mv, certSigmaS1Tbl.get 2769 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2769) (mv := MF 1 F (LD d197) t204) rfl (checkSigmaMove_freeze_of rfl d197_ok t204_ok)

private def sl42 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 1)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS1Tbl 2770 sl42 = true := rfl

private def st_2771 : SState := (SS [(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_2771 : SState := ⟨st_2771.frags, setBit4 st_2771.lmask 1⟩
private def d231_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d231_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 6 d231_tl = true := rfl
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 5) d232 = true := rfl
private def d231_l5 : List DesubTree := d232 :: d231_tl
private theorem d231_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 5 d231_l5 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d233 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d233_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 4) d233 = true := rfl
private def d231_l4 : List DesubTree := d233 :: d231_l5
private theorem d231_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 4 d231_l4 = true := checkDesubChildren_cons_of d233_ok d231_l5_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 3) d234 = true := rfl
private def d231_l3 : List DesubTree := d234 :: d231_l4
private theorem d231_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 3 d231_l3 = true := checkDesubChildren_cons_of d234_ok d231_l4_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 2) d235 = true := rfl
private def d231_l2 : List DesubTree := d235 :: d231_l3
private theorem d231_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 2 d231_l2 = true := checkDesubChildren_cons_of d235_ok d231_l3_ok
private def d236 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d236_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 1) d236 = true := rfl
private def d231_l1 : List DesubTree := d236 :: d231_l2
private theorem d231_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 1 d231_l1 = true := checkDesubChildren_cons_of d236_ok d231_l2_ok
private def d237 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d237_ok : checkDesubTree certSigmaS1Tbl lst_2771 (A0.setS 0 0) d237 = true := rfl
private def d231_l0 : List DesubTree := d237 :: d231_l1
private theorem d231_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2771 A0 0 T 0 d231_l0 = true := checkDesubChildren_cons_of d237_ok d231_l1_ok
private def d231 : DesubTree := BS 0 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS1Tbl lst_2771 A0 d231 = true := checkDesubTree_branchS_of rfl d231_l0_ok
private def t239 : ShortTree := (SN (some (HS (SW 2706 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2772 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 1)) PF))) PF) (PR 1 2)))
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [F] t239 = true := rfl
private def h241 : HereWit := (DF 1)
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_2771 1 [T] h241 = true := rfl
private def h243 : HereWit := (DF 4)
private theorem h243_ok : checkHereWit certSigmaS1Tbl st_2771 1 [F,T] h243 = true := rfl
private def h245 : HereWit := (HS (SW 2773 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h245_ok : checkHereWit certSigmaS1Tbl st_2771 1 [F,F,T] h245 = true := rfl
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [F,F,F,T] t246 = true := rfl
private def h248 : HereWit := (DF 4)
private theorem h248_ok : checkHereWit certSigmaS1Tbl st_2771 1 [T,F,F,T] h248 = true := rfl
private def t249 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2774 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [F,T,F,F,T] t249 = true := rfl
private def t250 : ShortTree := (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (DF 4)) PF) (PR 4 1))) PF) PF)) PF)
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [T,T,F,F,T] t250 = true := rfl
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [T,F,F,T] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t244 : ShortTree := SN (some h245) t246 t247
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [F,F,T] t244 = true := checkShortTree_node_of h245_ok t246_ok t247_ok
private def t251 : ShortTree := (PR 4 1)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [T,F,T] t251 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t251
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t251_ok
private def t252 : ShortTree := (PR 1 2)
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [T,T] t252 = true := rfl
private def t240 : ShortTree := SN (some h241) t242 t252
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [T] t240 = true := checkShortTree_node_of h241_ok t242_ok t252_ok
private def t238 : ShortTree := SN none t239 t240
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_2771 1 F [] t238 = true := checkShortTree_node_of rfl t239_ok t240_ok
private theorem st_2771_ok : ∃ st mv, certSigmaS1Tbl.get 2771 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2771) (mv := MF 1 F (LD d231) t238) rfl (checkSigmaMove_freeze_of rfl d231_ok t238_ok)

private def sl43 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 1) (PR 0 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0))))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS1Tbl 2772 sl43 = true := rfl

private def sl44 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) (PR 0 0))))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS1Tbl 2774 sl44 = true := rfl

private def st_2775 : SState := (SS [(SF [0,0] [[T,F,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,F,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,F,T]] [T] [T])] 1)
private def lst_2775 : SState := ⟨st_2775.frags, setBit4 st_2775.lmask 1⟩
private def d253_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 7 d253_tl = true := rfl
private def d254 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 6) d254 = true := rfl
private def d253_l6 : List DesubTree := d254 :: d253_tl
private theorem d253_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 6 d253_l6 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d255 : DesubTree := (DL 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 5) d255 = true := rfl
private def d253_l5 : List DesubTree := d255 :: d253_l6
private theorem d253_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 5 d253_l5 = true := checkDesubChildren_cons_of d255_ok d253_l6_ok
private def d256 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d256_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 4) d256 = true := rfl
private def d253_l4 : List DesubTree := d256 :: d253_l5
private theorem d253_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 4 d253_l4 = true := checkDesubChildren_cons_of d256_ok d253_l5_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 3) d257 = true := rfl
private def d253_l3 : List DesubTree := d257 :: d253_l4
private theorem d253_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 3 d253_l3 = true := checkDesubChildren_cons_of d257_ok d253_l4_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 2) d258 = true := rfl
private def d253_l2 : List DesubTree := d258 :: d253_l3
private theorem d253_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 2 d253_l2 = true := checkDesubChildren_cons_of d258_ok d253_l3_ok
private def d259 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 1) d259 = true := rfl
private def d253_l1 : List DesubTree := d259 :: d253_l2
private theorem d253_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 1 d253_l1 = true := checkDesubChildren_cons_of d259_ok d253_l2_ok
private def d260 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d260_ok : checkDesubTree certSigmaS1Tbl lst_2775 (A0.setS 0 0) d260 = true := rfl
private def d253_l0 : List DesubTree := d260 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2775 A0 0 T 0 d253_l0 = true := checkDesubChildren_cons_of d260_ok d253_l1_ok
private def d253 : DesubTree := BS 0 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS1Tbl lst_2775 A0 d253 = true := checkDesubTree_branchS_of rfl d253_l0_ok
private def t262 : ShortTree := (PL 4 1)
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [F] t262 = true := rfl
private def h264 : HereWit := (DF 1)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_2775 1 [T] h264 = true := rfl
private def h266 : HereWit := (DF 1)
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_2775 1 [T,F] h266 = true := rfl
private def h268 : HereWit := (HS (SW 2776 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_2775 1 [T,F,F] h268 = true := rfl
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,F,F] t269 = true := rfl
private def h271 : HereWit := (DF 4)
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_2775 1 [T,F,F,T] h271 = true := rfl
private def t272 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,F,T,F] t272 = true := rfl
private def t273 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2777 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 1)))) PF) PF)) PF) PF)
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,F,T,T] t273 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,F] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t274 : ShortTree := (PL 1 1)
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F,T] t274 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t274
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,F] t265 = true := checkShortTree_node_of h266_ok t267_ok t274_ok
private def t275 : ShortTree := (PL 1 1)
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T,T] t275 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t275
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [T] t263 = true := checkShortTree_node_of h264_ok t265_ok t275_ok
private def t261 : ShortTree := SN none t262 t263
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_2775 1 T [] t261 = true := checkShortTree_node_of rfl t262_ok t263_ok
private theorem st_2775_ok : ∃ st mv, certSigmaS1Tbl.get 2775 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2775) (mv := MF 1 T (LD d253) t261) rfl (checkSigmaMove_freeze_of rfl d253_ok t261_ok)

private def st_2776 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,F,T]] [T] [T]),(SF [0,0] [[T,T,F,F,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,F,T]] [T] [T]),(SF [1,1] [[T,T,F,F,T]] [T] [T])] 0)
private def t276 : ShortTree := (SN none (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_2776 0 T [] t276 = true := rfl
private theorem st_2776_ok : ∃ st mv, certSigmaS1Tbl.get 2776 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2776) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def sl45 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 1)) (PR 0 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS1Tbl 2777 sl45 = true := rfl

private def st_2778 : SState := (SS [(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def lst_2778 : SState := ⟨st_2778.frags, setBit4 st_2778.lmask 1⟩
private def d277_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d277_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 10 d277_tl = true := rfl
private def d278 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d278_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 9) d278 = true := rfl
private def d277_l9 : List DesubTree := d278 :: d277_tl
private theorem d277_l9_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 9 d277_l9 = true := checkDesubChildren_cons_of d278_ok d277_tl_ok
private def d279 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d279_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 8) d279 = true := rfl
private def d277_l8 : List DesubTree := d279 :: d277_l9
private theorem d277_l8_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 8 d277_l8 = true := checkDesubChildren_cons_of d279_ok d277_l9_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 7) d280 = true := rfl
private def d277_l7 : List DesubTree := d280 :: d277_l8
private theorem d277_l7_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 7 d277_l7 = true := checkDesubChildren_cons_of d280_ok d277_l8_ok
private def d281 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d281_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 6) d281 = true := rfl
private def d277_l6 : List DesubTree := d281 :: d277_l7
private theorem d277_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 6 d277_l6 = true := checkDesubChildren_cons_of d281_ok d277_l7_ok
private def d282 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 5) d282 = true := rfl
private def d277_l5 : List DesubTree := d282 :: d277_l6
private theorem d277_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 5 d277_l5 = true := checkDesubChildren_cons_of d282_ok d277_l6_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 4) d283 = true := rfl
private def d277_l4 : List DesubTree := d283 :: d277_l5
private theorem d277_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 4 d277_l4 = true := checkDesubChildren_cons_of d283_ok d277_l5_ok
private def d284 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d284_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 3) d284 = true := rfl
private def d277_l3 : List DesubTree := d284 :: d277_l4
private theorem d277_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 3 d277_l3 = true := checkDesubChildren_cons_of d284_ok d277_l4_ok
private def d285 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d285_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 2) d285 = true := rfl
private def d277_l2 : List DesubTree := d285 :: d277_l3
private theorem d277_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 2 d277_l2 = true := checkDesubChildren_cons_of d285_ok d277_l3_ok
private def d286 : DesubTree := (DL 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 1) d286 = true := rfl
private def d277_l1 : List DesubTree := d286 :: d277_l2
private theorem d277_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 1 d277_l1 = true := checkDesubChildren_cons_of d286_ok d277_l2_ok
private def d287 : DesubTree := (DL 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl lst_2778 (A0.setS 0 0) d287 = true := rfl
private def d277_l0 : List DesubTree := d287 :: d277_l1
private theorem d277_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2778 A0 0 T 0 d277_l0 = true := checkDesubChildren_cons_of d287_ok d277_l1_ok
private def d277 : DesubTree := BS 0 d277_l0
private theorem d277_ok : checkDesubTree certSigmaS1Tbl lst_2778 A0 d277 = true := checkDesubTree_branchS_of rfl d277_l0_ok
private def t289 : ShortTree := (SN (some (DF 1)) (PR 1 2) (PR 4 1))
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [F] t289 = true := rfl
private def h291 : HereWit := (HS (SW 2681 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_2778 1 [T] h291 = true := rfl
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_2778 1 [F,T] h293 = true := rfl
private def h295 : HereWit := (DF 1)
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_2778 1 [F,F,T] h295 = true := rfl
private def t296 : ShortTree := PF
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [F,F,F,T] t296 = true := rfl
private def h298 : HereWit := (HS (SW 2779 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_2778 1 [T,F,F,T] h298 = true := rfl
private def t299 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SL (DF 4)))) PF) PF))) PF)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [F,T,F,F,T] t299 = true := rfl
private def t300 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [T,T,F,F,T] t300 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [T,F,F,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [F,F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t301 : ShortTree := (PR 1 2)
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [T,F,T] t301 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t301
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t301_ok
private def t302 : ShortTree := (PR 4 1)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [T,T] t302 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t302
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [T] t290 = true := checkShortTree_node_of h291_ok t292_ok t302_ok
private def t288 : ShortTree := SN none t289 t290
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_2778 1 F [] t288 = true := checkShortTree_node_of rfl t289_ok t290_ok
private theorem st_2778_ok : ∃ st mv, certSigmaS1Tbl.get 2778 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2778) (mv := MF 1 F (LD d277) t288) rfl (checkSigmaMove_freeze_of rfl d277_ok t288_ok)

private def sl46 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 1)) (PR 0 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS1Tbl 2779 sl46 = true := rfl

private def st_2780 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 1)
private def lst_2780 : SState := ⟨st_2780.frags, setBit4 st_2780.lmask 2⟩
private def d303_tl : List DesubTree := [(BP 2 [(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 7 d303_tl = true := rfl
private def d304 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d304_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 6) d304 = true := rfl
private def d303_l6 : List DesubTree := d304 :: d303_tl
private theorem d303_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 6 d303_l6 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 5) d305 = true := rfl
private def d303_l5 : List DesubTree := d305 :: d303_l6
private theorem d303_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 5 d303_l5 = true := checkDesubChildren_cons_of d305_ok d303_l6_ok
private def d306 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 4) d306 = true := rfl
private def d303_l4 : List DesubTree := d306 :: d303_l5
private theorem d303_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 4 d303_l4 = true := checkDesubChildren_cons_of d306_ok d303_l5_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 3) d307 = true := rfl
private def d303_l3 : List DesubTree := d307 :: d303_l4
private theorem d303_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 3 d303_l3 = true := checkDesubChildren_cons_of d307_ok d303_l4_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 2) d308 = true := rfl
private def d303_l2 : List DesubTree := d308 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 2 d303_l2 = true := checkDesubChildren_cons_of d308_ok d303_l3_ok
private def d309 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d309_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 1) d309 = true := rfl
private def d303_l1 : List DesubTree := d309 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 1 d303_l1 = true := checkDesubChildren_cons_of d309_ok d303_l2_ok
private def d310 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)])])
private theorem d310_ok : checkDesubTree certSigmaS1Tbl lst_2780 (A0.setS 0 0) d310 = true := rfl
private def d303_l0 : List DesubTree := d310 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2780 A0 0 T 0 d303_l0 = true := checkDesubChildren_cons_of d310_ok d303_l1_ok
private def d303 : DesubTree := BS 0 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS1Tbl lst_2780 A0 d303 = true := checkDesubTree_branchS_of rfl d303_l0_ok
private def t311 : ShortTree := (SN none (SN (some (DF 8)) (PR 5 2) (PR 8 1)) (PR 8 1))
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_2780 2 F [] t311 = true := rfl
private theorem st_2780_ok : ∃ st mv, certSigmaS1Tbl.get 2780 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2780) (mv := MF 2 F (LD d303) t311) rfl (checkSigmaMove_freeze_of rfl d303_ok t311_ok)

private def st_2781 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 1)
private def lst_2781 : SState := ⟨st_2781.frags, setBit4 st_2781.lmask 1⟩
private def d312_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d312_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 7 d312_tl = true := rfl
private def d313 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d313_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 6) d313 = true := rfl
private def d312_l6 : List DesubTree := d313 :: d312_tl
private theorem d312_l6_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 6 d312_l6 = true := checkDesubChildren_cons_of d313_ok d312_tl_ok
private def d314 : DesubTree := (DL 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 5) d314 = true := rfl
private def d312_l5 : List DesubTree := d314 :: d312_l6
private theorem d312_l5_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 5 d312_l5 = true := checkDesubChildren_cons_of d314_ok d312_l6_ok
private def d315 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d315_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 4) d315 = true := rfl
private def d312_l4 : List DesubTree := d315 :: d312_l5
private theorem d312_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 4 d312_l4 = true := checkDesubChildren_cons_of d315_ok d312_l5_ok
private def d316 : DesubTree := (DL 0)
private theorem d316_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 3) d316 = true := rfl
private def d312_l3 : List DesubTree := d316 :: d312_l4
private theorem d312_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 3 d312_l3 = true := checkDesubChildren_cons_of d316_ok d312_l4_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 2) d317 = true := rfl
private def d312_l2 : List DesubTree := d317 :: d312_l3
private theorem d312_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 2 d312_l2 = true := checkDesubChildren_cons_of d317_ok d312_l3_ok
private def d318 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 1) d318 = true := rfl
private def d312_l1 : List DesubTree := d318 :: d312_l2
private theorem d312_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 1 d312_l1 = true := checkDesubChildren_cons_of d318_ok d312_l2_ok
private def d319 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d319_ok : checkDesubTree certSigmaS1Tbl lst_2781 (A0.setS 0 0) d319 = true := rfl
private def d312_l0 : List DesubTree := d319 :: d312_l1
private theorem d312_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2781 A0 0 T 0 d312_l0 = true := checkDesubChildren_cons_of d319_ok d312_l1_ok
private def d312 : DesubTree := BS 0 d312_l0
private theorem d312_ok : checkDesubTree certSigmaS1Tbl lst_2781 A0 d312 = true := checkDesubTree_branchS_of rfl d312_l0_ok
private def t321 : ShortTree := (PL 4 1)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [F] t321 = true := rfl
private def h323 : HereWit := (DF 1)
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_2781 1 [T] h323 = true := rfl
private def h325 : HereWit := (DF 1)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_2781 1 [T,F] h325 = true := rfl
private def h327 : HereWit := (HS (SW 2782 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_2781 1 [T,F,F] h327 = true := rfl
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,F,F] t328 = true := rfl
private def h330 : HereWit := (DF 4)
private theorem h330_ok : checkHereWit certSigmaS1Tbl st_2781 1 [T,F,F,T] h330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,F,T,F] t331 = true := rfl
private def t332 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2783 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 1)))) PF) PF)) PF) PF)
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,F,T,T] t332 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,F,T] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t326 : ShortTree := SN (some h327) t328 t329
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t329_ok
private def t333 : ShortTree := (PL 1 1)
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F,T] t333 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t333
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t333_ok
private def t334 : ShortTree := (PL 1 1)
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T,T] t334 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t334
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [T] t322 = true := checkShortTree_node_of h323_ok t324_ok t334_ok
private def t320 : ShortTree := SN none t321 t322
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_2781 1 T [] t320 = true := checkShortTree_node_of rfl t321_ok t322_ok
private theorem st_2781_ok : ∃ st mv, certSigmaS1Tbl.get 2781 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2781) (mv := MF 1 T (LD d312) t320) rfl (checkSigmaMove_freeze_of rfl d312_ok t320_ok)

private def st_2782 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T]] [T] [])] 0)
private def t335 : ShortTree := (SN none (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_2782 0 T [] t335 = true := rfl
private theorem st_2782_ok : ∃ st mv, certSigmaS1Tbl.get 2782 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2782) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def sl47 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 1)) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS1Tbl 2783 sl47 = true := rfl

private def st_2785 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T])] 1)
private def t337 : ShortTree := (SN (some (HS (SW 2688 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1479 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1)))
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [F] t337 = true := rfl
private def h339 : HereWit := (DF 4)
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_2785 1 [T] h339 = true := rfl
private def h341 : HereWit := (DF 2)
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_2785 1 [F,T] h341 = true := rfl
private def h343 : HereWit := (HD (BP 0 [(DR 0),(DR 4),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0)]))
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_2785 1 [F,F,T] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [F,F,F,T] t344 = true := rfl
private def h346 : HereWit := (DF 4)
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_2785 1 [T,F,F,T] h346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0)]))) PF (SN (some (DF 4)) (PR 7 1) (SL (DF 2)))) PF) PF))) PF)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [F,T,F,F,T] t347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [T,T,F,F,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [T,F,F,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t349 : ShortTree := (PR 2 2)
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [T,F,T] t349 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t349
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [F,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t349_ok
private def t350 : ShortTree := (PR 4 0)
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [T,T] t350 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t350
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [T] t338 = true := checkShortTree_node_of h339_ok t340_ok t350_ok
private def t336 : ShortTree := SN none t337 t338
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_2785 1 F [] t336 = true := checkShortTree_node_of rfl t337_ok t338_ok
private theorem st_2785_ok : ∃ st mv, certSigmaS1Tbl.get 2785 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2785) (mv := MF 1 F (LD (BS 1 [(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t336) rfl (checkSigmaMove_freeze_of rfl rfl t336_ok)

private def st_2786 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,F] [F,T]),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_2786 : SState := ⟨st_2786.frags, setBit4 st_2786.lmask 2⟩
private def d351_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DG 8 0),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2786 A0 0 T 1 d351_tl = true := rfl
private def d352 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DR 5)])
private theorem d352_ok : checkDesubTree certSigmaS1Tbl lst_2786 (A0.setS 0 0) d352 = true := rfl
private def d351_l0 : List DesubTree := d352 :: d351_tl
private theorem d351_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2786 A0 0 T 0 d351_l0 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d351 : DesubTree := BS 0 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS1Tbl lst_2786 A0 d351 = true := checkDesubTree_branchS_of rfl d351_l0_ok
private def t354 : ShortTree := (SN (some (HS (SW 2689 1 0 0 0 [4,6,0,5,2,1,3]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2787 1 0 0 0 [4,6,0,5,2,1,3]))) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (PR 5 0)) PF))) PF) (PR 3 2)))
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [F] t354 = true := rfl
private def h356 : HereWit := (DF 3)
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_2786 2 [T] h356 = true := rfl
private def h358 : HereWit := (DF 5)
private theorem h358_ok : checkHereWit certSigmaS1Tbl st_2786 2 [F,T] h358 = true := rfl
private def h360 : HereWit := (HS (SW 2788 1 0 0 0 [4,6,0,5,2,1,3]))
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_2786 2 [F,F,T] h360 = true := rfl
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [F,F,F,T] t361 = true := rfl
private def h363 : HereWit := (DF 5)
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_2786 2 [T,F,F,T] h363 = true := rfl
private def t364 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2789 1 0 0 0 [4,6,0,5,2,1,3]))) PF (SN (some (DF 5)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [F,T,F,F,T] t364 = true := rfl
private def t365 : ShortTree := (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SL (DF 8)) PF) (PR 5 0))) PF) PF)) PF)
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [T,T,F,F,T] t365 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t365
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [T,F,F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t365_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [F,F,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t366 : ShortTree := (PR 5 0)
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [T,F,T] t366 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t366
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t366_ok
private def t367 : ShortTree := (PR 3 2)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [T,T] t367 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t367
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [T] t355 = true := checkShortTree_node_of h356_ok t357_ok t367_ok
private def t353 : ShortTree := SN none t354 t355
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_2786 2 F [] t353 = true := checkShortTree_node_of rfl t354_ok t355_ok
private theorem st_2786_ok : ∃ st mv, certSigmaS1Tbl.get 2786 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2786) (mv := MF 2 F (LD d351) t353) rfl (checkSigmaMove_freeze_of rfl d351_ok t353_ok)

private def sl48 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 3),(DL 3),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)])) (SN none (PL 3 0) (PL 2 0))),
  (MF 1 F (LD (BS 1 [(DL 3),(BP 1 [(DR 2),(DR 3),(DR 2),(DG 5 0),(DR 2),(DR 2),(DR 2),(DR 3),(DR 2)]),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)])) (SN none (SN (some (DF 3)) (PR 2 0) (PR 3 0)) (SN (some (DF 2)) (SN (some (DF 2)) (PR 6 1) (PR 2 0)) (PR 2 0))))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS1Tbl 2787 sl48 = true := rfl

private def sl49 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 2),(DR 3),(DR 2),(DR 3),(DR 2),(DR 2),(DR 2),(DR 3),(DR 2)])) (SN none (PR 6 1) (SN (some (DF 2)) (SN (some (DF 2)) (PR 3 0) (PR 2 0)) (PR 2 0))))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS1Tbl 2789 sl49 = true := rfl

private def st_2790 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T])] 1)
private def lst_2790 : SState := ⟨st_2790.frags, setBit4 st_2790.lmask 1⟩
private def d368_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d368_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2790 A0 0 T 1 d368_tl = true := rfl
private def d369 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)])
private theorem d369_ok : checkDesubTree certSigmaS1Tbl lst_2790 (A0.setS 0 0) d369 = true := rfl
private def d368_l0 : List DesubTree := d369 :: d368_tl
private theorem d368_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2790 A0 0 T 0 d368_l0 = true := checkDesubChildren_cons_of d369_ok d368_tl_ok
private def d368 : DesubTree := BS 0 d368_l0
private theorem d368_ok : checkDesubTree certSigmaS1Tbl lst_2790 A0 d368 = true := checkDesubTree_branchS_of rfl d368_l0_ok
private def t371 : ShortTree := (SN (some (HS (SW 2690 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2791 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) PF) (PR 2 2)))
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [F] t371 = true := rfl
private def h373 : HereWit := (DF 2)
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_2790 1 [T] h373 = true := rfl
private def h375 : HereWit := (DF 4)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_2790 1 [F,T] h375 = true := rfl
private def h377 : HereWit := (HS (SW 2792 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_2790 1 [F,F,T] h377 = true := rfl
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [F,F,F,T] t378 = true := rfl
private def h380 : HereWit := (DF 4)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_2790 1 [T,F,F,T] h380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2793 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [F,T,F,F,T] t381 = true := rfl
private def t382 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 6)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [T,T,F,F,T] t382 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t383 : ShortTree := (PR 4 0)
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [T,F,T] t383 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t383
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t383_ok
private def t384 : ShortTree := (PR 2 2)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [T,T] t384 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t384
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [T] t372 = true := checkShortTree_node_of h373_ok t374_ok t384_ok
private def t370 : ShortTree := SN none t371 t372
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_2790 1 F [] t370 = true := checkShortTree_node_of rfl t371_ok t372_ok
private theorem st_2790_ok : ∃ st mv, certSigmaS1Tbl.get 2790 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2790) (mv := MF 1 F (LD d368) t370) rfl (checkSigmaMove_freeze_of rfl d368_ok t370_ok)

private def sl50 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(BP 0 [(DR 0),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) (PR 0 0))))
]
private theorem sl50_ok : checkSigmaMoveSlice certSigmaS1Tbl 2791 sl50 = true := rfl

private def sl51 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PR 3 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl51_ok : checkSigmaMoveSlice certSigmaS1Tbl 2793 sl51 = true := rfl

private def st_2794 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F])] 1)
private def t386 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 4 0))
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [F] t386 = true := rfl
private def h388 : HereWit := (HS (SW 2687 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_2794 1 [T] h388 = true := rfl
private def h390 : HereWit := (DF 4)
private theorem h390_ok : checkHereWit certSigmaS1Tbl st_2794 1 [F,T] h390 = true := rfl
private def h392 : HereWit := (DF 2)
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_2794 1 [F,F,T] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [F,F,F,T] t393 = true := rfl
private def h395 : HereWit := (HS (SW 2795 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h395_ok : checkHereWit certSigmaS1Tbl st_2794 1 [T,F,F,T] h395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [F,T,F,F,T] t396 = true := rfl
private def t397 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [T,T,F,F,T] t397 = true := rfl
private def t394 : ShortTree := SN (some h395) t396 t397
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [T,F,F,T] t394 = true := checkShortTree_node_of h395_ok t396_ok t397_ok
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t398 : ShortTree := (PR 2 2)
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [T,F,T] t398 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t398
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t398_ok
private def t399 : ShortTree := (PR 4 0)
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [T,T] t399 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t399
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [T] t387 = true := checkShortTree_node_of h388_ok t389_ok t399_ok
private def t385 : ShortTree := SN none t386 t387
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_2794 1 F [] t385 = true := checkShortTree_node_of rfl t386_ok t387_ok
private theorem st_2794_ok : ∃ st mv, certSigmaS1Tbl.get 2794 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2794) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t385) rfl (checkSigmaMove_freeze_of rfl rfl t385_ok)

private def sl52 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0)))
]
private theorem sl52_ok : checkSigmaMoveSlice certSigmaS1Tbl 2795 sl52 = true := rfl

private def st_2796 : SState := (SS [(SF [0] [] [F,F,T] [F,F]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,F,T] [F,F])] 1)
private def t400 : ShortTree := (SN none (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 2797 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) (PR 4 0)) (PR 2 2)))
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_2796 1 F [] t400 = true := rfl
private theorem st_2796_ok : ∃ st mv, certSigmaS1Tbl.get 2796 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2796) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t400) rfl (checkSigmaMove_freeze_of rfl rfl t400_ok)

private def sl53 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl53_ok : checkSigmaMoveSlice certSigmaS1Tbl 2797 sl53 = true := rfl

private def st_2798 : SState := (SS [(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_2798 : SState := ⟨st_2798.frags, setBit4 st_2798.lmask 1⟩
private def d401_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d401_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2798 A0 0 F 4 d401_tl = true := rfl
private def d402 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d402_ok : checkDesubTree certSigmaS1Tbl lst_2798 (A0.setP 0 3) d402 = true := rfl
private def d401_l3 : List DesubTree := d402 :: d401_tl
private theorem d401_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2798 A0 0 F 3 d401_l3 = true := checkDesubChildren_cons_of d402_ok d401_tl_ok
private def d403 : DesubTree := (DR 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl lst_2798 (A0.setP 0 2) d403 = true := rfl
private def d401_l2 : List DesubTree := d403 :: d401_l3
private theorem d401_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2798 A0 0 F 2 d401_l2 = true := checkDesubChildren_cons_of d403_ok d401_l3_ok
private def d404 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d404_ok : checkDesubTree certSigmaS1Tbl lst_2798 (A0.setP 0 1) d404 = true := rfl
private def d401_l1 : List DesubTree := d404 :: d401_l2
private theorem d401_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2798 A0 0 F 1 d401_l1 = true := checkDesubChildren_cons_of d404_ok d401_l2_ok
private def d405 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d405_ok : checkDesubTree certSigmaS1Tbl lst_2798 (A0.setP 0 0) d405 = true := rfl
private def d401_l0 : List DesubTree := d405 :: d401_l1
private theorem d401_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2798 A0 0 F 0 d401_l0 = true := checkDesubChildren_cons_of d405_ok d401_l1_ok
private def d401 : DesubTree := BP 0 d401_l0
private theorem d401_ok : checkDesubTree certSigmaS1Tbl lst_2798 A0 d401 = true := checkDesubTree_branchP_of rfl d401_l0_ok
private def t407 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (PL 4 1) (SN (some (HS (SW 2799 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HS (SW 2800 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (PL 4 1) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_2798 1 T [F] t407 = true := rfl
private def t408 : ShortTree := (SN (some (HS (SW 2753 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HS (SW 2801 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 1)) (PL 1 1) (PL 4 1)) (PL 4 1))) (PL 4 1)) (PL 4 1))
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_2798 1 T [T] t408 = true := rfl
private def t406 : ShortTree := SN none t407 t408
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_2798 1 T [] t406 = true := checkShortTree_node_of rfl t407_ok t408_ok
private theorem st_2798_ok : ∃ st mv, certSigmaS1Tbl.get 2798 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2798) (mv := MF 1 T (LD d401) t406) rfl (checkSigmaMove_freeze_of rfl d401_ok t406_ok)

private def sl54 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (PL 1 1) (PL 2 1))) (PL 0 0)))
]
private theorem sl54_ok : checkSigmaMoveSlice certSigmaS1Tbl 2799 sl54 = true := rfl

private def st_2800 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 0)
private def t409 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 2 1))
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_2800 0 T [] t409 = true := rfl
private theorem st_2800_ok : ∃ st mv, certSigmaS1Tbl.get 2800 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2800) (mv := MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t409) rfl (checkSigmaMove_freeze_of rfl rfl t409_ok)

private def sl55 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl55_ok : checkSigmaMoveSlice certSigmaS1Tbl 2801 sl55 = true := rfl

private def sl56 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl56_ok : checkSigmaMoveSlice certSigmaS1Tbl 2803 sl56 = true := rfl

private def st_2804 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def lst_2804 : SState := ⟨st_2804.frags, setBit4 st_2804.lmask 2⟩
private def d410_tl : List DesubTree := [(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d410_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 5 d410_tl = true := rfl
private def d411 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d411_ok : checkDesubTree certSigmaS1Tbl lst_2804 (A0.setP 0 4) d411 = true := rfl
private def d410_l4 : List DesubTree := d411 :: d410_tl
private theorem d410_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 4 d410_l4 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d412 : DesubTree := (BS 2 [(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d412_ok : checkDesubTree certSigmaS1Tbl lst_2804 (A0.setP 0 3) d412 = true := rfl
private def d410_l3 : List DesubTree := d412 :: d410_l4
private theorem d410_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 3 d410_l3 = true := checkDesubChildren_cons_of d412_ok d410_l4_ok
private def d413 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d413_ok : checkDesubTree certSigmaS1Tbl lst_2804 (A0.setP 0 2) d413 = true := rfl
private def d410_l2 : List DesubTree := d413 :: d410_l3
private theorem d410_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 2 d410_l2 = true := checkDesubChildren_cons_of d413_ok d410_l3_ok
private def d414 : DesubTree := (DR 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl lst_2804 (A0.setP 0 1) d414 = true := rfl
private def d410_l1 : List DesubTree := d414 :: d410_l2
private theorem d410_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 1 d410_l1 = true := checkDesubChildren_cons_of d414_ok d410_l2_ok
private def d415 : DesubTree := (DR 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl lst_2804 (A0.setP 0 0) d415 = true := rfl
private def d410_l0 : List DesubTree := d415 :: d410_l1
private theorem d410_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2804 A0 0 F 0 d410_l0 = true := checkDesubChildren_cons_of d415_ok d410_l1_ok
private def d410 : DesubTree := BP 0 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS1Tbl lst_2804 A0 d410 = true := checkDesubTree_branchP_of rfl d410_l0_ok
private def t417 : ShortTree := (PL 8 1)
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [F] t417 = true := rfl
private def h419 : HereWit := (DF 2)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_2804 2 [T] h419 = true := rfl
private def h421 : HereWit := (DF 2)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_2804 2 [T,F] h421 = true := rfl
private def h423 : HereWit := (HS (SW 2805 1 0 0 0 [7,4,5,3,6,1,0,2]))
private theorem h423_ok : checkHereWit certSigmaS1Tbl st_2804 2 [T,F,F] h423 = true := rfl
private def t424 : ShortTree := PF
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,F,F] t424 = true := rfl
private def h426 : HereWit := (DF 8)
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_2804 2 [T,F,F,T] h426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 8)) (PL 5 1) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 8)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,F,T,F] t427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2806 1 0 0 0 [7,4,5,3,6,1,0,2]))) PF (SN (some (DF 5)) (SL (DF 8)) (PL 5 1))) PF) PF)) PF) PF)
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,F,T,T] t428 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,F,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,F] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t429 : ShortTree := (PL 2 1)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F,T] t429 = true := rfl
private def t420 : ShortTree := SN (some h421) t422 t429
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,F] t420 = true := checkShortTree_node_of h421_ok t422_ok t429_ok
private def t430 : ShortTree := (PL 2 1)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T,T] t430 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t430
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [T] t418 = true := checkShortTree_node_of h419_ok t420_ok t430_ok
private def t416 : ShortTree := SN none t417 t418
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_2804 2 T [] t416 = true := checkShortTree_node_of rfl t417_ok t418_ok
private theorem st_2804_ok : ∃ st mv, certSigmaS1Tbl.get 2804 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2804) (mv := MF 2 T (LD d410) t416) rfl (checkSigmaMove_freeze_of rfl d410_ok t416_ok)

private def sl57 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl57_ok : checkSigmaMoveSlice certSigmaS1Tbl 2805 sl57 = true := rfl

private def st_2807 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def lst_2807 : SState := ⟨st_2807.frags, setBit4 st_2807.lmask 1⟩
private def d431_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d431_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 5 d431_tl = true := rfl
private def d432 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl lst_2807 (A0.setP 0 4) d432 = true := rfl
private def d431_l4 : List DesubTree := d432 :: d431_tl
private theorem d431_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 4 d431_l4 = true := checkDesubChildren_cons_of d432_ok d431_tl_ok
private def d433 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d433_ok : checkDesubTree certSigmaS1Tbl lst_2807 (A0.setP 0 3) d433 = true := rfl
private def d431_l3 : List DesubTree := d433 :: d431_l4
private theorem d431_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 3 d431_l3 = true := checkDesubChildren_cons_of d433_ok d431_l4_ok
private def d434 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d434_ok : checkDesubTree certSigmaS1Tbl lst_2807 (A0.setP 0 2) d434 = true := rfl
private def d431_l2 : List DesubTree := d434 :: d431_l3
private theorem d431_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 2 d431_l2 = true := checkDesubChildren_cons_of d434_ok d431_l3_ok
private def d435 : DesubTree := (DR 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl lst_2807 (A0.setP 0 1) d435 = true := rfl
private def d431_l1 : List DesubTree := d435 :: d431_l2
private theorem d431_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 1 d431_l1 = true := checkDesubChildren_cons_of d435_ok d431_l2_ok
private def d436 : DesubTree := (DR 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl lst_2807 (A0.setP 0 0) d436 = true := rfl
private def d431_l0 : List DesubTree := d436 :: d431_l1
private theorem d431_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2807 A0 0 F 0 d431_l0 = true := checkDesubChildren_cons_of d436_ok d431_l1_ok
private def d431 : DesubTree := BP 0 d431_l0
private theorem d431_ok : checkDesubTree certSigmaS1Tbl lst_2807 A0 d431 = true := checkDesubTree_branchP_of rfl d431_l0_ok
private def t438 : ShortTree := (PL 4 1)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [F] t438 = true := rfl
private def h440 : HereWit := (DF 1)
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_2807 1 [T] h440 = true := rfl
private def h442 : HereWit := (DF 1)
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_2807 1 [T,F] h442 = true := rfl
private def h444 : HereWit := (HS (SW 2808 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_2807 1 [T,F,F] h444 = true := rfl
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,F,F] t445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS1Tbl st_2807 1 [T,F,F,T] h447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,F,T,F] t448 = true := rfl
private def t449 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2809 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 1)))) PF) PF)) PF) PF)
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,F,T,T] t449 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,F,T] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,F] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t450 : ShortTree := (PL 1 1)
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F,T] t450 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t450
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,F] t441 = true := checkShortTree_node_of h442_ok t443_ok t450_ok
private def t451 : ShortTree := (PL 1 1)
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T,T] t451 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t451
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [T] t439 = true := checkShortTree_node_of h440_ok t441_ok t451_ok
private def t437 : ShortTree := SN none t438 t439
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_2807 1 T [] t437 = true := checkShortTree_node_of rfl t438_ok t439_ok
private theorem st_2807_ok : ∃ st mv, certSigmaS1Tbl.get 2807 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2807) (mv := MF 1 T (LD d431) t437) rfl (checkSigmaMove_freeze_of rfl d431_ok t437_ok)

private def st_2808 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T])] 0)
private def t452 : ShortTree := (SN none (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_2808 0 T [] t452 = true := rfl
private theorem st_2808_ok : ∃ st mv, certSigmaS1Tbl.get 2808 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2808) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t452) rfl (checkSigmaMove_freeze_of rfl rfl t452_ok)

private def sl58 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 1)) (PR 0 0)))
]
private theorem sl58_ok : checkSigmaMoveSlice certSigmaS1Tbl 2809 sl58 = true := rfl

private def st_2810 : SState := (SS [(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 1)
private def lst_2810 : SState := ⟨st_2810.frags, setBit4 st_2810.lmask 1⟩
private def d453_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2810 A0 0 F 4 d453_tl = true := rfl
private def d454 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d454_ok : checkDesubTree certSigmaS1Tbl lst_2810 (A0.setP 0 3) d454 = true := rfl
private def d453_l3 : List DesubTree := d454 :: d453_tl
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2810 A0 0 F 3 d453_l3 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DR 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl lst_2810 (A0.setP 0 2) d455 = true := rfl
private def d453_l2 : List DesubTree := d455 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2810 A0 0 F 2 d453_l2 = true := checkDesubChildren_cons_of d455_ok d453_l3_ok
private def d456 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d456_ok : checkDesubTree certSigmaS1Tbl lst_2810 (A0.setP 0 1) d456 = true := rfl
private def d453_l1 : List DesubTree := d456 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2810 A0 0 F 1 d453_l1 = true := checkDesubChildren_cons_of d456_ok d453_l2_ok
private def d457_tl : List DesubTree := [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d457_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2810 (A0.setP 0 0) 1 T 4 d457_tl = true := rfl
private def d458 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])
private theorem d458_ok : checkDesubTree certSigmaS1Tbl lst_2810 ((A0.setP 0 0).setS 1 3) d458 = true := rfl
private def d457_l3 : List DesubTree := d458 :: d457_tl
private theorem d457_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2810 (A0.setP 0 0) 1 T 3 d457_l3 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 1 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl lst_2810 ((A0.setP 0 0).setS 1 2) d459 = true := rfl
private def d457_l2 : List DesubTree := d459 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2810 (A0.setP 0 0) 1 T 2 d457_l2 = true := checkDesubChildren_cons_of d459_ok d457_l3_ok
private def d460 : DesubTree := (DG 1 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl lst_2810 ((A0.setP 0 0).setS 1 1) d460 = true := rfl
private def d457_l1 : List DesubTree := d460 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2810 (A0.setP 0 0) 1 T 1 d457_l1 = true := checkDesubChildren_cons_of d460_ok d457_l2_ok
private def d461 : DesubTree := (DG 1 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl lst_2810 ((A0.setP 0 0).setS 1 0) d461 = true := rfl
private def d457_l0 : List DesubTree := d461 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2810 (A0.setP 0 0) 1 T 0 d457_l0 = true := checkDesubChildren_cons_of d461_ok d457_l1_ok
private def d457 : DesubTree := BS 1 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS1Tbl lst_2810 (A0.setP 0 0) d457 = true := checkDesubTree_branchS_of rfl d457_l0_ok
private def d453_l0 : List DesubTree := d457 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2810 A0 0 F 0 d453_l0 = true := checkDesubChildren_cons_of d457_ok d453_l1_ok
private def d453 : DesubTree := BP 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl lst_2810 A0 d453 = true := checkDesubTree_branchP_of rfl d453_l0_ok
private def h464 : HereWit := (DF 1)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_2810 1 [F] h464 = true := rfl
private def t465 : ShortTree := (PR 1 2)
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [F,F] t465 = true := rfl
private def h467 : HereWit := (DF 4)
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_2810 1 [T,F] h467 = true := rfl
private def t468 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SL (DF 1))) PF) (SN (some (HS (SW 2811 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 1)) PF (SL (DF 4))) PF))) (PR 1 2)) PF))) PF)
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [F,T,F] t468 = true := rfl
private def h470 : HereWit := (HS (SW 2812 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h470_ok : checkHereWit certSigmaS1Tbl st_2810 1 [T,T,F] h470 = true := rfl
private def h472 : HereWit := (HS (SW 2813 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h472_ok : checkHereWit certSigmaS1Tbl st_2810 1 [F,T,T,F] h472 = true := rfl
private def t473 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (HS (SW 2814 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 1)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [F,F,T,T,F] t473 = true := rfl
private def t474 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 4)))) PF) (PR 4 1))) PF) PF)
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [T,F,T,T,F] t474 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t474
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [F,T,T,F] t471 = true := checkShortTree_node_of h472_ok t473_ok t474_ok
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [T,T,T,F] t475 = true := rfl
private def t469 : ShortTree := SN (some h470) t471 t475
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [T,T,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t475_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [T,F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [F] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t476 : ShortTree := (PR 4 1)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [T] t476 = true := rfl
private def t462 : ShortTree := SN none t463 t476
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_2810 1 F [] t462 = true := checkShortTree_node_of rfl t463_ok t476_ok
private theorem st_2810_ok : ∃ st mv, certSigmaS1Tbl.get 2810 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2810) (mv := MF 1 F (LD d453) t462) rfl (checkSigmaMove_freeze_of rfl d453_ok t462_ok)

private def sl59 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 1)))
]
private theorem sl59_ok : checkSigmaMoveSlice certSigmaS1Tbl 2811 sl59 = true := rfl

private def st_2812 : SState := (SS [(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F])] 0)
private def t477 : ShortTree := (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_2812 0 T [] t477 = true := rfl
private theorem st_2812_ok : ∃ st mv, certSigmaS1Tbl.get 2812 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2812) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def sl60 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl60_ok : checkSigmaMoveSlice certSigmaS1Tbl 2813 sl60 = true := rfl

private def st_2815 : SState := (SS [(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_2815 : SState := ⟨st_2815.frags, setBit4 st_2815.lmask 1⟩
private def d478_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d478_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2815 A0 0 F 4 d478_tl = true := rfl
private def d479 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d479_ok : checkDesubTree certSigmaS1Tbl lst_2815 (A0.setP 0 3) d479 = true := rfl
private def d478_l3 : List DesubTree := d479 :: d478_tl
private theorem d478_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2815 A0 0 F 3 d478_l3 = true := checkDesubChildren_cons_of d479_ok d478_tl_ok
private def d480 : DesubTree := (DR 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl lst_2815 (A0.setP 0 2) d480 = true := rfl
private def d478_l2 : List DesubTree := d480 :: d478_l3
private theorem d478_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2815 A0 0 F 2 d478_l2 = true := checkDesubChildren_cons_of d480_ok d478_l3_ok
private def d481 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl lst_2815 (A0.setP 0 1) d481 = true := rfl
private def d478_l1 : List DesubTree := d481 :: d478_l2
private theorem d478_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2815 A0 0 F 1 d478_l1 = true := checkDesubChildren_cons_of d481_ok d478_l2_ok
private def d482_tl : List DesubTree := [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2815 (A0.setP 0 0) 1 T 4 d482_tl = true := rfl
private def d483 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])
private theorem d483_ok : checkDesubTree certSigmaS1Tbl lst_2815 ((A0.setP 0 0).setS 1 3) d483 = true := rfl
private def d482_l3 : List DesubTree := d483 :: d482_tl
private theorem d482_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2815 (A0.setP 0 0) 1 T 3 d482_l3 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d484 : DesubTree := (DG 1 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl lst_2815 ((A0.setP 0 0).setS 1 2) d484 = true := rfl
private def d482_l2 : List DesubTree := d484 :: d482_l3
private theorem d482_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2815 (A0.setP 0 0) 1 T 2 d482_l2 = true := checkDesubChildren_cons_of d484_ok d482_l3_ok
private def d485 : DesubTree := (DG 1 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl lst_2815 ((A0.setP 0 0).setS 1 1) d485 = true := rfl
private def d482_l1 : List DesubTree := d485 :: d482_l2
private theorem d482_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2815 (A0.setP 0 0) 1 T 1 d482_l1 = true := checkDesubChildren_cons_of d485_ok d482_l2_ok
private def d486 : DesubTree := (DG 1 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl lst_2815 ((A0.setP 0 0).setS 1 0) d486 = true := rfl
private def d482_l0 : List DesubTree := d486 :: d482_l1
private theorem d482_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2815 (A0.setP 0 0) 1 T 0 d482_l0 = true := checkDesubChildren_cons_of d486_ok d482_l1_ok
private def d482 : DesubTree := BS 1 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS1Tbl lst_2815 (A0.setP 0 0) d482 = true := checkDesubTree_branchS_of rfl d482_l0_ok
private def d478_l0 : List DesubTree := d482 :: d478_l1
private theorem d478_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2815 A0 0 F 0 d478_l0 = true := checkDesubChildren_cons_of d482_ok d478_l1_ok
private def d478 : DesubTree := BP 0 d478_l0
private theorem d478_ok : checkDesubTree certSigmaS1Tbl lst_2815 A0 d478 = true := checkDesubTree_branchP_of rfl d478_l0_ok
private def t487 : ShortTree := (SN none (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (PL 5 2) (SN (some (DF 4)) (SN (some (HS (SW 2816 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 2) (PL 1 1)) (PL 1 1))) PF) PF))) (SN (some (DF 4)) (PL 4 1) (PL 5 2)))
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_2815 1 T [] t487 = true := rfl
private theorem st_2815_ok : ∃ st mv, certSigmaS1Tbl.get 2815 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2815) (mv := MF 1 T (LD d478) t487) rfl (checkSigmaMove_freeze_of rfl d478_ok t487_ok)

private def sl61 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl61_ok : checkSigmaMoveSlice certSigmaS1Tbl 2816 sl61 = true := rfl

private def st_2817 : SState := (SS [(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_2817 : SState := ⟨st_2817.frags, setBit4 st_2817.lmask 2⟩
private def d488_tl : List DesubTree := [(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 5 d488_tl = true := rfl
private def d489 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl lst_2817 (A0.setP 0 4) d489 = true := rfl
private def d488_l4 : List DesubTree := d489 :: d488_tl
private theorem d488_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 4 d488_l4 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (BS 2 [(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d490_ok : checkDesubTree certSigmaS1Tbl lst_2817 (A0.setP 0 3) d490 = true := rfl
private def d488_l3 : List DesubTree := d490 :: d488_l4
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 3 d488_l3 = true := checkDesubChildren_cons_of d490_ok d488_l4_ok
private def d491 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d491_ok : checkDesubTree certSigmaS1Tbl lst_2817 (A0.setP 0 2) d491 = true := rfl
private def d488_l2 : List DesubTree := d491 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 2 d488_l2 = true := checkDesubChildren_cons_of d491_ok d488_l3_ok
private def d492 : DesubTree := (DR 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl lst_2817 (A0.setP 0 1) d492 = true := rfl
private def d488_l1 : List DesubTree := d492 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 1 d488_l1 = true := checkDesubChildren_cons_of d492_ok d488_l2_ok
private def d493 : DesubTree := (DR 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl lst_2817 (A0.setP 0 0) d493 = true := rfl
private def d488_l0 : List DesubTree := d493 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2817 A0 0 F 0 d488_l0 = true := checkDesubChildren_cons_of d493_ok d488_l1_ok
private def d488 : DesubTree := BP 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl lst_2817 A0 d488 = true := checkDesubTree_branchP_of rfl d488_l0_ok
private def t494 : ShortTree := (SN none (SN (some (HS (SW 2739 1 0 0 0 [7,5,4,3,6,1,2,0]))) (PL 5 1) (SN (some (DF 8)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 8)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))) PF) PF))) (PL 8 1))
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_2817 2 T [] t494 = true := rfl
private theorem st_2817_ok : ∃ st mv, certSigmaS1Tbl.get 2817 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2817) (mv := MF 2 T (LD d488) t494) rfl (checkSigmaMove_freeze_of rfl d488_ok t494_ok)

private def st_2818 : SState := (SS [(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_2818 : SState := ⟨st_2818.frags, setBit4 st_2818.lmask 1⟩
private def d495_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d495_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 5 d495_tl = true := rfl
private def d496 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d496_ok : checkDesubTree certSigmaS1Tbl lst_2818 (A0.setP 0 4) d496 = true := rfl
private def d495_l4 : List DesubTree := d496 :: d495_tl
private theorem d495_l4_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 4 d495_l4 = true := checkDesubChildren_cons_of d496_ok d495_tl_ok
private def d497 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d497_ok : checkDesubTree certSigmaS1Tbl lst_2818 (A0.setP 0 3) d497 = true := rfl
private def d495_l3 : List DesubTree := d497 :: d495_l4
private theorem d495_l3_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 3 d495_l3 = true := checkDesubChildren_cons_of d497_ok d495_l4_ok
private def d498 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d498_ok : checkDesubTree certSigmaS1Tbl lst_2818 (A0.setP 0 2) d498 = true := rfl
private def d495_l2 : List DesubTree := d498 :: d495_l3
private theorem d495_l2_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 2 d495_l2 = true := checkDesubChildren_cons_of d498_ok d495_l3_ok
private def d499 : DesubTree := (DR 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl lst_2818 (A0.setP 0 1) d499 = true := rfl
private def d495_l1 : List DesubTree := d499 :: d495_l2
private theorem d495_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 1 d495_l1 = true := checkDesubChildren_cons_of d499_ok d495_l2_ok
private def d500 : DesubTree := (DR 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl lst_2818 (A0.setP 0 0) d500 = true := rfl
private def d495_l0 : List DesubTree := d500 :: d495_l1
private theorem d495_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2818 A0 0 F 0 d495_l0 = true := checkDesubChildren_cons_of d500_ok d495_l1_ok
private def d495 : DesubTree := BP 0 d495_l0
private theorem d495_ok : checkDesubTree certSigmaS1Tbl lst_2818 A0 d495 = true := checkDesubTree_branchP_of rfl d495_l0_ok
private def t501 : ShortTree := (SN none (SN (some (HS (SW 2740 0 2 0 0 [3,1,0,2,4,5,6,7]))) (PL 4 1) (SN (some (DF 4)) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 4 1))
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_2818 1 T [] t501 = true := rfl
private theorem st_2818_ok : ∃ st mv, certSigmaS1Tbl.get 2818 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2818) (mv := MF 1 T (LD d495) t501) rfl (checkSigmaMove_freeze_of rfl d495_ok t501_ok)

private def st_2819 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T])] 1)
private def t503 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 2820 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_2819 1 T [F] t503 = true := rfl
private def t504 : ShortTree := (SN (some (HS (SW 2741 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2821 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) (PL 2 1) (PL 6 1)) (PL 6 1))) (PL 4 0)) (PL 4 0))
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_2819 1 T [T] t504 = true := rfl
private def t502 : ShortTree := SN none t503 t504
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_2819 1 T [] t502 = true := checkShortTree_node_of rfl t503_ok t504_ok
private theorem st_2819_ok : ∃ st mv, certSigmaS1Tbl.get 2819 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2819) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t502) rfl (checkSigmaMove_freeze_of rfl rfl t502_ok)

private def sl62 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (PL 3 1))) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 2 1) (PR 1 0)))
]
private theorem sl62_ok : checkSigmaMoveSlice certSigmaS1Tbl 2820 sl62 = true := rfl

private def st_2823 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F])] 1)
private def t505 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 2 1)))
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_2823 1 T [] t505 = true := rfl
private theorem st_2823_ok : ∃ st mv, certSigmaS1Tbl.get 2823 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2823) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t505) rfl (checkSigmaMove_freeze_of rfl rfl t505_ok)

private def st_2824 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [F,T,F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def t506 : ShortTree := (SN none (SN (some (HS (SW 2742 1 0 0 0 [6,4,5,0,2,3,1]))) (PL 5 0) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 3 1) (PL 5 0)) (PL 5 0))) PF) PF))) (PL 8 1))
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_2824 2 T [] t506 = true := rfl
private theorem st_2824_ok : ∃ st mv, certSigmaS1Tbl.get 2824 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2824) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t506) rfl (checkSigmaMove_freeze_of rfl rfl t506_ok)

private def st_2825 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F] [T,T,F])] 1)
private def t507 : ShortTree := (SN none (SN (some (HS (SW 2743 0 2 0 0 [4,0,2,1,3,5,6]))) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 6 1))
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_2825 1 T [] t507 = true := rfl
private theorem st_2825_ok : ∃ st mv, certSigmaS1Tbl.get 2825 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2825) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t507) rfl (checkSigmaMove_freeze_of rfl rfl t507_ok)

private def st_2826 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F] [T,F,F])] 1)
private def t509 : ShortTree := (PL 4 0)
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [F] t509 = true := rfl
private def h511 : HereWit := (DF 2)
private theorem h511_ok : checkHereWit certSigmaS1Tbl st_2826 1 [T] h511 = true := rfl
private def h513 : HereWit := (DF 2)
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_2826 1 [T,F] h513 = true := rfl
private def h515 : HereWit := (DF 4)
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_2826 1 [T,F,F] h515 = true := rfl
private def t516 : ShortTree := PF
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,F,F] t516 = true := rfl
private def h518 : HereWit := (HS (SW 2827 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h518_ok : checkHereWit certSigmaS1Tbl st_2826 1 [T,F,F,T] h518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2828 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,F,T,F] t519 = true := rfl
private def t520 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,F,T,T] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t521 : ShortTree := (PL 2 1)
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F,T] t521 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t521
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,F] t512 = true := checkShortTree_node_of h513_ok t514_ok t521_ok
private def t522 : ShortTree := (PL 2 1)
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T,T] t522 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t522
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [T] t510 = true := checkShortTree_node_of h511_ok t512_ok t522_ok
private def t508 : ShortTree := SN none t509 t510
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_2826 1 T [] t508 = true := checkShortTree_node_of rfl t509_ok t510_ok
private theorem st_2826_ok : ∃ st mv, certSigmaS1Tbl.get 2826 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2826) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t508) rfl (checkSigmaMove_freeze_of rfl rfl t508_ok)

private def sl63 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl63_ok : checkSigmaMoveSlice certSigmaS1Tbl 2827 sl63 = true := rfl

theorem sigmaS1P38_ok :
    ∀ i, 2680 ≤ i → i < 2829 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2756
  · 
    by_cases h1 : i < 2718
    · 
      by_cases h2 : i < 2700
      · 
        by_cases h3 : i < 2692
        · 
          by_cases h4 : i < 2683
          · 
            by_cases h5 : i < 2681
            · exact (by omega : 2680 = i) ▸ st_2680_ok
            · 
              by_cases h6 : i < 2682
              · exact (by omega : 2681 = i) ▸ st_2681_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2683; omega)
          · 
            by_cases h7 : i < 2687
            · 
              by_cases h8 : i < 2685
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2685; omega)
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2687; omega)
            · 
              by_cases h9 : i < 2690
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2690; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2692; omega)
        · 
          by_cases h10 : i < 2696
          · 
            by_cases h11 : i < 2694
            · 
              by_cases h12 : i < 2693
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2693; omega)
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2694; omega)
            · 
              by_cases h13 : i < 2695
              · exact (by omega : 2694 = i) ▸ st_2694_ok
              · exact (by omega : 2695 = i) ▸ st_2695_ok
          · 
            by_cases h14 : i < 2698
            · 
              by_cases h15 : i < 2697
              · exact (by omega : 2696 = i) ▸ st_2696_ok
              · exact (by omega : 2697 = i) ▸ st_2697_ok
            · 
              by_cases h16 : i < 2699
              · exact (by omega : 2698 = i) ▸ st_2698_ok
              · exact (by omega : 2699 = i) ▸ st_2699_ok
      · 
        by_cases h17 : i < 2710
        · 
          by_cases h18 : i < 2704
          · 
            by_cases h19 : i < 2701
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2701; omega)
            · 
              by_cases h20 : i < 2703
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2703; omega)
              · exact (by omega : 2703 = i) ▸ st_2703_ok
          · 
            by_cases h21 : i < 2707
            · 
              by_cases h22 : i < 2705
              · exact (by omega : 2704 = i) ▸ st_2704_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2707; omega)
            · 
              by_cases h23 : i < 2708
              · exact (by omega : 2707 = i) ▸ st_2707_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2710; omega)
        · 
          by_cases h24 : i < 2714
          · 
            by_cases h25 : i < 2712
            · 
              by_cases h26 : i < 2711
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2711; omega)
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2712; omega)
            · 
              by_cases h27 : i < 2713
              · exact (by omega : 2712 = i) ▸ st_2712_ok
              · exact (by omega : 2713 = i) ▸ st_2713_ok
          · 
            by_cases h28 : i < 2716
            · 
              by_cases h29 : i < 2715
              · exact (by omega : 2714 = i) ▸ st_2714_ok
              · exact (by omega : 2715 = i) ▸ st_2715_ok
            · 
              by_cases h30 : i < 2717
              · exact (by omega : 2716 = i) ▸ st_2716_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2718; omega)
    · 
      by_cases h31 : i < 2736
      · 
        by_cases h32 : i < 2725
        · 
          by_cases h33 : i < 2721
          · 
            by_cases h34 : i < 2719
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2719; omega)
            · 
              by_cases h35 : i < 2720
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2720; omega)
              · exact (by omega : 2720 = i) ▸ st_2720_ok
          · 
            by_cases h36 : i < 2723
            · 
              by_cases h37 : i < 2722
              · exact (by omega : 2721 = i) ▸ st_2721_ok
              · exact (by omega : 2722 = i) ▸ st_2722_ok
            · 
              by_cases h38 : i < 2724
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2724; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2725; omega)
        · 
          by_cases h39 : i < 2731
          · 
            by_cases h40 : i < 2727
            · 
              by_cases h41 : i < 2726
              · exact (by omega : 2725 = i) ▸ st_2725_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2727; omega)
            · 
              by_cases h42 : i < 2729
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2729; omega)
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2731; omega)
          · 
            by_cases h43 : i < 2733
            · 
              by_cases h44 : i < 2732
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2732; omega)
              · exact (by omega : 2732 = i) ▸ st_2732_ok
            · 
              by_cases h45 : i < 2735
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2735; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2736; omega)
      · 
        by_cases h46 : i < 2748
        · 
          by_cases h47 : i < 2741
          · 
            by_cases h48 : i < 2738
            · 
              by_cases h49 : i < 2737
              · exact (by omega : 2736 = i) ▸ st_2736_ok
              · exact (by omega : 2737 = i) ▸ st_2737_ok
            · 
              by_cases h50 : i < 2739
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 2739; omega)
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 2741; omega)
          · 
            by_cases h51 : i < 2746
            · 
              by_cases h52 : i < 2744
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 2744; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 2746; omega)
            · 
              by_cases h53 : i < 2747
              · exact (by omega : 2746 = i) ▸ st_2746_ok
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 2748; omega)
        · 
          by_cases h54 : i < 2752
          · 
            by_cases h55 : i < 2750
            · 
              by_cases h56 : i < 2749
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 2749; omega)
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 2750; omega)
            · 
              by_cases h57 : i < 2751
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 2751; omega)
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 2752; omega)
          · 
            by_cases h58 : i < 2754
            · 
              by_cases h59 : i < 2753
              · exact (by omega : 2752 = i) ▸ st_2752_ok
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 2754; omega)
            · 
              by_cases h60 : i < 2755
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 2755; omega)
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 2756; omega)
  · 
    by_cases h61 : i < 2791
    · 
      by_cases h62 : i < 2774
      · 
        by_cases h63 : i < 2764
        · 
          by_cases h64 : i < 2759
          · 
            by_cases h65 : i < 2757
            · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 2757; omega)
            · 
              by_cases h66 : i < 2758
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 2758; omega)
              · exact (by omega : 2758 = i) ▸ st_2758_ok
          · 
            by_cases h67 : i < 2762
            · 
              by_cases h68 : i < 2761
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 2761; omega)
              · exact (by omega : 2761 = i) ▸ st_2761_ok
            · 
              by_cases h69 : i < 2763
              · exact (by omega : 2762 = i) ▸ st_2762_ok
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 2764; omega)
        · 
          by_cases h70 : i < 2769
          · 
            by_cases h71 : i < 2767
            · 
              by_cases h72 : i < 2765
              · exact (by omega : 2764 = i) ▸ st_2764_ok
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 2767; omega)
            · 
              by_cases h73 : i < 2768
              · exact (by omega : 2767 = i) ▸ st_2767_ok
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 2769; omega)
          · 
            by_cases h74 : i < 2771
            · 
              by_cases h75 : i < 2770
              · exact (by omega : 2769 = i) ▸ st_2769_ok
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 2771; omega)
            · 
              by_cases h76 : i < 2772
              · exact (by omega : 2771 = i) ▸ st_2771_ok
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 2774; omega)
      · 
        by_cases h77 : i < 2781
        · 
          by_cases h78 : i < 2777
          · 
            by_cases h79 : i < 2775
            · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 2775; omega)
            · 
              by_cases h80 : i < 2776
              · exact (by omega : 2775 = i) ▸ st_2775_ok
              · exact (by omega : 2776 = i) ▸ st_2776_ok
          · 
            by_cases h81 : i < 2779
            · 
              by_cases h82 : i < 2778
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 2778; omega)
              · exact (by omega : 2778 = i) ▸ st_2778_ok
            · 
              by_cases h83 : i < 2780
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 2780; omega)
              · exact (by omega : 2780 = i) ▸ st_2780_ok
        · 
          by_cases h84 : i < 2786
          · 
            by_cases h85 : i < 2783
            · 
              by_cases h86 : i < 2782
              · exact (by omega : 2781 = i) ▸ st_2781_ok
              · exact (by omega : 2782 = i) ▸ st_2782_ok
            · 
              by_cases h87 : i < 2785
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 2785; omega)
              · exact (by omega : 2785 = i) ▸ st_2785_ok
          · 
            by_cases h88 : i < 2789
            · 
              by_cases h89 : i < 2787
              · exact (by omega : 2786 = i) ▸ st_2786_ok
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 2789; omega)
            · 
              by_cases h90 : i < 2790
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 2790; omega)
              · exact (by omega : 2790 = i) ▸ st_2790_ok
    · 
      by_cases h91 : i < 2809
      · 
        by_cases h92 : i < 2799
        · 
          by_cases h93 : i < 2795
          · 
            by_cases h94 : i < 2793
            · exact sigma_step_of_checkMoveSlice sl50_ok i (by omega) (by change i < 2793; omega)
            · 
              by_cases h95 : i < 2794
              · exact sigma_step_of_checkMoveSlice sl51_ok i (by omega) (by change i < 2794; omega)
              · exact (by omega : 2794 = i) ▸ st_2794_ok
          · 
            by_cases h96 : i < 2797
            · 
              by_cases h97 : i < 2796
              · exact sigma_step_of_checkMoveSlice sl52_ok i (by omega) (by change i < 2796; omega)
              · exact (by omega : 2796 = i) ▸ st_2796_ok
            · 
              by_cases h98 : i < 2798
              · exact sigma_step_of_checkMoveSlice sl53_ok i (by omega) (by change i < 2798; omega)
              · exact (by omega : 2798 = i) ▸ st_2798_ok
        · 
          by_cases h99 : i < 2804
          · 
            by_cases h100 : i < 2801
            · 
              by_cases h101 : i < 2800
              · exact sigma_step_of_checkMoveSlice sl54_ok i (by omega) (by change i < 2800; omega)
              · exact (by omega : 2800 = i) ▸ st_2800_ok
            · 
              by_cases h102 : i < 2803
              · exact sigma_step_of_checkMoveSlice sl55_ok i (by omega) (by change i < 2803; omega)
              · exact sigma_step_of_checkMoveSlice sl56_ok i (by omega) (by change i < 2804; omega)
          · 
            by_cases h103 : i < 2807
            · 
              by_cases h104 : i < 2805
              · exact (by omega : 2804 = i) ▸ st_2804_ok
              · exact sigma_step_of_checkMoveSlice sl57_ok i (by omega) (by change i < 2807; omega)
            · 
              by_cases h105 : i < 2808
              · exact (by omega : 2807 = i) ▸ st_2807_ok
              · exact (by omega : 2808 = i) ▸ st_2808_ok
      · 
        by_cases h106 : i < 2818
        · 
          by_cases h107 : i < 2813
          · 
            by_cases h108 : i < 2811
            · 
              by_cases h109 : i < 2810
              · exact sigma_step_of_checkMoveSlice sl58_ok i (by omega) (by change i < 2810; omega)
              · exact (by omega : 2810 = i) ▸ st_2810_ok
            · 
              by_cases h110 : i < 2812
              · exact sigma_step_of_checkMoveSlice sl59_ok i (by omega) (by change i < 2812; omega)
              · exact (by omega : 2812 = i) ▸ st_2812_ok
          · 
            by_cases h111 : i < 2816
            · 
              by_cases h112 : i < 2815
              · exact sigma_step_of_checkMoveSlice sl60_ok i (by omega) (by change i < 2815; omega)
              · exact (by omega : 2815 = i) ▸ st_2815_ok
            · 
              by_cases h113 : i < 2817
              · exact sigma_step_of_checkMoveSlice sl61_ok i (by omega) (by change i < 2817; omega)
              · exact (by omega : 2817 = i) ▸ st_2817_ok
        · 
          by_cases h114 : i < 2824
          · 
            by_cases h115 : i < 2820
            · 
              by_cases h116 : i < 2819
              · exact (by omega : 2818 = i) ▸ st_2818_ok
              · exact (by omega : 2819 = i) ▸ st_2819_ok
            · 
              by_cases h117 : i < 2823
              · exact sigma_step_of_checkMoveSlice sl62_ok i (by omega) (by change i < 2823; omega)
              · exact (by omega : 2823 = i) ▸ st_2823_ok
          · 
            by_cases h118 : i < 2826
            · 
              by_cases h119 : i < 2825
              · exact (by omega : 2824 = i) ▸ st_2824_ok
              · exact (by omega : 2825 = i) ▸ st_2825_ok
            · 
              by_cases h120 : i < 2827
              · exact (by omega : 2826 = i) ▸ st_2826_ok
              · exact sigma_step_of_checkMoveSlice sl63_ok i (by omega) (by change i < 2829; omega)

end SigmaS1P38

end XYXAvoid
