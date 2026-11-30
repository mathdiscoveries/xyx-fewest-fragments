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
# Pure-Kernel `W_sigma` Verification Part 12 for `S1` (states 1154..1268)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P12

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

private def st_1154 : SState := (SS [(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T]] [T] [])] 1)
private def lst_1154 : SState := ⟨st_1154.frags, setBit4 st_1154.lmask 1⟩
private def d0_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 6 d0_tl = true := rfl
private def d1 : DesubTree := (DL 0)
private theorem d1_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 5) d1 = true := rfl
private def d0_l5 : List DesubTree := d1 :: d0_tl
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 4) d2 = true := rfl
private def d0_l4 : List DesubTree := d2 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d2_ok d0_l5_ok
private def d3 : DesubTree := (DL 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 3) d3 = true := rfl
private def d0_l3 : List DesubTree := d3 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d3_ok d0_l4_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 2) d4 = true := rfl
private def d0_l2 : List DesubTree := d4 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d4_ok d0_l3_ok
private def d5 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d5_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 1) d5 = true := rfl
private def d0_l1 : List DesubTree := d5 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d5_ok d0_l2_ok
private def d6 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d6_ok : checkDesubTree certSigmaS1Tbl lst_1154 (A0.setS 0 0) d6 = true := rfl
private def d0_l0 : List DesubTree := d6 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1154 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d6_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl lst_1154 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private def t7 : ShortTree := (SN none (PR 4 1) (SN (some (DF 1)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1155 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PR 4 1) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 1)) PF))) (PR 4 1)) (PR 1 2)))
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1154 1 F [] t7 = true := rfl
private theorem st_1154_ok : ∃ st mv, certSigmaS1Tbl.get 1154 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1154) (mv := MF 1 F (LD d0) t7) rfl (checkSigmaMove_freeze_of rfl d0_ok t7_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1155 sl0 = true := rfl

private def st_1156 : SState := (SS [(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1156 : SState := ⟨st_1156.frags, setBit4 st_1156.lmask 1⟩
private def d8_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d8_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 10 d8_tl = true := rfl
private def d9 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d9_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 9) d9 = true := rfl
private def d8_l9 : List DesubTree := d9 :: d8_tl
private theorem d8_l9_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 9 d8_l9 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (BP 1 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 8) d10 = true := rfl
private def d8_l8 : List DesubTree := d10 :: d8_l9
private theorem d8_l8_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 8 d8_l8 = true := checkDesubChildren_cons_of d10_ok d8_l9_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 7) d11 = true := rfl
private def d8_l7 : List DesubTree := d11 :: d8_l8
private theorem d8_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 7 d8_l7 = true := checkDesubChildren_cons_of d11_ok d8_l8_ok
private def d12 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1)])
private theorem d12_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 6) d12 = true := rfl
private def d8_l6 : List DesubTree := d12 :: d8_l7
private theorem d8_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 6 d8_l6 = true := checkDesubChildren_cons_of d12_ok d8_l7_ok
private def d13 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d13_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 5) d13 = true := rfl
private def d8_l5 : List DesubTree := d13 :: d8_l6
private theorem d8_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 5 d8_l5 = true := checkDesubChildren_cons_of d13_ok d8_l6_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 4) d14 = true := rfl
private def d8_l4 : List DesubTree := d14 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 4 d8_l4 = true := checkDesubChildren_cons_of d14_ok d8_l5_ok
private def d15 : DesubTree := (BP 1 [(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d15_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 3) d15 = true := rfl
private def d8_l3 : List DesubTree := d15 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 3 d8_l3 = true := checkDesubChildren_cons_of d15_ok d8_l4_ok
private def d16 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1)])
private theorem d16_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 2) d16 = true := rfl
private def d8_l2 : List DesubTree := d16 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 2 d8_l2 = true := checkDesubChildren_cons_of d16_ok d8_l3_ok
private def d17 : DesubTree := (DL 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 1) d17 = true := rfl
private def d8_l1 : List DesubTree := d17 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 1 d8_l1 = true := checkDesubChildren_cons_of d17_ok d8_l2_ok
private def d18 : DesubTree := (DL 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl lst_1156 (A0.setS 0 0) d18 = true := rfl
private def d8_l0 : List DesubTree := d18 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1156 A0 0 T 0 d8_l0 = true := checkDesubChildren_cons_of d18_ok d8_l1_ok
private def d8 : DesubTree := BS 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS1Tbl lst_1156 A0 d8 = true := checkDesubTree_branchS_of rfl d8_l0_ok
private def t20 : ShortTree := (SN (some (DF 1)) (PR 1 2) (PR 4 1))
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [F] t20 = true := rfl
private def h22 : HereWit := (DF 4)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_1156 1 [T] h22 = true := rfl
private def h24 : HereWit := (HS (SW 1157 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_1156 1 [F,T] h24 = true := rfl
private def h26 : HereWit := (DF 1)
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_1156 1 [F,F,T] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [F,F,F,T] t27 = true := rfl
private def h29 : HereWit := (DF 4)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_1156 1 [T,F,F,T] h29 = true := rfl
private def t30 : ShortTree := (SN (some (HS (SW 1158 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SL (DF 4)))) PF) PF))) PF)
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [F,T,F,F,T] t30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [T,T,F,F,T] t31 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [F,F,T] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t32 : ShortTree := (PR 1 2)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [T,F,T] t32 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t32
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [F,T] t23 = true := checkShortTree_node_of h24_ok t25_ok t32_ok
private def t33 : ShortTree := (PR 4 1)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [T,T] t33 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t33
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [T] t21 = true := checkShortTree_node_of h22_ok t23_ok t33_ok
private def t19 : ShortTree := SN none t20 t21
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1156 1 F [] t19 = true := checkShortTree_node_of rfl t20_ok t21_ok
private theorem st_1156_ok : ∃ st mv, certSigmaS1Tbl.get 1156 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1156) (mv := MF 1 F (LD d8) t19) rfl (checkSigmaMove_freeze_of rfl d8_ok t19_ok)

private def st_1157 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def t34 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1157 0 F [] t34 = true := rfl
private theorem st_1157_ok : ∃ st mv, certSigmaS1Tbl.get 1157 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1157) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)])) t34) rfl (checkSigmaMove_freeze_of rfl rfl t34_ok)

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 2 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1158 sl1 = true := rfl

private def st_1159 : SState := (SS [(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1159 : SState := ⟨st_1159.frags, setBit4 st_1159.lmask 1⟩
private def d35_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 7 d35_tl = true := rfl
private def d36 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d36_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 6) d36 = true := rfl
private def d35_l6 : List DesubTree := d36 :: d35_tl
private theorem d35_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 6 d35_l6 = true := checkDesubChildren_cons_of d36_ok d35_tl_ok
private def d37 : DesubTree := (DL 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 5) d37 = true := rfl
private def d35_l5 : List DesubTree := d37 :: d35_l6
private theorem d35_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 5 d35_l5 = true := checkDesubChildren_cons_of d37_ok d35_l6_ok
private def d38 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d38_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 4) d38 = true := rfl
private def d35_l4 : List DesubTree := d38 :: d35_l5
private theorem d35_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 4 d35_l4 = true := checkDesubChildren_cons_of d38_ok d35_l5_ok
private def d39 : DesubTree := (DL 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 3) d39 = true := rfl
private def d35_l3 : List DesubTree := d39 :: d35_l4
private theorem d35_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 3 d35_l3 = true := checkDesubChildren_cons_of d39_ok d35_l4_ok
private def d40 : DesubTree := (DL 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 2) d40 = true := rfl
private def d35_l2 : List DesubTree := d40 :: d35_l3
private theorem d35_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 2 d35_l2 = true := checkDesubChildren_cons_of d40_ok d35_l3_ok
private def d41 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d41_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 1) d41 = true := rfl
private def d35_l1 : List DesubTree := d41 :: d35_l2
private theorem d35_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 1 d35_l1 = true := checkDesubChildren_cons_of d41_ok d35_l2_ok
private def d42_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d42_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 6 d42_tl = true := rfl
private def d43 : DesubTree := (BS 1 [(DL 3),(DL 3),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d43_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 5) d43 = true := rfl
private def d42_l5 : List DesubTree := d43 :: d42_tl
private theorem d42_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 5 d42_l5 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d44 : DesubTree := (DG 1 1)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 4) d44 = true := rfl
private def d42_l4 : List DesubTree := d44 :: d42_l5
private theorem d42_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 4 d42_l4 = true := checkDesubChildren_cons_of d44_ok d42_l5_ok
private def d45 : DesubTree := (DG 1 1)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 3) d45 = true := rfl
private def d42_l3 : List DesubTree := d45 :: d42_l4
private theorem d42_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 3 d42_l3 = true := checkDesubChildren_cons_of d45_ok d42_l4_ok
private def d46 : DesubTree := (DG 1 1)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 2) d46 = true := rfl
private def d42_l2 : List DesubTree := d46 :: d42_l3
private theorem d42_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 2 d42_l2 = true := checkDesubChildren_cons_of d46_ok d42_l3_ok
private def d47 : DesubTree := (DG 1 1)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 1) d47 = true := rfl
private def d42_l1 : List DesubTree := d47 :: d42_l2
private theorem d42_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 1 d42_l1 = true := checkDesubChildren_cons_of d47_ok d42_l2_ok
private def d48 : DesubTree := (DG 1 1)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl lst_1159 ((A0.setS 0 0).setP 1 0) d48 = true := rfl
private def d42_l0 : List DesubTree := d48 :: d42_l1
private theorem d42_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1159 (A0.setS 0 0) 1 F 0 d42_l0 = true := checkDesubChildren_cons_of d48_ok d42_l1_ok
private def d42 : DesubTree := BP 1 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS1Tbl lst_1159 (A0.setS 0 0) d42 = true := checkDesubTree_branchP_of rfl d42_l0_ok
private def d35_l0 : List DesubTree := d42 :: d35_l1
private theorem d35_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1159 A0 0 T 0 d35_l0 = true := checkDesubChildren_cons_of d42_ok d35_l1_ok
private def d35 : DesubTree := BS 0 d35_l0
private theorem d35_ok : checkDesubTree certSigmaS1Tbl lst_1159 A0 d35 = true := checkDesubTree_branchS_of rfl d35_l0_ok
private def t50 : ShortTree := (SN (some (DF 5)) (PR 5 1) (PR 4 1))
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F] t50 = true := rfl
private def h52 : HereWit := (DF 4)
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_1159 1 [T] h52 = true := rfl
private def h54 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_1159 1 [F,T] h54 = true := rfl
private def h56 : HereWit := (DF 1)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1159 1 [F,F,T] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F,F,F,T] t57 = true := rfl
private def h59 : HereWit := (DF 4)
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_1159 1 [T,F,F,T] h59 = true := rfl
private def h61 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_1159 1 [F,T,F,F,T] h61 = true := rfl
private def t62 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SL (DF 4)))) PF) PF)))
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F,F,T,F,F,T] t62 = true := rfl
private def t63 : ShortTree := PF
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T,F,T,F,F,T] t63 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F,T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t64 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) (PR 1 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) (PR 5 1))) PF) PF)) PF)
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T,T,F,F,T] t64 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t64
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T,F,F,T] t58 = true := checkShortTree_node_of h59_ok t60_ok t64_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F,F,T] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t65 : ShortTree := (PR 5 1)
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T,F,T] t65 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t65
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [F,T] t53 = true := checkShortTree_node_of h54_ok t55_ok t65_ok
private def t66 : ShortTree := (PR 1 2)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T,T] t66 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t66
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [T] t51 = true := checkShortTree_node_of h52_ok t53_ok t66_ok
private def t49 : ShortTree := SN none t50 t51
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1159 1 F [] t49 = true := checkShortTree_node_of rfl t50_ok t51_ok
private theorem st_1159_ok : ∃ st mv, certSigmaS1Tbl.get 1159 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1159) (mv := MF 1 F (LD d35) t49) rfl (checkSigmaMove_freeze_of rfl d35_ok t49_ok)

private def st_1160 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t67 : ShortTree := (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1160 0 T [] t67 = true := rfl
private theorem st_1160_ok : ∃ st mv, certSigmaS1Tbl.get 1160 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1160) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])) t67) rfl (checkSigmaMove_freeze_of rfl rfl t67_ok)

private def st_1161 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] [])] 0)
private def t68 : ShortTree := (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1161 0 T [] t68 = true := rfl
private theorem st_1161_ok : ∃ st mv, certSigmaS1Tbl.get 1161 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1161) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])])) t68) rfl (checkSigmaMove_freeze_of rfl rfl t68_ok)

private def st_1162 : SState := (SS [(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1162 : SState := ⟨st_1162.frags, setBit4 st_1162.lmask 2⟩
private def d69_tl : List DesubTree := [(BP 2 [(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 7 d69_tl = true := rfl
private def d70 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d70_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 6) d70 = true := rfl
private def d69_l6 : List DesubTree := d70 :: d69_tl
private theorem d69_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 6 d69_l6 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d71 : DesubTree := (DL 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 5) d71 = true := rfl
private def d69_l5 : List DesubTree := d71 :: d69_l6
private theorem d69_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 5 d69_l5 = true := checkDesubChildren_cons_of d71_ok d69_l6_ok
private def d72 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d72_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 4) d72 = true := rfl
private def d69_l4 : List DesubTree := d72 :: d69_l5
private theorem d69_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 4 d69_l4 = true := checkDesubChildren_cons_of d72_ok d69_l5_ok
private def d73 : DesubTree := (DL 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 3) d73 = true := rfl
private def d69_l3 : List DesubTree := d73 :: d69_l4
private theorem d69_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 3 d69_l3 = true := checkDesubChildren_cons_of d73_ok d69_l4_ok
private def d74 : DesubTree := (DL 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 2) d74 = true := rfl
private def d69_l2 : List DesubTree := d74 :: d69_l3
private theorem d69_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 2 d69_l2 = true := checkDesubChildren_cons_of d74_ok d69_l3_ok
private def d75 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 1) d75 = true := rfl
private def d69_l1 : List DesubTree := d75 :: d69_l2
private theorem d69_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 1 d69_l1 = true := checkDesubChildren_cons_of d75_ok d69_l2_ok
private def d76 : DesubTree := (BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DG 8 0),(DL 6),(DG 8 0),(DG 8 0),(DL 6),(DL 6),(DL 6)])])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl lst_1162 (A0.setS 0 0) d76 = true := rfl
private def d69_l0 : List DesubTree := d76 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1162 A0 0 T 0 d69_l0 = true := checkDesubChildren_cons_of d76_ok d69_l1_ok
private def d69 : DesubTree := BS 0 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS1Tbl lst_1162 A0 d69 = true := checkDesubTree_branchS_of rfl d69_l0_ok
private def t77 : ShortTree := (SN none (SN (some (HS (SW 1163 1 0 0 0 [7,4,5,3,6,1,2,0]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1164 1 0 0 0 [7,4,5,3,6,1,2,0]))) PF (SN (some (DF 8)) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 5)) (PR 2 2) (PR 5 2)) PF))) PF) (PR 2 2))) (PR 8 1))
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_1162 2 F [] t77 = true := rfl
private theorem st_1162_ok : ∃ st mv, certSigmaS1Tbl.get 1162 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1162) (mv := MF 2 F (LD d69) t77) rfl (checkSigmaMove_freeze_of rfl d69_ok t77_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 7 1))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 7 1)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1163 sl2 = true := rfl

private def st_1165 : SState := (SS [(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1165 : SState := ⟨st_1165.frags, setBit4 st_1165.lmask 1⟩
private def d78_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 7 d78_tl = true := rfl
private def d79 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d79_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 6) d79 = true := rfl
private def d78_l6 : List DesubTree := d79 :: d78_tl
private theorem d78_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 6 d78_l6 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 5) d80 = true := rfl
private def d78_l5 : List DesubTree := d80 :: d78_l6
private theorem d78_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 5 d78_l5 = true := checkDesubChildren_cons_of d80_ok d78_l6_ok
private def d81 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d81_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 4) d81 = true := rfl
private def d78_l4 : List DesubTree := d81 :: d78_l5
private theorem d78_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 4 d78_l4 = true := checkDesubChildren_cons_of d81_ok d78_l5_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 3) d82 = true := rfl
private def d78_l3 : List DesubTree := d82 :: d78_l4
private theorem d78_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 3 d78_l3 = true := checkDesubChildren_cons_of d82_ok d78_l4_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 2) d83 = true := rfl
private def d78_l2 : List DesubTree := d83 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 2 d78_l2 = true := checkDesubChildren_cons_of d83_ok d78_l3_ok
private def d84 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d84_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 1) d84 = true := rfl
private def d78_l1 : List DesubTree := d84 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 1 d78_l1 = true := checkDesubChildren_cons_of d84_ok d78_l2_ok
private def d85 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DG 4 0),(DL 3),(DG 4 0),(DG 4 0),(DL 3),(DL 3),(DL 3)])])
private theorem d85_ok : checkDesubTree certSigmaS1Tbl lst_1165 (A0.setS 0 0) d85 = true := rfl
private def d78_l0 : List DesubTree := d85 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1165 A0 0 T 0 d78_l0 = true := checkDesubChildren_cons_of d85_ok d78_l1_ok
private def d78 : DesubTree := BS 0 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS1Tbl lst_1165 A0 d78 = true := checkDesubTree_branchS_of rfl d78_l0_ok
private def h88 : HereWit := (HS (SW 1166 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_1165 1 [F] h88 = true := rfl
private def h90 : HereWit := (HS (SW 1167 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_1165 1 [F,F] h90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,F] t91 = true := rfl
private def h93 : HereWit := (DF 4)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_1165 1 [F,F,T] h93 = true := rfl
private def h95 : HereWit := (HS (SW 1168 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_1165 1 [F,F,T,F] h95 = true := rfl
private def t96 : ShortTree := (SN (some (HS (SW 1169 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,T,F,F] t96 = true := rfl
private def t97 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,T,F,T] t97 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,T,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t98 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)) PF) PF)
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,T,T] t98 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t98
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t98_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t99 : ShortTree := (PL 4 1)
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F,T] t99 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t99
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [F] t87 = true := checkShortTree_node_of h88_ok t89_ok t99_ok
private def t100 : ShortTree := (PL 4 1)
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [T] t100 = true := rfl
private def t86 : ShortTree := SN none t87 t100
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_1165 1 T [] t86 = true := checkShortTree_node_of rfl t87_ok t100_ok
private theorem st_1165_ok : ∃ st mv, certSigmaS1Tbl.get 1165 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1165) (mv := MF 1 T (LD d78) t86) rfl (checkSigmaMove_freeze_of rfl d78_ok t86_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 2 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1166 sl3 = true := rfl

private def st_1167 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F]),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t101 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1167 0 F [] t101 = true := rfl
private theorem st_1167_ok : ∃ st mv, certSigmaS1Tbl.get 1167 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1167) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0)])) t101) rfl (checkSigmaMove_freeze_of rfl rfl t101_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1168 sl4 = true := rfl

private def st_1170 : SState := (SS [(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 1)
private def lst_1170 : SState := ⟨st_1170.frags, setBit4 st_1170.lmask 1⟩
private def d102_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d102_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 7 d102_tl = true := rfl
private def d103 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d103_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 6) d103 = true := rfl
private def d102_l6 : List DesubTree := d103 :: d102_tl
private theorem d102_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 6 d102_l6 = true := checkDesubChildren_cons_of d103_ok d102_tl_ok
private def d104 : DesubTree := (DR 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 5) d104 = true := rfl
private def d102_l5 : List DesubTree := d104 :: d102_l6
private theorem d102_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 5 d102_l5 = true := checkDesubChildren_cons_of d104_ok d102_l6_ok
private def d105 : DesubTree := (DR 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 4) d105 = true := rfl
private def d102_l4 : List DesubTree := d105 :: d102_l5
private theorem d102_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 4 d102_l4 = true := checkDesubChildren_cons_of d105_ok d102_l5_ok
private def d106 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d106_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 3) d106 = true := rfl
private def d102_l3 : List DesubTree := d106 :: d102_l4
private theorem d102_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 3 d102_l3 = true := checkDesubChildren_cons_of d106_ok d102_l4_ok
private def d107 : DesubTree := (DR 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 2) d107 = true := rfl
private def d102_l2 : List DesubTree := d107 :: d102_l3
private theorem d102_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 2 d102_l2 = true := checkDesubChildren_cons_of d107_ok d102_l3_ok
private def d108_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])]
private theorem d108_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 6 d108_tl = true := rfl
private def d109 : DesubTree := (DG 1 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 5) d109 = true := rfl
private def d108_l5 : List DesubTree := d109 :: d108_tl
private theorem d108_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 5 d108_l5 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d110 : DesubTree := (DG 1 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 4) d110 = true := rfl
private def d108_l4 : List DesubTree := d110 :: d108_l5
private theorem d108_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 4 d108_l4 = true := checkDesubChildren_cons_of d110_ok d108_l5_ok
private def d111 : DesubTree := (DG 1 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 3) d111 = true := rfl
private def d108_l3 : List DesubTree := d111 :: d108_l4
private theorem d108_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 3 d108_l3 = true := checkDesubChildren_cons_of d111_ok d108_l4_ok
private def d112 : DesubTree := (DG 1 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 2) d112 = true := rfl
private def d108_l2 : List DesubTree := d112 :: d108_l3
private theorem d108_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 2 d108_l2 = true := checkDesubChildren_cons_of d112_ok d108_l3_ok
private def d113 : DesubTree := (DG 1 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 1) d113 = true := rfl
private def d108_l1 : List DesubTree := d113 :: d108_l2
private theorem d108_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 1 d108_l1 = true := checkDesubChildren_cons_of d113_ok d108_l2_ok
private def d114 : DesubTree := (DG 1 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl lst_1170 ((A0.setP 0 1).setS 1 0) d114 = true := rfl
private def d108_l0 : List DesubTree := d114 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1170 (A0.setP 0 1) 1 T 0 d108_l0 = true := checkDesubChildren_cons_of d114_ok d108_l1_ok
private def d108 : DesubTree := BS 1 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 1) d108 = true := checkDesubTree_branchS_of rfl d108_l0_ok
private def d102_l1 : List DesubTree := d108 :: d102_l2
private theorem d102_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 1 d102_l1 = true := checkDesubChildren_cons_of d108_ok d102_l2_ok
private def d115 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d115_ok : checkDesubTree certSigmaS1Tbl lst_1170 (A0.setP 0 0) d115 = true := rfl
private def d102_l0 : List DesubTree := d115 :: d102_l1
private theorem d102_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1170 A0 0 F 0 d102_l0 = true := checkDesubChildren_cons_of d115_ok d102_l1_ok
private def d102 : DesubTree := BP 0 d102_l0
private theorem d102_ok : checkDesubTree certSigmaS1Tbl lst_1170 A0 d102 = true := checkDesubTree_branchP_of rfl d102_l0_ok
private def t117 : ShortTree := (PR 4 1)
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F] t117 = true := rfl
private def h119 : HereWit := (HS (SW 1171 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_1170 1 [T] h119 = true := rfl
private def h121 : HereWit := (DF 4)
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_1170 1 [F,T] h121 = true := rfl
private def t122 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (PR 4 1) (SN (some (HS (SW 1172 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HS (SW 1173 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) PF)) PF))) (PR 4 1)) PF)))
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,F,T] t122 = true := rfl
private def t123 : ShortTree := (PR 1 2)
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,F,T] t123 = true := rfl
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,T] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def h125 : HereWit := (HS (SW 1174 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h125_ok : checkHereWit certSigmaS1Tbl st_1170 1 [T,T] h125 = true := rfl
private def h127 : HereWit := (DF 4)
private theorem h127_ok : checkHereWit certSigmaS1Tbl st_1170 1 [F,T,T] h127 = true := rfl
private def h129 : HereWit := (DF 1)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_1170 1 [F,F,T,T] h129 = true := rfl
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,F,F,T,T] t130 = true := rfl
private def h132 : HereWit := (HS (SW 1175 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_1170 1 [T,F,F,T,T] h132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) PF)
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,T,F,F,T,T] t133 = true := rfl
private def t134 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HS (SW 1176 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,T,F,F,T,T] t134 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,F,F,T,T] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,F,T,T] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t135 : ShortTree := (SN (some (HS (SW 1177 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 1)) PF) PF)) PF))) PF) PF)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,F,T,T] t135 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t135
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [F,T,T] t126 = true := checkShortTree_node_of h127_ok t128_ok t135_ok
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,T,T] t136 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t136
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T,T] t124 = true := checkShortTree_node_of h125_ok t126_ok t136_ok
private def t118 : ShortTree := SN (some h119) t120 t124
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [T] t118 = true := checkShortTree_node_of h119_ok t120_ok t124_ok
private def t116 : ShortTree := SN none t117 t118
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1170 1 F [] t116 = true := checkShortTree_node_of rfl t117_ok t118_ok
private theorem st_1170_ok : ∃ st mv, certSigmaS1Tbl.get 1170 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1170) (mv := MF 1 F (LD d102) t116) rfl (checkSigmaMove_freeze_of rfl d102_ok t116_ok)

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1171 sl5 = true := rfl

private def st_1172 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F])] 0)
private def t137 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1172 0 F [] t137 = true := rfl
private theorem st_1172_ok : ∃ st mv, certSigmaS1Tbl.get 1172 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1172) (mv := MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1173 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1175 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1177 sl8 = true := rfl

private def st_1178 : SState := (SS [(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1178 : SState := ⟨st_1178.frags, setBit4 st_1178.lmask 1⟩
private def d138_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d138_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 7 d138_tl = true := rfl
private def d139 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d139_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 6) d139 = true := rfl
private def d138_l6 : List DesubTree := d139 :: d138_tl
private theorem d138_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 6 d138_l6 = true := checkDesubChildren_cons_of d139_ok d138_tl_ok
private def d140 : DesubTree := (DR 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 5) d140 = true := rfl
private def d138_l5 : List DesubTree := d140 :: d138_l6
private theorem d138_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 5 d138_l5 = true := checkDesubChildren_cons_of d140_ok d138_l6_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 4) d141 = true := rfl
private def d138_l4 : List DesubTree := d141 :: d138_l5
private theorem d138_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 4 d138_l4 = true := checkDesubChildren_cons_of d141_ok d138_l5_ok
private def d142 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 3) d142 = true := rfl
private def d138_l3 : List DesubTree := d142 :: d138_l4
private theorem d138_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 3 d138_l3 = true := checkDesubChildren_cons_of d142_ok d138_l4_ok
private def d143 : DesubTree := (DR 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 2) d143 = true := rfl
private def d138_l2 : List DesubTree := d143 :: d138_l3
private theorem d138_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 2 d138_l2 = true := checkDesubChildren_cons_of d143_ok d138_l3_ok
private def d144_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 6 d144_tl = true := rfl
private def d145 : DesubTree := (DG 1 0)
private theorem d145_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 5) d145 = true := rfl
private def d144_l5 : List DesubTree := d145 :: d144_tl
private theorem d144_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 5 d144_l5 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d146 : DesubTree := (DG 1 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 4) d146 = true := rfl
private def d144_l4 : List DesubTree := d146 :: d144_l5
private theorem d144_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 4 d144_l4 = true := checkDesubChildren_cons_of d146_ok d144_l5_ok
private def d147 : DesubTree := (DG 1 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 3) d147 = true := rfl
private def d144_l3 : List DesubTree := d147 :: d144_l4
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 3 d144_l3 = true := checkDesubChildren_cons_of d147_ok d144_l4_ok
private def d148 : DesubTree := (DG 1 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 2) d148 = true := rfl
private def d144_l2 : List DesubTree := d148 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 2 d144_l2 = true := checkDesubChildren_cons_of d148_ok d144_l3_ok
private def d149 : DesubTree := (DG 1 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 1) d149 = true := rfl
private def d144_l1 : List DesubTree := d149 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 1 d144_l1 = true := checkDesubChildren_cons_of d149_ok d144_l2_ok
private def d150 : DesubTree := (DG 1 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl lst_1178 ((A0.setP 0 1).setS 1 0) d150 = true := rfl
private def d144_l0 : List DesubTree := d150 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1178 (A0.setP 0 1) 1 T 0 d144_l0 = true := checkDesubChildren_cons_of d150_ok d144_l1_ok
private def d144 : DesubTree := BS 1 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 1) d144 = true := checkDesubTree_branchS_of rfl d144_l0_ok
private def d138_l1 : List DesubTree := d144 :: d138_l2
private theorem d138_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 1 d138_l1 = true := checkDesubChildren_cons_of d144_ok d138_l2_ok
private def d151 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d151_ok : checkDesubTree certSigmaS1Tbl lst_1178 (A0.setP 0 0) d151 = true := rfl
private def d138_l0 : List DesubTree := d151 :: d138_l1
private theorem d138_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1178 A0 0 F 0 d138_l0 = true := checkDesubChildren_cons_of d151_ok d138_l1_ok
private def d138 : DesubTree := BP 0 d138_l0
private theorem d138_ok : checkDesubTree certSigmaS1Tbl lst_1178 A0 d138 = true := checkDesubTree_branchP_of rfl d138_l0_ok
private def t153 : ShortTree := (PL 4 1)
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [F] t153 = true := rfl
private def h155 : HereWit := (HS (SW 1179 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_1178 1 [T] h155 = true := rfl
private def h157 : HereWit := (DF 4)
private theorem h157_ok : checkHereWit certSigmaS1Tbl st_1178 1 [T,F] h157 = true := rfl
private def h159 : HereWit := (DF 1)
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_1178 1 [T,F,F] h159 = true := rfl
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,F,F] t160 = true := rfl
private def h162 : HereWit := (DF 4)
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1178 1 [T,F,F,T] h162 = true := rfl
private def t163 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PL 5 2) (SN (some (HS (SW 1180 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SL (DF 4)) PF))) PF) PF)))
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,F,T,F] t163 = true := rfl
private def t164 : ShortTree := (SN (some (HS (SW 1181 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 1)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,F,T,T] t164 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,F,T] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t158 : ShortTree := SN (some h159) t160 t161
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,F] t158 = true := checkShortTree_node_of h159_ok t160_ok t161_ok
private def t165 : ShortTree := (PL 5 2)
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F,T] t165 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t165
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t165_ok
private def t166 : ShortTree := (PL 5 2)
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T,T] t166 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t166
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [T] t154 = true := checkShortTree_node_of h155_ok t156_ok t166_ok
private def t152 : ShortTree := SN none t153 t154
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1178 1 T [] t152 = true := checkShortTree_node_of rfl t153_ok t154_ok
private theorem st_1178_ok : ∃ st mv, certSigmaS1Tbl.get 1178 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1178) (mv := MF 1 T (LD d138) t152) rfl (checkSigmaMove_freeze_of rfl d138_ok t152_ok)

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PR 1 1) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1179 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1181 sl10 = true := rfl

private def st_1182 : SState := (SS [(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1182 : SState := ⟨st_1182.frags, setBit4 st_1182.lmask 2⟩
private def d167_tl : List DesubTree := [(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 5 d167_tl = true := rfl
private def d168 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d168_ok : checkDesubTree certSigmaS1Tbl lst_1182 (A0.setP 0 4) d168 = true := rfl
private def d167_l4 : List DesubTree := d168 :: d167_tl
private theorem d167_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 4 d167_l4 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d169 : DesubTree := (BS 2 [(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d169_ok : checkDesubTree certSigmaS1Tbl lst_1182 (A0.setP 0 3) d169 = true := rfl
private def d167_l3 : List DesubTree := d169 :: d167_l4
private theorem d167_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 3 d167_l3 = true := checkDesubChildren_cons_of d169_ok d167_l4_ok
private def d170 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d170_ok : checkDesubTree certSigmaS1Tbl lst_1182 (A0.setP 0 2) d170 = true := rfl
private def d167_l2 : List DesubTree := d170 :: d167_l3
private theorem d167_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 2 d167_l2 = true := checkDesubChildren_cons_of d170_ok d167_l3_ok
private def d171 : DesubTree := (DR 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl lst_1182 (A0.setP 0 1) d171 = true := rfl
private def d167_l1 : List DesubTree := d171 :: d167_l2
private theorem d167_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 1 d167_l1 = true := checkDesubChildren_cons_of d171_ok d167_l2_ok
private def d172 : DesubTree := (DR 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl lst_1182 (A0.setP 0 0) d172 = true := rfl
private def d167_l0 : List DesubTree := d172 :: d167_l1
private theorem d167_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1182 A0 0 F 0 d167_l0 = true := checkDesubChildren_cons_of d172_ok d167_l1_ok
private def d167 : DesubTree := BP 0 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS1Tbl lst_1182 A0 d167 = true := checkDesubTree_branchP_of rfl d167_l0_ok
private def t173 : ShortTree := (SN none (SN (some (HS (SW 1183 1 0 0 0 [7,4,5,3,6,1,0,2]))) (PL 5 1) (SN (some (HS (SW 1184 1 0 0 0 [7,4,5,3,6,1,0,2]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1185 1 0 0 0 [7,4,5,3,6,1,0,2]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 2 1) (PL 5 1)) (PL 5 1))) PF) PF))) (SN (some (DF 2)) (PL 8 1) (PL 2 1)))
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1182 2 T [] t173 = true := rfl
private theorem st_1182_ok : ∃ st mv, certSigmaS1Tbl.get 1182 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1182) (mv := MF 2 T (LD d167) t173) rfl (checkSigmaMove_freeze_of rfl d167_ok t173_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 6 1) (PL 4 0)))),
  (MF 0 T (LD (BP 0 [(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1183 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1185 sl12 = true := rfl

private def st_1186 : SState := (SS [(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1186 : SState := ⟨st_1186.frags, setBit4 st_1186.lmask 1⟩
private def d174_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d174_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 5 d174_tl = true := rfl
private def d175 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d175_ok : checkDesubTree certSigmaS1Tbl lst_1186 (A0.setP 0 4) d175 = true := rfl
private def d174_l4 : List DesubTree := d175 :: d174_tl
private theorem d174_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 4 d174_l4 = true := checkDesubChildren_cons_of d175_ok d174_tl_ok
private def d176 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d176_ok : checkDesubTree certSigmaS1Tbl lst_1186 (A0.setP 0 3) d176 = true := rfl
private def d174_l3 : List DesubTree := d176 :: d174_l4
private theorem d174_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 3 d174_l3 = true := checkDesubChildren_cons_of d176_ok d174_l4_ok
private def d177 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d177_ok : checkDesubTree certSigmaS1Tbl lst_1186 (A0.setP 0 2) d177 = true := rfl
private def d174_l2 : List DesubTree := d177 :: d174_l3
private theorem d174_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 2 d174_l2 = true := checkDesubChildren_cons_of d177_ok d174_l3_ok
private def d178 : DesubTree := (DR 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl lst_1186 (A0.setP 0 1) d178 = true := rfl
private def d174_l1 : List DesubTree := d178 :: d174_l2
private theorem d174_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 1 d174_l1 = true := checkDesubChildren_cons_of d178_ok d174_l2_ok
private def d179 : DesubTree := (DR 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl lst_1186 (A0.setP 0 0) d179 = true := rfl
private def d174_l0 : List DesubTree := d179 :: d174_l1
private theorem d174_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1186 A0 0 F 0 d174_l0 = true := checkDesubChildren_cons_of d179_ok d174_l1_ok
private def d174 : DesubTree := BP 0 d174_l0
private theorem d174_ok : checkDesubTree certSigmaS1Tbl lst_1186 A0 d174 = true := checkDesubTree_branchP_of rfl d174_l0_ok
private def t180 : ShortTree := (SN none (SN (some (HS (SW 1187 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PL 4 1) (SN (some (HS (SW 1188 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PL 1 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1189 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1))) PF) PF))) (SN (some (DF 1)) (PL 4 1) (PL 1 1)))
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1186 1 T [] t180 = true := rfl
private theorem st_1186_ok : ∃ st mv, certSigmaS1Tbl.get 1186 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1186) (mv := MF 1 T (LD d174) t180) rfl (checkSigmaMove_freeze_of rfl d174_ok t180_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (PL 1 1) (PL 0 0)))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PL 1 1) (PL 0 0)) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1187 sl13 = true := rfl

private def st_1189 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T])] 0)
private def t181 : ShortTree := (SN none (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (PL 1 1))) PF) PF))) (SN (some (DF 0)) (PL 1 1) (PL 0 0)))
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1189 0 T [] t181 = true := rfl
private theorem st_1189_ok : ∃ st mv, certSigmaS1Tbl.get 1189 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1189) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t181) rfl (checkSigmaMove_freeze_of rfl rfl t181_ok)

private def st_1190 : SState := (SS [(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 1)
private def lst_1190 : SState := ⟨st_1190.frags, setBit4 st_1190.lmask 1⟩
private def d182_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d182_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 5 d182_tl = true := rfl
private def d183 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d183_ok : checkDesubTree certSigmaS1Tbl lst_1190 (A0.setP 0 4) d183 = true := rfl
private def d182_l4 : List DesubTree := d183 :: d182_tl
private theorem d182_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 4 d182_l4 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d184 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d184_ok : checkDesubTree certSigmaS1Tbl lst_1190 (A0.setP 0 3) d184 = true := rfl
private def d182_l3 : List DesubTree := d184 :: d182_l4
private theorem d182_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 3 d182_l3 = true := checkDesubChildren_cons_of d184_ok d182_l4_ok
private def d185 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl lst_1190 (A0.setP 0 2) d185 = true := rfl
private def d182_l2 : List DesubTree := d185 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 2 d182_l2 = true := checkDesubChildren_cons_of d185_ok d182_l3_ok
private def d186 : DesubTree := (DR 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl lst_1190 (A0.setP 0 1) d186 = true := rfl
private def d182_l1 : List DesubTree := d186 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 1 d182_l1 = true := checkDesubChildren_cons_of d186_ok d182_l2_ok
private def d187 : DesubTree := (DR 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl lst_1190 (A0.setP 0 0) d187 = true := rfl
private def d182_l0 : List DesubTree := d187 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1190 A0 0 F 0 d182_l0 = true := checkDesubChildren_cons_of d187_ok d182_l1_ok
private def d182 : DesubTree := BP 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS1Tbl lst_1190 A0 d182 = true := checkDesubTree_branchP_of rfl d182_l0_ok
private def t189 : ShortTree := (PL 4 1)
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [F] t189 = true := rfl
private def h191 : HereWit := (DF 1)
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_1190 1 [T] h191 = true := rfl
private def h193 : HereWit := (DF 1)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1190 1 [T,F] h193 = true := rfl
private def h195 : HereWit := (DF 4)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_1190 1 [T,F,F] h195 = true := rfl
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,F,F] t196 = true := rfl
private def h198 : HereWit := (HS (SW 1191 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1190 1 [T,F,F,T] h198 = true := rfl
private def t199 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (HS (SW 1192 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,F,T,F] t199 = true := rfl
private def t200 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 1))) PF) PF)) PF) PF)
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,F,T,T] t200 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def t201 : ShortTree := (PL 1 1)
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F,T] t201 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t201
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t201_ok
private def t202 : ShortTree := (PL 1 1)
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T,T] t202 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t202
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [T] t190 = true := checkShortTree_node_of h191_ok t192_ok t202_ok
private def t188 : ShortTree := SN none t189 t190
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1190 1 T [] t188 = true := checkShortTree_node_of rfl t189_ok t190_ok
private theorem st_1190_ok : ∃ st mv, certSigmaS1Tbl.get 1190 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1190) (mv := MF 1 T (LD d182) t188) rfl (checkSigmaMove_freeze_of rfl d182_ok t188_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 1) (PL 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1191 sl14 = true := rfl

private def st_1193 : SState := (SS [(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1193 : SState := ⟨st_1193.frags, setBit4 st_1193.lmask 1⟩
private def d203_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d203_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 7 d203_tl = true := rfl
private def d204 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d204_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 6) d204 = true := rfl
private def d203_l6 : List DesubTree := d204 :: d203_tl
private theorem d203_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 6 d203_l6 = true := checkDesubChildren_cons_of d204_ok d203_tl_ok
private def d205 : DesubTree := (DR 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 5) d205 = true := rfl
private def d203_l5 : List DesubTree := d205 :: d203_l6
private theorem d203_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 5 d203_l5 = true := checkDesubChildren_cons_of d205_ok d203_l6_ok
private def d206 : DesubTree := (DR 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 4) d206 = true := rfl
private def d203_l4 : List DesubTree := d206 :: d203_l5
private theorem d203_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 4 d203_l4 = true := checkDesubChildren_cons_of d206_ok d203_l5_ok
private def d207 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0)])
private theorem d207_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 3) d207 = true := rfl
private def d203_l3 : List DesubTree := d207 :: d203_l4
private theorem d203_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 3 d203_l3 = true := checkDesubChildren_cons_of d207_ok d203_l4_ok
private def d208 : DesubTree := (DR 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 2) d208 = true := rfl
private def d203_l2 : List DesubTree := d208 :: d203_l3
private theorem d203_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 2 d203_l2 = true := checkDesubChildren_cons_of d208_ok d203_l3_ok
private def d209 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d209_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 1) d209 = true := rfl
private def d203_l1 : List DesubTree := d209 :: d203_l2
private theorem d203_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 1 d203_l1 = true := checkDesubChildren_cons_of d209_ok d203_l2_ok
private def d210 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d210_ok : checkDesubTree certSigmaS1Tbl lst_1193 (A0.setP 0 0) d210 = true := rfl
private def d203_l0 : List DesubTree := d210 :: d203_l1
private theorem d203_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1193 A0 0 F 0 d203_l0 = true := checkDesubChildren_cons_of d210_ok d203_l1_ok
private def d203 : DesubTree := BP 0 d203_l0
private theorem d203_ok : checkDesubTree certSigmaS1Tbl lst_1193 A0 d203 = true := checkDesubTree_branchP_of rfl d203_l0_ok
private def t212 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) (SN (some (HS (SW 1194 0 2 0 0 [3,1,0,2,4,5,6,7]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 1) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [F] t212 = true := rfl
private def h214 : HereWit := (HS (SW 1195 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h214_ok : checkHereWit certSigmaS1Tbl st_1193 1 [T] h214 = true := rfl
private def h216 : HereWit := (HS (SW 1196 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_1193 1 [T,F] h216 = true := rfl
private def h218 : HereWit := (DF 1)
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_1193 1 [T,F,F] h218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,F,F] t219 = true := rfl
private def h221 : HereWit := (HS (SW 1197 0 2 0 0 [3,0,1,2,4,5,7,6]))
private theorem h221_ok : checkHereWit certSigmaS1Tbl st_1193 1 [T,F,F,T] h221 = true := rfl
private def t222 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,F,T,F] t222 = true := rfl
private def t223 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 1)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,F,T,T] t223 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t223
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,F,T] t220 = true := checkShortTree_node_of h221_ok t222_ok t223_ok
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,F] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t224 : ShortTree := (PL 4 1)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F,T] t224 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t224
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,F] t215 = true := checkShortTree_node_of h216_ok t217_ok t224_ok
private def t225 : ShortTree := (PL 4 1)
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T,T] t225 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t225
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [T] t213 = true := checkShortTree_node_of h214_ok t215_ok t225_ok
private def t211 : ShortTree := SN none t212 t213
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1193 1 T [] t211 = true := checkShortTree_node_of rfl t212_ok t213_ok
private theorem st_1193_ok : ∃ st mv, certSigmaS1Tbl.get 1193 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1193) (mv := MF 1 T (LD d203) t211) rfl (checkSigmaMove_freeze_of rfl d203_ok t211_ok)

private def st_1194 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t226 : ShortTree := (SN none (PR 0 0) (SN (some (HS (SW 1922 1 0 0 0 [1,0,3,4,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1194 0 F [] t226 = true := rfl
private theorem st_1194_ok : ∃ st mv, certSigmaS1Tbl.get 1194 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1194) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t226) rfl (checkSigmaMove_freeze_of rfl rfl t226_ok)

private def st_1195 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,1] [[F,T,F]] [] [F])] 0)
private def t227 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (HS (SW 1922 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 1 1)))
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1195 0 T [] t227 = true := rfl
private theorem st_1195_ok : ∃ st mv, certSigmaS1Tbl.get 1195 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1195) (mv := MF 0 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) t227) rfl (checkSigmaMove_freeze_of rfl rfl t227_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 1)) (PL 1 1)))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (PL 0 0) (PL 1 1))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1196 sl15 = true := rfl

private def st_1198 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1198 : SState := ⟨st_1198.frags, setBit4 st_1198.lmask 1⟩
private def d228_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d228_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 6 d228_tl = true := rfl
private def d229 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d229_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 5) d229 = true := rfl
private def d228_l5 : List DesubTree := d229 :: d228_tl
private theorem d228_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 5 d228_l5 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d230 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d230_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 4) d230 = true := rfl
private def d228_l4 : List DesubTree := d230 :: d228_l5
private theorem d228_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 4 d228_l4 = true := checkDesubChildren_cons_of d230_ok d228_l5_ok
private def d231 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 3) d231 = true := rfl
private def d228_l3 : List DesubTree := d231 :: d228_l4
private theorem d228_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 3 d228_l3 = true := checkDesubChildren_cons_of d231_ok d228_l4_ok
private def d232_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d232_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 5 d232_tl = true := rfl
private def d233 : DesubTree := (BP 1 [(DG 4 0),(BS 0 [(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])
private theorem d233_ok : checkDesubTree certSigmaS1Tbl lst_1198 ((A0.setP 0 2).setS 1 4) d233 = true := rfl
private def d232_l4 : List DesubTree := d233 :: d232_tl
private theorem d232_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 4 d232_l4 = true := checkDesubChildren_cons_of d233_ok d232_tl_ok
private def d234 : DesubTree := (DG 1 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl lst_1198 ((A0.setP 0 2).setS 1 3) d234 = true := rfl
private def d232_l3 : List DesubTree := d234 :: d232_l4
private theorem d232_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 3 d232_l3 = true := checkDesubChildren_cons_of d234_ok d232_l4_ok
private def d235 : DesubTree := (DG 1 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl lst_1198 ((A0.setP 0 2).setS 1 2) d235 = true := rfl
private def d232_l2 : List DesubTree := d235 :: d232_l3
private theorem d232_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 2 d232_l2 = true := checkDesubChildren_cons_of d235_ok d232_l3_ok
private def d236 : DesubTree := (DG 1 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl lst_1198 ((A0.setP 0 2).setS 1 1) d236 = true := rfl
private def d232_l1 : List DesubTree := d236 :: d232_l2
private theorem d232_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 1 d232_l1 = true := checkDesubChildren_cons_of d236_ok d232_l2_ok
private def d237 : DesubTree := (DG 1 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl lst_1198 ((A0.setP 0 2).setS 1 0) d237 = true := rfl
private def d232_l0 : List DesubTree := d237 :: d232_l1
private theorem d232_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1198 (A0.setP 0 2) 1 T 0 d232_l0 = true := checkDesubChildren_cons_of d237_ok d232_l1_ok
private def d232 : DesubTree := BS 1 d232_l0
private theorem d232_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 2) d232 = true := checkDesubTree_branchS_of rfl d232_l0_ok
private def d228_l2 : List DesubTree := d232 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 2 d228_l2 = true := checkDesubChildren_cons_of d232_ok d228_l3_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 1) d238 = true := rfl
private def d228_l1 : List DesubTree := d238 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 1 d228_l1 = true := checkDesubChildren_cons_of d238_ok d228_l2_ok
private def d239 : DesubTree := (DR 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl lst_1198 (A0.setP 0 0) d239 = true := rfl
private def d228_l0 : List DesubTree := d239 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1198 A0 0 F 0 d228_l0 = true := checkDesubChildren_cons_of d239_ok d228_l1_ok
private def d228 : DesubTree := BP 0 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS1Tbl lst_1198 A0 d228 = true := checkDesubTree_branchP_of rfl d228_l0_ok
private def t241 : ShortTree := (SN (some (DF 5)) (PL 5 2) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 1)) (PL 1 1) (PL 5 2)) (PL 5 2))) PF) PF)))
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [F] t241 = true := rfl
private def h243 : HereWit := (HS (SW 2756 2 0 0 0 [4,7,6,5,3,2,0,1]))
private theorem h243_ok : checkHereWit certSigmaS1Tbl st_1198 1 [T] h243 = true := rfl
private def h245 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h245_ok : checkHereWit certSigmaS1Tbl st_1198 1 [T,F] h245 = true := rfl
private def h247 : HereWit := (DF 1)
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_1198 1 [T,F,F] h247 = true := rfl
private def t248 : ShortTree := PF
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,F,F] t248 = true := rfl
private def h250 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_1198 1 [T,F,F,T] h250 = true := rfl
private def t251 : ShortTree := (SN (some (DF 5)) (PL 5 2) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,F,T,F] t251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 4)) (SL (DF 1)) (PL 5 2))) PF) PF)) PF) PF)
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,F,T,T] t252 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t253 : ShortTree := (PL 1 1)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F,T] t253 = true := rfl
private def t244 : ShortTree := SN (some h245) t246 t253
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,F] t244 = true := checkShortTree_node_of h245_ok t246_ok t253_ok
private def t254 : ShortTree := (PL 1 1)
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T,T] t254 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t254
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [T] t242 = true := checkShortTree_node_of h243_ok t244_ok t254_ok
private def t240 : ShortTree := SN none t241 t242
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1198 1 T [] t240 = true := checkShortTree_node_of rfl t241_ok t242_ok
private theorem st_1198_ok : ∃ st mv, certSigmaS1Tbl.get 1198 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1198) (mv := MF 1 T (LD d228) t240) rfl (checkSigmaMove_freeze_of rfl d228_ok t240_ok)

private def st_1199 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1199 : SState := ⟨st_1199.frags, setBit4 st_1199.lmask 2⟩
private def d255_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d255_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 6 d255_tl = true := rfl
private def d256 : DesubTree := (BS 2 [(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d256_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 5) d256 = true := rfl
private def d255_l5 : List DesubTree := d256 :: d255_tl
private theorem d255_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 5 d255_l5 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 4) d257 = true := rfl
private def d255_l4 : List DesubTree := d257 :: d255_l5
private theorem d255_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 4 d255_l4 = true := checkDesubChildren_cons_of d257_ok d255_l5_ok
private def d258 : DesubTree := (BS 2 [(DG 2 0),(BP 2 [(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d258_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 3) d258 = true := rfl
private def d255_l3 : List DesubTree := d258 :: d255_l4
private theorem d255_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 3 d255_l3 = true := checkDesubChildren_cons_of d258_ok d255_l4_ok
private def d259 : DesubTree := (BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DG 8 0),(DG 8 0),(DG 8 0),(DG 8 0),(DR 6),(DR 6),(DG 8 0)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 2) d259 = true := rfl
private def d255_l2 : List DesubTree := d259 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 2 d255_l2 = true := checkDesubChildren_cons_of d259_ok d255_l3_ok
private def d260 : DesubTree := (DR 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 1) d260 = true := rfl
private def d255_l1 : List DesubTree := d260 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 1 d255_l1 = true := checkDesubChildren_cons_of d260_ok d255_l2_ok
private def d261 : DesubTree := (DR 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl lst_1199 (A0.setP 0 0) d261 = true := rfl
private def d255_l0 : List DesubTree := d261 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1199 A0 0 F 0 d255_l0 = true := checkDesubChildren_cons_of d261_ok d255_l1_ok
private def d255 : DesubTree := BP 0 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS1Tbl lst_1199 A0 d255 = true := checkDesubTree_branchP_of rfl d255_l0_ok
private def t262 : ShortTree := (SN none (SN (some (DF 8)) (PL 5 1) (PL 8 1)) (PL 8 1))
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1199 2 T [] t262 = true := rfl
private theorem st_1199_ok : ∃ st mv, certSigmaS1Tbl.get 1199 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1199) (mv := MF 2 T (LD d255) t262) rfl (checkSigmaMove_freeze_of rfl d255_ok t262_ok)

private def st_1200 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1200 : SState := ⟨st_1200.frags, setBit4 st_1200.lmask 1⟩
private def d263_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d263_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 6 d263_tl = true := rfl
private def d264 : DesubTree := (BS 1 [(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d264_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 5) d264 = true := rfl
private def d263_l5 : List DesubTree := d264 :: d263_tl
private theorem d263_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 5 d263_l5 = true := checkDesubChildren_cons_of d264_ok d263_tl_ok
private def d265 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d265_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 4) d265 = true := rfl
private def d263_l4 : List DesubTree := d265 :: d263_l5
private theorem d263_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 4 d263_l4 = true := checkDesubChildren_cons_of d265_ok d263_l5_ok
private def d266 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d266_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 3) d266 = true := rfl
private def d263_l3 : List DesubTree := d266 :: d263_l4
private theorem d263_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 3 d263_l3 = true := checkDesubChildren_cons_of d266_ok d263_l4_ok
private def d267 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 2) d267 = true := rfl
private def d263_l2 : List DesubTree := d267 :: d263_l3
private theorem d263_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 2 d263_l2 = true := checkDesubChildren_cons_of d267_ok d263_l3_ok
private def d268 : DesubTree := (DR 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 1) d268 = true := rfl
private def d263_l1 : List DesubTree := d268 :: d263_l2
private theorem d263_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 1 d263_l1 = true := checkDesubChildren_cons_of d268_ok d263_l2_ok
private def d269 : DesubTree := (DR 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl lst_1200 (A0.setP 0 0) d269 = true := rfl
private def d263_l0 : List DesubTree := d269 :: d263_l1
private theorem d263_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1200 A0 0 F 0 d263_l0 = true := checkDesubChildren_cons_of d269_ok d263_l1_ok
private def d263 : DesubTree := BP 0 d263_l0
private theorem d263_ok : checkDesubTree certSigmaS1Tbl lst_1200 A0 d263 = true := checkDesubTree_branchP_of rfl d263_l0_ok
private def h272 : HereWit := (DF 4)
private theorem h272_ok : checkHereWit certSigmaS1Tbl st_1200 1 [F] h272 = true := rfl
private def h274 : HereWit := (HS (SW 1201 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1200 1 [F,F] h274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,F] t275 = true := rfl
private def h277 : HereWit := (DF 4)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_1200 1 [F,F,T] h277 = true := rfl
private def h279 : HereWit := (HS (SW 1202 0 2 0 0 [3,1,0,2,4,5,6,7]))
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_1200 1 [F,F,T,F] h279 = true := rfl
private def t280 : ShortTree := (SN (some (HS (SW 1203 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,T,F,F] t280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,T,F,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,T,F] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t282 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)) PF) PF)
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,T,T] t282 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t282
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F,T] t276 = true := checkShortTree_node_of h277_ok t278_ok t282_ok
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t283 : ShortTree := (PL 4 1)
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F,T] t283 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t283
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [F] t271 = true := checkShortTree_node_of h272_ok t273_ok t283_ok
private def t284 : ShortTree := (PL 4 1)
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [T] t284 = true := rfl
private def t270 : ShortTree := SN none t271 t284
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1200 1 T [] t270 = true := checkShortTree_node_of rfl t271_ok t284_ok
private theorem st_1200_ok : ∃ st mv, certSigmaS1Tbl.get 1200 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1200) (mv := MF 1 T (LD d263) t270) rfl (checkSigmaMove_freeze_of rfl d263_ok t270_ok)

private def st_1201 : SState := (SS [(SF [0] [] [F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [1,1] [[T,T]] [] [T])] 0)
private def t285 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1201 0 F [] t285 = true := rfl
private theorem st_1201_ok : ∃ st mv, certSigmaS1Tbl.get 1201 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1201) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0)])) t285) rfl (checkSigmaMove_freeze_of rfl rfl t285_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1202 sl16 = true := rfl

private def st_1204 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2] [] [T,T] [T,T])] 1)
private def h288 : HereWit := (DF 4)
private theorem h288_ok : checkHereWit certSigmaS1Tbl st_1204 1 [F] h288 = true := rfl
private def h290 : HereWit := (HS (SW 1205 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_1204 1 [F,F] h290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,F] t291 = true := rfl
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_1204 1 [F,F,T] h293 = true := rfl
private def h295 : HereWit := (HS (SW 1206 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_1204 1 [F,F,T,F] h295 = true := rfl
private def t296 : ShortTree := (SN (some (HS (SW 1207 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,T,F,F] t296 = true := rfl
private def t297 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,T,F,T] t297 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,T,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t298 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,T,T] t298 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t298
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t298_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t299 : ShortTree := (PL 4 0)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F,T] t299 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t299
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [F] t287 = true := checkShortTree_node_of h288_ok t289_ok t299_ok
private def t300 : ShortTree := (PL 4 0)
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [T] t300 = true := rfl
private def t286 : ShortTree := SN none t287 t300
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1204 1 T [] t286 = true := checkShortTree_node_of rfl t287_ok t300_ok
private theorem st_1204_ok : ∃ st mv, certSigmaS1Tbl.get 1204 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1204) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t286) rfl (checkSigmaMove_freeze_of rfl rfl t286_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1205 sl17 = true := rfl

private def st_1208 : SState := (SS [(SF [0] [] [F] [F]),(SF [0] [] [T,F] [T,F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,0] [[T,F]] [] [])] 0)
private def t301 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 3 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 3)) (PL 1 0) (PL 3 1)))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1208 0 T [] t301 = true := rfl
private theorem st_1208_ok : ∃ st mv, certSigmaS1Tbl.get 1208 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1208) (mv := MF 0 T (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def st_1209 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F] [F])] 1)
private def lst_1209 : SState := ⟨st_1209.frags, setBit4 st_1209.lmask 1⟩
private def d302_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 7 d302_tl = true := rfl
private def d303 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 6) d303 = true := rfl
private def d302_l6 : List DesubTree := d303 :: d302_tl
private theorem d302_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 6 d302_l6 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d304 : DesubTree := (DL 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 5) d304 = true := rfl
private def d302_l5 : List DesubTree := d304 :: d302_l6
private theorem d302_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 5 d302_l5 = true := checkDesubChildren_cons_of d304_ok d302_l6_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 4) d305 = true := rfl
private def d302_l4 : List DesubTree := d305 :: d302_l5
private theorem d302_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 4 d302_l4 = true := checkDesubChildren_cons_of d305_ok d302_l5_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 3) d306 = true := rfl
private def d302_l3 : List DesubTree := d306 :: d302_l4
private theorem d302_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 3 d302_l3 = true := checkDesubChildren_cons_of d306_ok d302_l4_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 2) d307 = true := rfl
private def d302_l2 : List DesubTree := d307 :: d302_l3
private theorem d302_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 2 d302_l2 = true := checkDesubChildren_cons_of d307_ok d302_l3_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 1) d308 = true := rfl
private def d302_l1 : List DesubTree := d308 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 1 d302_l1 = true := checkDesubChildren_cons_of d308_ok d302_l2_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl lst_1209 (A0.setS 0 0) d309 = true := rfl
private def d302_l0 : List DesubTree := d309 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1209 A0 0 T 0 d302_l0 = true := checkDesubChildren_cons_of d309_ok d302_l1_ok
private def d302 : DesubTree := BS 0 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl lst_1209 A0 d302 = true := checkDesubTree_branchS_of rfl d302_l0_ok
private def t311 : ShortTree := (PR 6 1)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F] t311 = true := rfl
private def h313 : HereWit := (HS (SW 1210 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_1209 1 [T] h313 = true := rfl
private def h315 : HereWit := (DF 4)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_1209 1 [F,T] h315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (HS (SW 1211 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 6)))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1212 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF))) (PR 6 1)) PF)))
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F,F,T] t316 = true := rfl
private def t317 : ShortTree := (PR 2 2)
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T,F,T] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def h319 : HereWit := (HS (SW 1213 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h319_ok : checkHereWit certSigmaS1Tbl st_1209 1 [T,T] h319 = true := rfl
private def h321 : HereWit := (DF 4)
private theorem h321_ok : checkHereWit certSigmaS1Tbl st_1209 1 [F,T,T] h321 = true := rfl
private def h323 : HereWit := (DF 2)
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_1209 1 [F,F,T,T] h323 = true := rfl
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F,F,F,T,T] t324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF))
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T,F,F,T,T] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F,F,T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t326 : ShortTree := (SN (some (HS (SW 1214 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 4)) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) PF)) PF))) PF) PF)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T,F,T,T] t326 = true := rfl
private def t320 : ShortTree := SN (some h321) t322 t326
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [F,T,T] t320 = true := checkShortTree_node_of h321_ok t322_ok t326_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T,T,T] t327 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t327
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T,T] t318 = true := checkShortTree_node_of h319_ok t320_ok t327_ok
private def t312 : ShortTree := SN (some h313) t314 t318
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [T] t312 = true := checkShortTree_node_of h313_ok t314_ok t318_ok
private def t310 : ShortTree := SN none t311 t312
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1209 1 F [] t310 = true := checkShortTree_node_of rfl t311_ok t312_ok
private theorem st_1209_ok : ∃ st mv, certSigmaS1Tbl.get 1209 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1209) (mv := MF 1 F (LD d302) t310) rfl (checkSigmaMove_freeze_of rfl d302_ok t310_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 2 1) (PR 3 1))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1210 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1213 sl19 = true := rfl

private def st_1215 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F])] 1)
private def lst_1215 : SState := ⟨st_1215.frags, setBit4 st_1215.lmask 1⟩
private def d328_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 7 d328_tl = true := rfl
private def d329 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1)])
private theorem d329_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 6) d329 = true := rfl
private def d328_l6 : List DesubTree := d329 :: d328_tl
private theorem d328_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 6 d328_l6 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d330 : DesubTree := (DL 0)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 5) d330 = true := rfl
private def d328_l5 : List DesubTree := d330 :: d328_l6
private theorem d328_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 5 d328_l5 = true := checkDesubChildren_cons_of d330_ok d328_l6_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 4) d331 = true := rfl
private def d328_l4 : List DesubTree := d331 :: d328_l5
private theorem d328_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 4 d328_l4 = true := checkDesubChildren_cons_of d331_ok d328_l5_ok
private def d332 : DesubTree := (DL 0)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 3) d332 = true := rfl
private def d328_l3 : List DesubTree := d332 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 3 d328_l3 = true := checkDesubChildren_cons_of d332_ok d328_l4_ok
private def d333 : DesubTree := (DL 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 2) d333 = true := rfl
private def d328_l2 : List DesubTree := d333 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 2 d328_l2 = true := checkDesubChildren_cons_of d333_ok d328_l3_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 1) d334 = true := rfl
private def d328_l1 : List DesubTree := d334 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 1 d328_l1 = true := checkDesubChildren_cons_of d334_ok d328_l2_ok
private def d335 : DesubTree := (DL 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl lst_1215 (A0.setS 0 0) d335 = true := rfl
private def d328_l0 : List DesubTree := d335 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1215 A0 0 T 0 d328_l0 = true := checkDesubChildren_cons_of d335_ok d328_l1_ok
private def d328 : DesubTree := BS 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl lst_1215 A0 d328 = true := checkDesubTree_branchS_of rfl d328_l0_ok
private def t336 : ShortTree := (SN none (PR 6 1) (SN (some (HS (SW 1216 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (HS (SW 1217 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (PR 7 1) (PR 6 1)) PF))) (PR 2 2)) (PR 7 1)))
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_1215 1 F [] t336 = true := rfl
private theorem st_1215_ok : ∃ st mv, certSigmaS1Tbl.get 1215 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1215) (mv := MF 1 F (LD d328) t336) rfl (checkSigmaMove_freeze_of rfl d328_ok t336_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 2 1) (PR 3 1))) (PR 0 0)) (PR 1 0))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1216 sl20 = true := rfl

private def st_1218 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1218 : SState := ⟨st_1218.frags, setBit4 st_1218.lmask 1⟩
private def d337_tl : List DesubTree := [(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d337_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 7 d337_tl = true := rfl
private def d338 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)])
private theorem d338_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 6) d338 = true := rfl
private def d337_l6 : List DesubTree := d338 :: d337_tl
private theorem d337_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 6 d337_l6 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DL 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 5) d339 = true := rfl
private def d337_l5 : List DesubTree := d339 :: d337_l6
private theorem d337_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 5 d337_l5 = true := checkDesubChildren_cons_of d339_ok d337_l6_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 4) d340 = true := rfl
private def d337_l4 : List DesubTree := d340 :: d337_l5
private theorem d337_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 4 d337_l4 = true := checkDesubChildren_cons_of d340_ok d337_l5_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 3) d341 = true := rfl
private def d337_l3 : List DesubTree := d341 :: d337_l4
private theorem d337_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 3 d337_l3 = true := checkDesubChildren_cons_of d341_ok d337_l4_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 2) d342 = true := rfl
private def d337_l2 : List DesubTree := d342 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 2 d337_l2 = true := checkDesubChildren_cons_of d342_ok d337_l3_ok
private def d343 : DesubTree := (DL 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 1) d343 = true := rfl
private def d337_l1 : List DesubTree := d343 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 1 d337_l1 = true := checkDesubChildren_cons_of d343_ok d337_l2_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl lst_1218 (A0.setS 0 0) d344 = true := rfl
private def d337_l0 : List DesubTree := d344 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1218 A0 0 T 0 d337_l0 = true := checkDesubChildren_cons_of d344_ok d337_l1_ok
private def d337 : DesubTree := BS 0 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS1Tbl lst_1218 A0 d337 = true := checkDesubTree_branchS_of rfl d337_l0_ok
private def h347 : HereWit := (DF 2)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F] h347 = true := rfl
private def t348 : ShortTree := (PR 2 2)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F] t348 = true := rfl
private def h350 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F] h350 = true := rfl
private def h352 : HereWit := (DF 4)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,T,F] h352 = true := rfl
private def h354 : HereWit := (DF 2)
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,F,T,F] h354 = true := rfl
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,F,T,F] t355 = true := rfl
private def h357 : HereWit := (DF 2)
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F,F,T,F] h357 = true := rfl
private def t358 : ShortTree := (PR 2 2)
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F,F,T,F] t358 = true := rfl
private def h360 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,T,F,F,T,F] h360 = true := rfl
private def t361 : ShortTree := (SN (some (DF 4)) (PR 7 2) (PR 2 2))
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,T,F,F,T,F] t361 = true := rfl
private def t362 : ShortTree := PF
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,T,F,F,T,F] t362 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F,F,T,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,F,T,F] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t353 : ShortTree := SN (some h354) t355 t356
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,T,F] t353 = true := checkShortTree_node_of h354_ok t355_ok t356_ok
private def t363 : ShortTree := PF
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,T,F] t363 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t363
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t363_ok
private def t364 : ShortTree := (PR 7 2)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F] t364 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t364
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t364_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def h366 : HereWit := (HS (SW 2693 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h366_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T] h366 = true := rfl
private def h368 : HereWit := (DF 4)
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,T] h368 = true := rfl
private def h370 : HereWit := (DF 2)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,F,T] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,F,T] t371 = true := rfl
private def h373 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F,F,T] h373 = true := rfl
private def h375 : HereWit := (DF 4)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,T,F,F,T] h375 = true := rfl
private def h377 : HereWit := (DF 2)
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,F,T,F,F,T] h377 = true := rfl
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,F,T,F,F,T] t378 = true := rfl
private def h380 : HereWit := (DF 2)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F,F,T,F,F,T] h380 = true := rfl
private def t381 : ShortTree := PF
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F,F,T,F,F,T] t381 = true := rfl
private def h383 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,T,F,F,T,F,F,T] h383 = true := rfl
private def t384 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 7)) (PR 7 2) (SL (DF 4)))) PF)
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,T,F,F,T,F,F,T] t384 = true := rfl
private def t385 : ShortTree := PF
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,T,F,F,T,F,F,T] t385 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t385
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F,F,T,F,F,T] t382 = true := checkShortTree_node_of h383_ok t384_ok t385_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,F,T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,T,F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,T,F,F,T] t386 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t386
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F,F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t386_ok
private def h388 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,T,F,F,T] h388 = true := rfl
private def h390 : HereWit := (DF 4)
private theorem h390_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,T,T,F,F,T] h390 = true := rfl
private def t391 : ShortTree := (PR 7 2)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,T,T,F,F,T] t391 = true := rfl
private def h393 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h393_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F,T,T,F,F,T] h393 = true := rfl
private def h395 : HereWit := (DF 4)
private theorem h395_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,T,F,T,T,F,F,T] h395 = true := rfl
private def h397 : HereWit := (DF 2)
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_1218 1 [F,F,T,F,T,T,F,F,T] h397 = true := rfl
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,F,T,F,T,T,F,F,T] t398 = true := rfl
private def h400 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_1218 1 [T,F,F,T,F,T,T,F,F,T] h400 = true := rfl
private def t401 : ShortTree := (SN (some (DF 4)) (SL (DF 2)) PF)
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F,F,T,F,T,T,F,F,T] t401 = true := rfl
private def t402 : ShortTree := (PR 2 2)
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F,F,T,F,T,T,F,F,T] t402 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,F,T,F,T,T,F,F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,T,F,T,T,F,F,T] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t403 : ShortTree := PF
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,T,F,T,T,F,F,T] t403 = true := rfl
private def t394 : ShortTree := SN (some h395) t396 t403
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,F,T,T,F,F,T] t394 = true := checkShortTree_node_of h395_ok t396_ok t403_ok
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F,T,T,F,F,T] t404 = true := rfl
private def t392 : ShortTree := SN (some h393) t394 t404
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,T,T,F,F,T] t392 = true := checkShortTree_node_of h393_ok t394_ok t404_ok
private def t389 : ShortTree := SN (some h390) t391 t392
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T,T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t392_ok
private def t405 : ShortTree := PF
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,T,F,F,T] t405 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t405
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T,F,F,T] t387 = true := checkShortTree_node_of h388_ok t389_ok t405_ok
private def t372 : ShortTree := SN (some h373) t374 t387
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,F,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t387_ok
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t406 : ShortTree := (PR 2 2)
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,F,T] t406 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t406
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [F,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t406_ok
private def t407 : ShortTree := (PR 7 2)
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T,T] t407 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t407
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [T] t365 = true := checkShortTree_node_of h366_ok t367_ok t407_ok
private def t345 : ShortTree := SN none t346 t365
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_1218 1 F [] t345 = true := checkShortTree_node_of rfl t346_ok t365_ok
private theorem st_1218_ok : ∃ st mv, certSigmaS1Tbl.get 1218 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1218) (mv := MF 1 F (LD d337) t345) rfl (checkSigmaMove_freeze_of rfl d337_ok t345_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 4)) (SN (some (DF 0)) PF (SN (some (HS (SW 1923 1 0 0 0 [0,1,3,4,2]))) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1219 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 3),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(DL 3),(DL 3),(DL 2),(DL 2),(DL 2)])) (SN none (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 2 0) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1220 sl22 = true := rfl

private def st_1221 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F])] 1)
private def lst_1221 : SState := ⟨st_1221.frags, setBit4 st_1221.lmask 1⟩
private def d408_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 4),(DG 6 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d408_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 9 d408_tl = true := rfl
private def d409 : DesubTree := (BP 1 [(DG 2 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 4),(DG 6 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d409_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 8) d409 = true := rfl
private def d408_l8 : List DesubTree := d409 :: d408_tl
private theorem d408_l8_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 8 d408_l8 = true := checkDesubChildren_cons_of d409_ok d408_tl_ok
private def d410 : DesubTree := (DL 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 7) d410 = true := rfl
private def d408_l7 : List DesubTree := d410 :: d408_l8
private theorem d408_l7_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 7 d408_l7 = true := checkDesubChildren_cons_of d410_ok d408_l8_ok
private def d411 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DG 2 1)])
private theorem d411_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 6) d411 = true := rfl
private def d408_l6 : List DesubTree := d411 :: d408_l7
private theorem d408_l6_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 6 d408_l6 = true := checkDesubChildren_cons_of d411_ok d408_l7_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 5) d412 = true := rfl
private def d408_l5 : List DesubTree := d412 :: d408_l6
private theorem d408_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 5 d408_l5 = true := checkDesubChildren_cons_of d412_ok d408_l6_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 4) d413 = true := rfl
private def d408_l4 : List DesubTree := d413 :: d408_l5
private theorem d408_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 4 d408_l4 = true := checkDesubChildren_cons_of d413_ok d408_l5_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 3) d414 = true := rfl
private def d408_l3 : List DesubTree := d414 :: d408_l4
private theorem d408_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 3 d408_l3 = true := checkDesubChildren_cons_of d414_ok d408_l4_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 2) d415 = true := rfl
private def d408_l2 : List DesubTree := d415 :: d408_l3
private theorem d408_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 2 d408_l2 = true := checkDesubChildren_cons_of d415_ok d408_l3_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 1) d416 = true := rfl
private def d408_l1 : List DesubTree := d416 :: d408_l2
private theorem d408_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 1 d408_l1 = true := checkDesubChildren_cons_of d416_ok d408_l2_ok
private def d417 : DesubTree := (DL 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl lst_1221 (A0.setS 0 0) d417 = true := rfl
private def d408_l0 : List DesubTree := d417 :: d408_l1
private theorem d408_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1221 A0 0 T 0 d408_l0 = true := checkDesubChildren_cons_of d417_ok d408_l1_ok
private def d408 : DesubTree := BS 0 d408_l0
private theorem d408_ok : checkDesubTree certSigmaS1Tbl lst_1221 A0 d408 = true := checkDesubTree_branchS_of rfl d408_l0_ok
private def t419 : ShortTree := (SN (some (HS (SW 2699 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 7)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HD (BP 0 [(DR 4),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4),(DR 4),(DR 0)]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 7 1) (PR 2 2)) PF))) PF) (PR 7 1)))
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [F] t419 = true := rfl
private def h421 : HereWit := (DF 6)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_1221 1 [T] h421 = true := rfl
private def h423 : HereWit := (DF 2)
private theorem h423_ok : checkHereWit certSigmaS1Tbl st_1221 1 [F,T] h423 = true := rfl
private def h425 : HereWit := (DF 6)
private theorem h425_ok : checkHereWit certSigmaS1Tbl st_1221 1 [F,F,T] h425 = true := rfl
private def t426 : ShortTree := PF
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [F,F,F,T] t426 = true := rfl
private def h428 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_1221 1 [T,F,F,T] h428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (PR 7 1) (SL (DF 2)))) PF) PF))) PF)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [F,T,F,F,T] t429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 6 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [T,T,F,F,T] t430 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [T,F,F,T] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [F,F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t431 : ShortTree := (PR 2 2)
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [T,F,T] t431 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t431
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [F,T] t422 = true := checkShortTree_node_of h423_ok t424_ok t431_ok
private def t432 : ShortTree := (PR 6 1)
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [T,T] t432 = true := rfl
private def t420 : ShortTree := SN (some h421) t422 t432
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [T] t420 = true := checkShortTree_node_of h421_ok t422_ok t432_ok
private def t418 : ShortTree := SN none t419 t420
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1221 1 F [] t418 = true := checkShortTree_node_of rfl t419_ok t420_ok
private theorem st_1221_ok : ∃ st mv, certSigmaS1Tbl.get 1221 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1221) (mv := MF 1 F (LD d408) t418) rfl (checkSigmaMove_freeze_of rfl d408_ok t418_ok)

private def st_1222 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [F,T,T] [F,T])] 0)
private def h435 : HereWit := (HS (SW 1924 1 0 0 0 [1,2,0]))
private theorem h435_ok : checkHereWit certSigmaS1Tbl st_1222 0 [F] h435 = true := rfl
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_1222 0 [F,F] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,F,F] t438 = true := rfl
private def h440 : HereWit := (DF 2)
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_1222 0 [F,F,T] h440 = true := rfl
private def t441 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,F,T,F] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,F,T,T] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,F,T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := (PL 1 0)
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F,T] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [F] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t444 : ShortTree := (PL 1 0)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [T] t444 = true := rfl
private def t433 : ShortTree := SN none t434 t444
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1222 0 T [] t433 = true := checkShortTree_node_of rfl t434_ok t444_ok
private theorem st_1222_ok : ∃ st mv, certSigmaS1Tbl.get 1222 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1222) (mv := MF 0 T (LD (BS 0 [(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t433) rfl (checkSigmaMove_freeze_of rfl rfl t433_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1223 sl23 = true := rfl

private def st_1224 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F] [F]),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1224 : SState := ⟨st_1224.frags, setBit4 st_1224.lmask 2⟩
private def d445_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(BP 2 [(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1224 A0 0 T 1 d445_tl = true := rfl
private def d446 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DR 5)])
private theorem d446_ok : checkDesubTree certSigmaS1Tbl lst_1224 (A0.setS 0 0) d446 = true := rfl
private def d445_l0 : List DesubTree := d446 :: d445_tl
private theorem d445_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1224 A0 0 T 0 d445_l0 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d445 : DesubTree := BS 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS1Tbl lst_1224 A0 d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def t448 : ShortTree := (SN (some (HS (SW 1225 1 0 0 0 [4,6,0,5,2,1,3]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (HS (SW 1226 1 0 0 0 [4,6,0,5,2,1,3]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (PR 5 0)) PF))) PF) (PR 3 2)))
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [F] t448 = true := rfl
private def h450 : HereWit := (DF 3)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_1224 2 [T] h450 = true := rfl
private def h452 : HereWit := (DF 5)
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_1224 2 [F,T] h452 = true := rfl
private def h454 : HereWit := (DF 8)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_1224 2 [F,F,T] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [F,F,F,T] t455 = true := rfl
private def h457 : HereWit := (HS (SW 1227 1 0 0 0 [4,6,0,5,2,1,3]))
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_1224 2 [T,F,F,T] h457 = true := rfl
private def t458 : ShortTree := (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (HS (SW 1228 1 0 0 0 [4,6,0,5,2,1,3]))) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [F,T,F,F,T] t458 = true := rfl
private def t459 : ShortTree := (SN (some (DF 3)) (SN (some (DF 8)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SL (DF 5)) PF) (PR 5 0))) PF) PF)) PF)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [T,T,F,F,T] t459 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [T,F,F,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [F,F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t460 : ShortTree := (PR 5 0)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [T,F,T] t460 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t460
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [F,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t460_ok
private def t461 : ShortTree := (PR 3 2)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [T,T] t461 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t461
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [T] t449 = true := checkShortTree_node_of h450_ok t451_ok t461_ok
private def t447 : ShortTree := SN none t448 t449
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1224 2 F [] t447 = true := checkShortTree_node_of rfl t448_ok t449_ok
private theorem st_1224_ok : ∃ st mv, certSigmaS1Tbl.get 1224 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1224) (mv := MF 2 F (LD d445) t447) rfl (checkSigmaMove_freeze_of rfl d445_ok t447_ok)

private def sl24 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 3),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(BP 1 [(DR 3),(DR 3),(DR 2),(DG 6 0),(DR 2),(DR 2),(DR 3),(DR 3),(DR 2)]),(DL 3),(DL 2),(DL 2),(DL 2)])) (SN none (SN (some (DF 3)) (PR 2 0) (PR 3 0)) (PR 6 1))),
  (MF 1 F (LD (BP 1 [(DR 3),(DR 3),(DR 2),(DR 3),(DR 2),(DR 2),(DR 3),(DR 3),(DR 2)])) (SN none (SN (some (DF 3)) (PR 2 0) (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 2 0) (PR 3 0))) PF) (PR 3 0))) (PR 3 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1225 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 3),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(DL 3),(DL 3),(DL 2),(DL 2),(DL 2)])) (SN none (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 2 0) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0))),
  (MF 1 T (LD (BS 1 [(DL 3),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(DL 3),(DL 3),(DL 2),(DL 2),(DL 2)])) (SN none (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 2 0) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1227 sl25 = true := rfl

private def st_1229 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F])] 1)
private def lst_1229 : SState := ⟨st_1229.frags, setBit4 st_1229.lmask 1⟩
private def d462_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1229 A0 0 T 1 d462_tl = true := rfl
private def d463 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl lst_1229 (A0.setS 0 0) d463 = true := rfl
private def d462_l0 : List DesubTree := d463 :: d462_tl
private theorem d462_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1229 A0 0 T 0 d462_l0 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d462 : DesubTree := BS 0 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS1Tbl lst_1229 A0 d462 = true := checkDesubTree_branchS_of rfl d462_l0_ok
private def t465 : ShortTree := (SN (some (HS (SW 1230 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1231 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) PF) (PR 2 2)))
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [F] t465 = true := rfl
private def h467 : HereWit := (DF 2)
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_1229 1 [T] h467 = true := rfl
private def h469 : HereWit := (DF 4)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_1229 1 [F,T] h469 = true := rfl
private def h471 : HereWit := (DF 6)
private theorem h471_ok : checkHereWit certSigmaS1Tbl st_1229 1 [F,F,T] h471 = true := rfl
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [F,F,F,T] t472 = true := rfl
private def h474 : HereWit := (HS (SW 1232 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h474_ok : checkHereWit certSigmaS1Tbl st_1229 1 [T,F,F,T] h474 = true := rfl
private def t475 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (HS (SW 1233 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [F,T,F,F,T] t475 = true := rfl
private def t476 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [T,T,F,F,T] t476 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [T,F,F,T] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [F,F,T] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t477 : ShortTree := (PR 4 0)
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [T,F,T] t477 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t477
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t477_ok
private def t478 : ShortTree := (PR 2 2)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [T,T] t478 = true := rfl
private def t466 : ShortTree := SN (some h467) t468 t478
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [T] t466 = true := checkShortTree_node_of h467_ok t468_ok t478_ok
private def t464 : ShortTree := SN none t465 t466
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_1229 1 F [] t464 = true := checkShortTree_node_of rfl t465_ok t466_ok
private theorem st_1229_ok : ∃ st mv, certSigmaS1Tbl.get 1229 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1229) (mv := MF 1 F (LD d462) t464) rfl (checkSigmaMove_freeze_of rfl d462_ok t464_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (PR 3 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1230 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1232 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 4 1)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1234 sl28 = true := rfl

private def st_1235 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,F,T] [F,F,T])] 1)
private def t479 : ShortTree := (SN none (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1236 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) (PR 4 0)) (PR 2 2)))
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1235 1 F [] t479 = true := rfl
private theorem st_1235_ok : ∃ st mv, certSigmaS1Tbl.get 1235 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1235) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t479) rfl (checkSigmaMove_freeze_of rfl rfl t479_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1236 sl29 = true := rfl

private def st_1237 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T])] 1)
private def lst_1237 : SState := ⟨st_1237.frags, setBit4 st_1237.lmask 1⟩
private def d480_tl : List DesubTree := [(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1237 A0 0 T 4 d480_tl = true := rfl
private def d481 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl lst_1237 (A0.setS 0 3) d481 = true := rfl
private def d480_l3 : List DesubTree := d481 :: d480_tl
private theorem d480_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1237 A0 0 T 3 d480_l3 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d482 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl lst_1237 (A0.setS 0 2) d482 = true := rfl
private def d480_l2 : List DesubTree := d482 :: d480_l3
private theorem d480_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1237 A0 0 T 2 d480_l2 = true := checkDesubChildren_cons_of d482_ok d480_l3_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl lst_1237 (A0.setS 0 1) d483 = true := rfl
private def d480_l1 : List DesubTree := d483 :: d480_l2
private theorem d480_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1237 A0 0 T 1 d480_l1 = true := checkDesubChildren_cons_of d483_ok d480_l2_ok
private def d484 : DesubTree := (DL 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl lst_1237 (A0.setS 0 0) d484 = true := rfl
private def d480_l0 : List DesubTree := d484 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1237 A0 0 T 0 d480_l0 = true := checkDesubChildren_cons_of d484_ok d480_l1_ok
private def d480 : DesubTree := BS 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS1Tbl lst_1237 A0 d480 = true := checkDesubTree_branchS_of rfl d480_l0_ok
private def t486 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 6 1))
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [F] t486 = true := rfl
private def h488 : HereWit := (DF 6)
private theorem h488_ok : checkHereWit certSigmaS1Tbl st_1237 1 [T] h488 = true := rfl
private def h490 : HereWit := (HS (SW 1238 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h490_ok : checkHereWit certSigmaS1Tbl st_1237 1 [F,T] h490 = true := rfl
private def h492 : HereWit := (DF 2)
private theorem h492_ok : checkHereWit certSigmaS1Tbl st_1237 1 [F,F,T] h492 = true := rfl
private def t493 : ShortTree := PF
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [F,F,F,T] t493 = true := rfl
private def h495 : HereWit := (DF 4)
private theorem h495_ok : checkHereWit certSigmaS1Tbl st_1237 1 [T,F,F,T] h495 = true := rfl
private def t496 : ShortTree := (SN (some (HS (SW 1239 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 6)))) PF) PF))) PF)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [F,T,F,F,T] t496 = true := rfl
private def t497 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [T,T,F,F,T] t497 = true := rfl
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [T,F,F,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [F,F,T] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t498 : ShortTree := (PR 2 2)
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [T,F,T] t498 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t498
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [F,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t498_ok
private def t499 : ShortTree := (PR 4 0)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [T,T] t499 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t499
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [T] t487 = true := checkShortTree_node_of h488_ok t489_ok t499_ok
private def t485 : ShortTree := SN none t486 t487
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1237 1 F [] t485 = true := checkShortTree_node_of rfl t486_ok t487_ok
private theorem st_1237_ok : ∃ st mv, certSigmaS1Tbl.get 1237 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1237) (mv := MF 1 F (LD d480) t485) rfl (checkSigmaMove_freeze_of rfl d480_ok t485_ok)

private def sl30 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 1 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1238 sl30 = true := rfl

private def st_1240 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T])] 1)
private def lst_1240 : SState := ⟨st_1240.frags, setBit4 st_1240.lmask 1⟩
private def d500_tl : List DesubTree := [(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1240 A0 0 T 4 d500_tl = true := rfl
private def d501 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d501_ok : checkDesubTree certSigmaS1Tbl lst_1240 (A0.setS 0 3) d501 = true := rfl
private def d500_l3 : List DesubTree := d501 :: d500_tl
private theorem d500_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1240 A0 0 T 3 d500_l3 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl lst_1240 (A0.setS 0 2) d502 = true := rfl
private def d500_l2 : List DesubTree := d502 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1240 A0 0 T 2 d500_l2 = true := checkDesubChildren_cons_of d502_ok d500_l3_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl lst_1240 (A0.setS 0 1) d503 = true := rfl
private def d500_l1 : List DesubTree := d503 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1240 A0 0 T 1 d500_l1 = true := checkDesubChildren_cons_of d503_ok d500_l2_ok
private def d504 : DesubTree := (DL 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl lst_1240 (A0.setS 0 0) d504 = true := rfl
private def d500_l0 : List DesubTree := d504 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1240 A0 0 T 0 d500_l0 = true := checkDesubChildren_cons_of d504_ok d500_l1_ok
private def d500 : DesubTree := BS 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS1Tbl lst_1240 A0 d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def t506 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 6 1))
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [F] t506 = true := rfl
private def h508 : HereWit := (DF 6)
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_1240 1 [T] h508 = true := rfl
private def h510 : HereWit := (HS (SW 1241 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_1240 1 [F,T] h510 = true := rfl
private def h512 : HereWit := (DF 2)
private theorem h512_ok : checkHereWit certSigmaS1Tbl st_1240 1 [F,F,T] h512 = true := rfl
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [F,F,F,T] t513 = true := rfl
private def h515 : HereWit := (DF 4)
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_1240 1 [T,F,F,T] h515 = true := rfl
private def t516 : ShortTree := (SN (some (HS (SW 1242 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 6)))) PF) PF))) PF)
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [F,T,F,F,T] t516 = true := rfl
private def t517 : ShortTree := (SN (some (DF 6)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [T,T,F,F,T] t517 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [T,F,F,T] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t511 : ShortTree := SN (some h512) t513 t514
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [F,F,T] t511 = true := checkShortTree_node_of h512_ok t513_ok t514_ok
private def t518 : ShortTree := (PR 2 2)
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [T,F,T] t518 = true := rfl
private def t509 : ShortTree := SN (some h510) t511 t518
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t518_ok
private def t519 : ShortTree := (PR 4 0)
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [T,T] t519 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t519
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [T] t507 = true := checkShortTree_node_of h508_ok t509_ok t519_ok
private def t505 : ShortTree := SN none t506 t507
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1240 1 F [] t505 = true := checkShortTree_node_of rfl t506_ok t507_ok
private theorem st_1240_ok : ∃ st mv, certSigmaS1Tbl.get 1240 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1240) (mv := MF 1 F (LD d500) t505) rfl (checkSigmaMove_freeze_of rfl d500_ok t505_ok)

private def sl31 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 1 0))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1241 sl31 = true := rfl

private def st_1243 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T])] 1)
private def lst_1243 : SState := ⟨st_1243.frags, setBit4 st_1243.lmask 1⟩
private def d520_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1243 A0 0 T 1 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)])]
private theorem d521_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 6 d521_tl = true := rfl
private def d522 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)])
private theorem d522_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 5) d522 = true := rfl
private def d521_l5 : List DesubTree := d522 :: d521_tl
private theorem d521_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 5 d521_l5 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DG 2 1)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 4) d523 = true := rfl
private def d521_l4 : List DesubTree := d523 :: d521_l5
private theorem d521_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 4 d521_l4 = true := checkDesubChildren_cons_of d523_ok d521_l5_ok
private def d524 : DesubTree := (DG 2 1)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 3) d524 = true := rfl
private def d521_l3 : List DesubTree := d524 :: d521_l4
private theorem d521_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 3 d521_l3 = true := checkDesubChildren_cons_of d524_ok d521_l4_ok
private def d525 : DesubTree := (DG 2 1)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 2) d525 = true := rfl
private def d521_l2 : List DesubTree := d525 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 2 d521_l2 = true := checkDesubChildren_cons_of d525_ok d521_l3_ok
private def d526 : DesubTree := (DG 2 1)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 1) d526 = true := rfl
private def d521_l1 : List DesubTree := d526 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 1 d521_l1 = true := checkDesubChildren_cons_of d526_ok d521_l2_ok
private def d527 : DesubTree := (DG 2 1)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl lst_1243 ((A0.setS 0 0).setP 1 0) d527 = true := rfl
private def d521_l0 : List DesubTree := d527 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1243 (A0.setS 0 0) 1 F 0 d521_l0 = true := checkDesubChildren_cons_of d527_ok d521_l1_ok
private def d521 : DesubTree := BP 1 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS1Tbl lst_1243 (A0.setS 0 0) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l0 : List DesubTree := d521 :: d520_tl
private theorem d520_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1243 A0 0 T 0 d520_l0 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d520 : DesubTree := BS 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS1Tbl lst_1243 A0 d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def t529 : ShortTree := (SN (some (DF 7)) (PR 7 1) (PR 6 1))
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [F] t529 = true := rfl
private def h531 : HereWit := (DF 6)
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_1243 1 [T] h531 = true := rfl
private def h533 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_1243 1 [F,T] h533 = true := rfl
private def h535 : HereWit := (DF 2)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_1243 1 [F,F,T] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [F,F,F,T] t536 = true := rfl
private def h538 : HereWit := (DF 4)
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_1243 1 [T,F,F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (DF 6)))) PF) PF))) PF)
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [F,T,F,F,T] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) (PR 7 1))) PF) PF)) PF)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [T,T,F,F,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [T,F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [F,F,T] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PR 7 1)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [T,F,T] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [F,T] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PR 2 2)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [T,T] t542 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t542
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [T] t530 = true := checkShortTree_node_of h531_ok t532_ok t542_ok
private def t528 : ShortTree := SN none t529 t530
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1243 1 F [] t528 = true := checkShortTree_node_of rfl t529_ok t530_ok
private theorem st_1243_ok : ∃ st mv, certSigmaS1Tbl.get 1243 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1243) (mv := MF 1 F (LD d520) t528) rfl (checkSigmaMove_freeze_of rfl d520_ok t528_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 1244 sl32 = true := rfl

private def st_1245 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T])] 1)
private def lst_1245 : SState := ⟨st_1245.frags, setBit4 st_1245.lmask 2⟩
private def d543_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d543_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1245 A0 0 T 1 d543_tl = true := rfl
private def d544 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d544_ok : checkDesubTree certSigmaS1Tbl lst_1245 (A0.setS 0 0) d544 = true := rfl
private def d543_l0 : List DesubTree := d544 :: d543_tl
private theorem d543_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1245 A0 0 T 0 d543_l0 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d543 : DesubTree := BS 0 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS1Tbl lst_1245 A0 d543 = true := checkDesubTree_branchS_of rfl d543_l0_ok
private def h547 : HereWit := (DF 8)
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F] h547 = true := rfl
private def t548 : ShortTree := (PR 7 2)
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F] t548 = true := rfl
private def h550 : HereWit := (DF 3)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,F] h550 = true := rfl
private def h552 : HereWit := (DF 3)
private theorem h552_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,T,F] h552 = true := rfl
private def t553 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 8)) (PR 7 2) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (PR 7 2)) PF)))
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,T,F] t553 = true := rfl
private def t554 : ShortTree := PF
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,T,F] t554 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t554
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,F] t551 = true := checkShortTree_node_of h552_ok t553_ok t554_ok
private def t555 : ShortTree := (PR 3 2)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,F] t555 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t555
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t555_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def h557 : HereWit := (DF 3)
private theorem h557_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T] h557 = true := rfl
private def h559 : HereWit := (DF 7)
private theorem h559_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,T] h559 = true := rfl
private def h561 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h561_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,F,T] h561 = true := rfl
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,F,T] t562 = true := rfl
private def h564 : HereWit := (DF 8)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,F,F,T] h564 = true := rfl
private def h566 : HereWit := (DF 3)
private theorem h566_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,T,F,F,T] h566 = true := rfl
private def h568 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h568_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,F,T,F,F,T] h568 = true := rfl
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,F,T,F,F,T] t569 = true := rfl
private def h571 : HereWit := (DF 8)
private theorem h571_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,F,F,T,F,F,T] h571 = true := rfl
private def t572 : ShortTree := PF
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,F,F,T,F,F,T] t572 = true := rfl
private def h574 : HereWit := (DF 3)
private theorem h574_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,T,F,F,T,F,F,T] h574 = true := rfl
private def t575 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 8)) (PR 3 2) (SL (DF 3)))) PF)
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,T,F,F,T,F,F,T] t575 = true := rfl
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,T,F,F,T,F,F,T] t576 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t576
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,F,F,T,F,F,T] t573 = true := checkShortTree_node_of h574_ok t575_ok t576_ok
private def t570 : ShortTree := SN (some h571) t572 t573
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,F,T,F,F,T] t570 = true := checkShortTree_node_of h571_ok t572_ok t573_ok
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,T,F,F,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,T,F,F,T] t577 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t577
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,F,F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t577_ok
private def h579 : HereWit := (DF 3)
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,T,F,F,T] h579 = true := rfl
private def h581 : HereWit := (DF 8)
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,T,T,F,F,T] h581 = true := rfl
private def t582 : ShortTree := (PR 3 2)
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,T,T,F,F,T] t582 = true := rfl
private def h584 : HereWit := (DF 3)
private theorem h584_ok : checkHereWit certSigmaS1Tbl st_1245 2 [T,F,T,T,F,F,T] h584 = true := rfl
private def h586 : HereWit := (DF 3)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,T,F,T,T,F,F,T] h586 = true := rfl
private def h588 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h588_ok : checkHereWit certSigmaS1Tbl st_1245 2 [F,F,T,F,T,T,F,F,T] h588 = true := rfl
private def t589 : ShortTree := PF
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,F,T,F,T,T,F,F,T] t589 = true := rfl
private def t590 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (SL (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) (PR 7 2))
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,F,T,F,T,T,F,F,T] t590 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,T,F,T,T,F,F,T] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,T,F,T,T,F,F,T] t591 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t591
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,F,T,T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t591_ok
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,F,T,T,F,F,T] t592 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t592
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,T,T,F,F,T] t583 = true := checkShortTree_node_of h584_ok t585_ok t592_ok
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T,T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,T,F,F,T] t593 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t593
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T,F,F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t593_ok
private def t563 : ShortTree := SN (some h564) t565 t578
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,F,T] t563 = true := checkShortTree_node_of h564_ok t565_ok t578_ok
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,F,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def t594 : ShortTree := (PR 7 2)
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,F,T] t594 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t594
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [F,T] t558 = true := checkShortTree_node_of h559_ok t560_ok t594_ok
private def t595 : ShortTree := (PR 3 2)
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T,T] t595 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t595
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [T] t556 = true := checkShortTree_node_of h557_ok t558_ok t595_ok
private def t545 : ShortTree := SN none t546 t556
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1245 2 F [] t545 = true := checkShortTree_node_of rfl t546_ok t556_ok
private theorem st_1245_ok : ∃ st mv, certSigmaS1Tbl.get 1245 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1245) (mv := MF 2 F (LD d543) t545) rfl (checkSigmaMove_freeze_of rfl d543_ok t545_ok)

private def sl33 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 6),(DL 5),(DL 5),(DL 5),(DL 5)])) (SN none (PL 5 0) (PL 6 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 1246 sl33 = true := rfl

private def st_1247 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1247 : SState := ⟨st_1247.frags, setBit4 st_1247.lmask 2⟩
private def d596_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1247 A0 0 T 1 d596_tl = true := rfl
private def d597 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]),(DG 3 1),(DG 3 1),(BS 2 [(DG 8 0),(DG 8 0),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)])])
private theorem d597_ok : checkDesubTree certSigmaS1Tbl lst_1247 (A0.setS 0 0) d597 = true := rfl
private def d596_l0 : List DesubTree := d597 :: d596_tl
private theorem d596_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1247 A0 0 T 0 d596_l0 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d596 : DesubTree := BS 0 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS1Tbl lst_1247 A0 d596 = true := checkDesubTree_branchS_of rfl d596_l0_ok
private def t598 : ShortTree := (SN none (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 1248 1 0 0 0 [4,6,5,0,2,3,1]))) PF (SN (some (DF 5)) (PR 7 1) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (PR 7 1)) PF))) PF) (PR 3 2))) (PR 8 1))
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1247 2 F [] t598 = true := rfl
private theorem st_1247_ok : ∃ st mv, certSigmaS1Tbl.get 1247 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1247) (mv := MF 2 F (LD d596) t598) rfl (checkSigmaMove_freeze_of rfl d596_ok t598_ok)

private def sl34 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(DL 2),(DL 2),(DL 2)])) (SN none (PL 2 0) (PL 3 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 1248 sl34 = true := rfl

private def st_1249 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T] [T])] 1)
private def lst_1249 : SState := ⟨st_1249.frags, setBit4 st_1249.lmask 1⟩
private def d599_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1249 A0 0 T 1 d599_tl = true := rfl
private def d600 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])])
private theorem d600_ok : checkDesubTree certSigmaS1Tbl lst_1249 (A0.setS 0 0) d600 = true := rfl
private def d599_l0 : List DesubTree := d600 :: d599_tl
private theorem d599_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1249 A0 0 T 0 d599_l0 = true := checkDesubChildren_cons_of d600_ok d599_tl_ok
private def d599 : DesubTree := BS 0 d599_l0
private theorem d599_ok : checkDesubTree certSigmaS1Tbl lst_1249 A0 d599 = true := checkDesubTree_branchS_of rfl d599_l0_ok
private def h603 : HereWit := (DF 4)
private theorem h603_ok : checkHereWit certSigmaS1Tbl st_1249 1 [F] h603 = true := rfl
private def h605 : HereWit := (HS (SW 1250 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h605_ok : checkHereWit certSigmaS1Tbl st_1249 1 [F,F] h605 = true := rfl
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,F] t606 = true := rfl
private def h608 : HereWit := (DF 6)
private theorem h608_ok : checkHereWit certSigmaS1Tbl st_1249 1 [F,F,T] h608 = true := rfl
private def h610 : HereWit := (HS (SW 1251 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h610_ok : checkHereWit certSigmaS1Tbl st_1249 1 [F,F,T,F] h610 = true := rfl
private def t611 : ShortTree := (SN (some (HS (SW 1252 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 6))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF)) PF) PF)))
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,T,F,F] t611 = true := rfl
private def t612 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF))) PF) PF))
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,T,F,T] t612 = true := rfl
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,T,F] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t613 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) PF (SL (DF 6))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,T,T] t613 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t613
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F,T] t607 = true := checkShortTree_node_of h608_ok t609_ok t613_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t614 : ShortTree := (PL 4 0)
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F,T] t614 = true := rfl
private def t602 : ShortTree := SN (some h603) t604 t614
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [F] t602 = true := checkShortTree_node_of h603_ok t604_ok t614_ok
private def t615 : ShortTree := (PL 4 0)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [T] t615 = true := rfl
private def t601 : ShortTree := SN none t602 t615
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_1249 1 T [] t601 = true := checkShortTree_node_of rfl t602_ok t615_ok
private theorem st_1249_ok : ∃ st mv, certSigmaS1Tbl.get 1249 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1249) (mv := MF 1 T (LD d599) t601) rfl (checkSigmaMove_freeze_of rfl d599_ok t601_ok)

private def sl35 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 1250 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 3 1)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 1252 sl36 = true := rfl

private def st_1253 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F] [F,F])] 1)
private def lst_1253 : SState := ⟨st_1253.frags, setBit4 st_1253.lmask 1⟩
private def d616_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1253 A0 0 F 1 d616_tl = true := rfl
private def d617 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d617_ok : checkDesubTree certSigmaS1Tbl lst_1253 (A0.setP 0 0) d617 = true := rfl
private def d616_l0 : List DesubTree := d617 :: d616_tl
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1253 A0 0 F 0 d616_l0 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d616 : DesubTree := BP 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl lst_1253 A0 d616 = true := checkDesubTree_branchP_of rfl d616_l0_ok
private def t619 : ShortTree := (PR 4 0)
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F] t619 = true := rfl
private def h621 : HereWit := (HS (SW 1254 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h621_ok : checkHereWit certSigmaS1Tbl st_1253 1 [T] h621 = true := rfl
private def h623 : HereWit := (DF 6)
private theorem h623_ok : checkHereWit certSigmaS1Tbl st_1253 1 [F,T] h623 = true := rfl
private def t624 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1255 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 6)))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 1256 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 6)) PF)) PF))) (PR 4 0)) PF)))
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,F,T] t624 = true := rfl
private def t625 : ShortTree := (PR 2 2)
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,F,T] t625 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t625
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,T] t622 = true := checkShortTree_node_of h623_ok t624_ok t625_ok
private def h627 : HereWit := (HS (SW 1257 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_1253 1 [T,T] h627 = true := rfl
private def h629 : HereWit := (DF 6)
private theorem h629_ok : checkHereWit certSigmaS1Tbl st_1253 1 [F,T,T] h629 = true := rfl
private def h631 : HereWit := (DF 2)
private theorem h631_ok : checkHereWit certSigmaS1Tbl st_1253 1 [F,F,T,T] h631 = true := rfl
private def t632 : ShortTree := PF
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,F,F,T,T] t632 = true := rfl
private def h634 : HereWit := (HS (SW 1258 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_1253 1 [T,F,F,T,T] h634 = true := rfl
private def t635 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,T,F,F,T,T] t635 = true := rfl
private def t636 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 1259 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 6)) (SL (DF 6)))) PF) PF)) PF)
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,T,F,F,T,T] t636 = true := rfl
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,F,F,T,T] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t630 : ShortTree := SN (some h631) t632 t633
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,F,T,T] t630 = true := checkShortTree_node_of h631_ok t632_ok t633_ok
private def t637 : ShortTree := (SN (some (HS (SW 1260 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 6)) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 2)) PF) PF)) PF))) PF) PF)
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,F,T,T] t637 = true := rfl
private def t628 : ShortTree := SN (some h629) t630 t637
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [F,T,T] t628 = true := checkShortTree_node_of h629_ok t630_ok t637_ok
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,T,T] t638 = true := rfl
private def t626 : ShortTree := SN (some h627) t628 t638
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T,T] t626 = true := checkShortTree_node_of h627_ok t628_ok t638_ok
private def t620 : ShortTree := SN (some h621) t622 t626
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [T] t620 = true := checkShortTree_node_of h621_ok t622_ok t626_ok
private def t618 : ShortTree := SN none t619 t620
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1253 1 F [] t618 = true := checkShortTree_node_of rfl t619_ok t620_ok
private theorem st_1253_ok : ∃ st mv, certSigmaS1Tbl.get 1253 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1253) (mv := MF 1 F (LD d616) t618) rfl (checkSigmaMove_freeze_of rfl d616_ok t618_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 1254 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 1257 sl38 = true := rfl

private def st_1261 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F])] 1)
private def lst_1261 : SState := ⟨st_1261.frags, setBit4 st_1261.lmask 1⟩
private def d639_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d639_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1261 A0 0 F 1 d639_tl = true := rfl
private def d640 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d640_ok : checkDesubTree certSigmaS1Tbl lst_1261 (A0.setP 0 0) d640 = true := rfl
private def d639_l0 : List DesubTree := d640 :: d639_tl
private theorem d639_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1261 A0 0 F 0 d639_l0 = true := checkDesubChildren_cons_of d640_ok d639_tl_ok
private def d639 : DesubTree := BP 0 d639_l0
private theorem d639_ok : checkDesubTree certSigmaS1Tbl lst_1261 A0 d639 = true := checkDesubTree_branchP_of rfl d639_l0_ok
private def t642 : ShortTree := (PL 6 1)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [F] t642 = true := rfl
private def h644 : HereWit := (HS (SW 1262 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h644_ok : checkHereWit certSigmaS1Tbl st_1261 1 [T] h644 = true := rfl
private def h646 : HereWit := (DF 4)
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_1261 1 [T,F] h646 = true := rfl
private def h648 : HereWit := (DF 2)
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_1261 1 [T,F,F] h648 = true := rfl
private def t649 : ShortTree := PF
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,F,F] t649 = true := rfl
private def h651 : HereWit := (DF 4)
private theorem h651_ok : checkHereWit certSigmaS1Tbl st_1261 1 [T,F,F,T] h651 = true := rfl
private def t652 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 7 2) (SN (some (HS (SW 1263 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF))) PF) PF)))
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,F,T,F] t652 = true := rfl
private def t653 : ShortTree := (SN (some (HS (SW 1264 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,F,T,T] t653 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t653
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,F,T] t650 = true := checkShortTree_node_of h651_ok t652_ok t653_ok
private def t647 : ShortTree := SN (some h648) t649 t650
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,F] t647 = true := checkShortTree_node_of h648_ok t649_ok t650_ok
private def t654 : ShortTree := (PL 7 2)
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F,T] t654 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t654
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,F] t645 = true := checkShortTree_node_of h646_ok t647_ok t654_ok
private def t655 : ShortTree := (PL 7 2)
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T,T] t655 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t655
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [T] t643 = true := checkShortTree_node_of h644_ok t645_ok t655_ok
private def t641 : ShortTree := SN none t642 t643
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_1261 1 T [] t641 = true := checkShortTree_node_of rfl t642_ok t643_ok
private theorem st_1261_ok : ∃ st mv, certSigmaS1Tbl.get 1261 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1261) (mv := MF 1 T (LD d639) t641) rfl (checkSigmaMove_freeze_of rfl d639_ok t641_ok)

private def sl39 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 1262 sl39 = true := rfl

private def st_1265 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1265 : SState := ⟨st_1265.frags, setBit4 st_1265.lmask 1⟩
private def d656_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1265 A0 0 F 1 d656_tl = true := rfl
private def d657 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d657_ok : checkDesubTree certSigmaS1Tbl lst_1265 (A0.setP 0 0) d657 = true := rfl
private def d656_l0 : List DesubTree := d657 :: d656_tl
private theorem d656_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1265 A0 0 F 0 d656_l0 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d656 : DesubTree := BP 0 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS1Tbl lst_1265 A0 d656 = true := checkDesubTree_branchP_of rfl d656_l0_ok
private def h660 : HereWit := (DF 2)
private theorem h660_ok : checkHereWit certSigmaS1Tbl st_1265 1 [F] h660 = true := rfl
private def t661 : ShortTree := (PL 2 1)
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,F] t661 = true := rfl
private def h663 : HereWit := (DF 7)
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_1265 1 [F,T] h663 = true := rfl
private def t664 : ShortTree := (PL 7 1)
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,F] t664 = true := rfl
private def h666 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h666_ok : checkHereWit certSigmaS1Tbl st_1265 1 [F,T,T] h666 = true := rfl
private def h668 : HereWit := (DF 4)
private theorem h668_ok : checkHereWit certSigmaS1Tbl st_1265 1 [F,T,T,F] h668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1)))
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,T,F,F] t669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,T,F,T] t670 = true := rfl
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,T,F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t671 : ShortTree := PF
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,T,T] t671 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t671
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T,T] t665 = true := checkShortTree_node_of h666_ok t667_ok t671_ok
private def t662 : ShortTree := SN (some h663) t664 t665
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F,T] t662 = true := checkShortTree_node_of h663_ok t664_ok t665_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def h673 : HereWit := (HS (SW 2724 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h673_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T] h673 = true := rfl
private def h675 : HereWit := (DF 4)
private theorem h675_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F] h675 = true := rfl
private def h677 : HereWit := (DF 2)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F] h677 = true := rfl
private def t678 : ShortTree := PF
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,F] t678 = true := rfl
private def h680 : HereWit := (DF 4)
private theorem h680_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T] h680 = true := rfl
private def h682 : HereWit := (DF 2)
private theorem h682_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,F] h682 = true := rfl
private def t683 : ShortTree := (PL 2 1)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,F] t683 = true := rfl
private def h685 : HereWit := (DF 2)
private theorem h685_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,F,T] h685 = true := rfl
private def t686 : ShortTree := PF
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,F] t686 = true := rfl
private def h688 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h688_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,F,T,T] h688 = true := rfl
private def h690 : HereWit := (DF 4)
private theorem h690_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,F,T,T,F] h690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 7 1) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 4)) PF)))
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,T,F,F] t691 = true := rfl
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,T,F,T] t692 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,T,F] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def t693 : ShortTree := PF
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,T,T] t693 = true := rfl
private def t687 : ShortTree := SN (some h688) t689 t693
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T,T] t687 = true := checkShortTree_node_of h688_ok t689_ok t693_ok
private def t684 : ShortTree := SN (some h685) t686 t687
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F,T] t684 = true := checkShortTree_node_of h685_ok t686_ok t687_ok
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,F] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def h695 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h695_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,T] h695 = true := rfl
private def h697 : HereWit := (DF 4)
private theorem h697_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,T,F] h697 = true := rfl
private def h699 : HereWit := (DF 2)
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,T,F,F] h699 = true := rfl
private def t700 : ShortTree := PF
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,F,F] t700 = true := rfl
private def h702 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h702_ok : checkHereWit certSigmaS1Tbl st_1265 1 [T,F,F,T,T,F,F,T] h702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF)
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,F,T,F] t703 = true := rfl
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,F,T,T] t704 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,F,T] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,F] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t705 : ShortTree := PF
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F,T] t705 = true := rfl
private def t696 : ShortTree := SN (some h697) t698 t705
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,F] t696 = true := checkShortTree_node_of h697_ok t698_ok t705_ok
private def t706 : ShortTree := PF
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T,T] t706 = true := rfl
private def t694 : ShortTree := SN (some h695) t696 t706
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T,T] t694 = true := checkShortTree_node_of h695_ok t696_ok t706_ok
private def t679 : ShortTree := SN (some h680) t681 t694
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F,T] t679 = true := checkShortTree_node_of h680_ok t681_ok t694_ok
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t707 : ShortTree := (PL 7 1)
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F,T] t707 = true := rfl
private def t674 : ShortTree := SN (some h675) t676 t707
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,F] t674 = true := checkShortTree_node_of h675_ok t676_ok t707_ok
private def t708 : ShortTree := (PL 7 1)
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T,T] t708 = true := rfl
private def t672 : ShortTree := SN (some h673) t674 t708
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [T] t672 = true := checkShortTree_node_of h673_ok t674_ok t708_ok
private def t658 : ShortTree := SN none t659 t672
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_1265 1 T [] t658 = true := checkShortTree_node_of rfl t659_ok t672_ok
private theorem st_1265_ok : ∃ st mv, certSigmaS1Tbl.get 1265 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1265) (mv := MF 1 T (LD d656) t658) rfl (checkSigmaMove_freeze_of rfl d656_ok t658_ok)

private def sl40 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 1266 sl40 = true := rfl

theorem sigmaS1P12_ok :
    ∀ i, 1154 ≤ i → i < 1269 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1205
  · 
    by_cases h1 : i < 1178
    · 
      by_cases h2 : i < 1165
      · 
        by_cases h3 : i < 1159
        · 
          by_cases h4 : i < 1156
          · 
            by_cases h5 : i < 1155
            · exact (by omega : 1154 = i) ▸ st_1154_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1156; omega)
          · 
            by_cases h6 : i < 1157
            · exact (by omega : 1156 = i) ▸ st_1156_ok
            · 
              by_cases h7 : i < 1158
              · exact (by omega : 1157 = i) ▸ st_1157_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1159; omega)
        · 
          by_cases h8 : i < 1161
          · 
            by_cases h9 : i < 1160
            · exact (by omega : 1159 = i) ▸ st_1159_ok
            · exact (by omega : 1160 = i) ▸ st_1160_ok
          · 
            by_cases h10 : i < 1162
            · exact (by omega : 1161 = i) ▸ st_1161_ok
            · 
              by_cases h11 : i < 1163
              · exact (by omega : 1162 = i) ▸ st_1162_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1165; omega)
      · 
        by_cases h12 : i < 1171
        · 
          by_cases h13 : i < 1167
          · 
            by_cases h14 : i < 1166
            · exact (by omega : 1165 = i) ▸ st_1165_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1167; omega)
          · 
            by_cases h15 : i < 1168
            · exact (by omega : 1167 = i) ▸ st_1167_ok
            · 
              by_cases h16 : i < 1170
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1170; omega)
              · exact (by omega : 1170 = i) ▸ st_1170_ok
        · 
          by_cases h17 : i < 1173
          · 
            by_cases h18 : i < 1172
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1172; omega)
            · exact (by omega : 1172 = i) ▸ st_1172_ok
          · 
            by_cases h19 : i < 1175
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1175; omega)
            · 
              by_cases h20 : i < 1177
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1177; omega)
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1178; omega)
    · 
      by_cases h21 : i < 1191
      · 
        by_cases h22 : i < 1185
        · 
          by_cases h23 : i < 1181
          · 
            by_cases h24 : i < 1179
            · exact (by omega : 1178 = i) ▸ st_1178_ok
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1181; omega)
          · 
            by_cases h25 : i < 1182
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1182; omega)
            · 
              by_cases h26 : i < 1183
              · exact (by omega : 1182 = i) ▸ st_1182_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1185; omega)
        · 
          by_cases h27 : i < 1187
          · 
            by_cases h28 : i < 1186
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1186; omega)
            · exact (by omega : 1186 = i) ▸ st_1186_ok
          · 
            by_cases h29 : i < 1189
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1189; omega)
            · 
              by_cases h30 : i < 1190
              · exact (by omega : 1189 = i) ▸ st_1189_ok
              · exact (by omega : 1190 = i) ▸ st_1190_ok
      · 
        by_cases h31 : i < 1198
        · 
          by_cases h32 : i < 1194
          · 
            by_cases h33 : i < 1193
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1193; omega)
            · exact (by omega : 1193 = i) ▸ st_1193_ok
          · 
            by_cases h34 : i < 1195
            · exact (by omega : 1194 = i) ▸ st_1194_ok
            · 
              by_cases h35 : i < 1196
              · exact (by omega : 1195 = i) ▸ st_1195_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1198; omega)
        · 
          by_cases h36 : i < 1201
          · 
            by_cases h37 : i < 1199
            · exact (by omega : 1198 = i) ▸ st_1198_ok
            · 
              by_cases h38 : i < 1200
              · exact (by omega : 1199 = i) ▸ st_1199_ok
              · exact (by omega : 1200 = i) ▸ st_1200_ok
          · 
            by_cases h39 : i < 1202
            · exact (by omega : 1201 = i) ▸ st_1201_ok
            · 
              by_cases h40 : i < 1204
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1204; omega)
              · exact (by omega : 1204 = i) ▸ st_1204_ok
  · 
    by_cases h41 : i < 1236
    · 
      by_cases h42 : i < 1221
      · 
        by_cases h43 : i < 1215
        · 
          by_cases h44 : i < 1209
          · 
            by_cases h45 : i < 1208
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1208; omega)
            · exact (by omega : 1208 = i) ▸ st_1208_ok
          · 
            by_cases h46 : i < 1210
            · exact (by omega : 1209 = i) ▸ st_1209_ok
            · 
              by_cases h47 : i < 1213
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1213; omega)
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1215; omega)
        · 
          by_cases h48 : i < 1218
          · 
            by_cases h49 : i < 1216
            · exact (by omega : 1215 = i) ▸ st_1215_ok
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1218; omega)
          · 
            by_cases h50 : i < 1219
            · exact (by omega : 1218 = i) ▸ st_1218_ok
            · 
              by_cases h51 : i < 1220
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1220; omega)
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1221; omega)
      · 
        by_cases h52 : i < 1227
        · 
          by_cases h53 : i < 1223
          · 
            by_cases h54 : i < 1222
            · exact (by omega : 1221 = i) ▸ st_1221_ok
            · exact (by omega : 1222 = i) ▸ st_1222_ok
          · 
            by_cases h55 : i < 1224
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1224; omega)
            · 
              by_cases h56 : i < 1225
              · exact (by omega : 1224 = i) ▸ st_1224_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1227; omega)
        · 
          by_cases h57 : i < 1232
          · 
            by_cases h58 : i < 1229
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1229; omega)
            · 
              by_cases h59 : i < 1230
              · exact (by omega : 1229 = i) ▸ st_1229_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1232; omega)
          · 
            by_cases h60 : i < 1234
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1234; omega)
            · 
              by_cases h61 : i < 1235
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1235; omega)
              · exact (by omega : 1235 = i) ▸ st_1235_ok
    · 
      by_cases h62 : i < 1248
      · 
        by_cases h63 : i < 1243
        · 
          by_cases h64 : i < 1238
          · 
            by_cases h65 : i < 1237
            · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1237; omega)
            · exact (by omega : 1237 = i) ▸ st_1237_ok
          · 
            by_cases h66 : i < 1240
            · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1240; omega)
            · 
              by_cases h67 : i < 1241
              · exact (by omega : 1240 = i) ▸ st_1240_ok
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1243; omega)
        · 
          by_cases h68 : i < 1245
          · 
            by_cases h69 : i < 1244
            · exact (by omega : 1243 = i) ▸ st_1243_ok
            · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1245; omega)
          · 
            by_cases h70 : i < 1246
            · exact (by omega : 1245 = i) ▸ st_1245_ok
            · 
              by_cases h71 : i < 1247
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1247; omega)
              · exact (by omega : 1247 = i) ▸ st_1247_ok
      · 
        by_cases h72 : i < 1254
        · 
          by_cases h73 : i < 1250
          · 
            by_cases h74 : i < 1249
            · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1249; omega)
            · exact (by omega : 1249 = i) ▸ st_1249_ok
          · 
            by_cases h75 : i < 1252
            · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1252; omega)
            · 
              by_cases h76 : i < 1253
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1253; omega)
              · exact (by omega : 1253 = i) ▸ st_1253_ok
        · 
          by_cases h77 : i < 1262
          · 
            by_cases h78 : i < 1257
            · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1257; omega)
            · 
              by_cases h79 : i < 1261
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 1261; omega)
              · exact (by omega : 1261 = i) ▸ st_1261_ok
          · 
            by_cases h80 : i < 1265
            · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 1265; omega)
            · 
              by_cases h81 : i < 1266
              · exact (by omega : 1265 = i) ▸ st_1265_ok
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 1269; omega)

end SigmaS1P12

end XYXAvoid
