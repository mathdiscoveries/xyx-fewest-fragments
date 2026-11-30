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
# Pure-Kernel `W_sigma` Verification Part 32 for `S1` (states 2186..2286)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P32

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

private def st_2186 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2186 A0 0 F 2 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 9 d1_tl = true := rfl
private def d2 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 8) d2 = true := rfl
private def d1_l8 : List DesubTree := d2 :: d1_tl
private theorem d1_l8_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 8 d1_l8 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DL 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 7) d3 = true := rfl
private def d1_l7 : List DesubTree := d3 :: d1_l8
private theorem d1_l7_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 7 d1_l7 = true := checkDesubChildren_cons_of d3_ok d1_l8_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 6) d4 = true := rfl
private def d1_l6 : List DesubTree := d4 :: d1_l7
private theorem d1_l6_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 6 d1_l6 = true := checkDesubChildren_cons_of d4_ok d1_l7_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 5) d5 = true := rfl
private def d1_l5 : List DesubTree := d5 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 5 d1_l5 = true := checkDesubChildren_cons_of d5_ok d1_l6_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 4) d6 = true := rfl
private def d1_l4 : List DesubTree := d6 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 4 d1_l4 = true := checkDesubChildren_cons_of d6_ok d1_l5_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 3) d7 = true := rfl
private def d1_l3 : List DesubTree := d7 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 3 d1_l3 = true := checkDesubChildren_cons_of d7_ok d1_l4_ok
private def d8 : DesubTree := (DL 0)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 2) d8 = true := rfl
private def d1_l2 : List DesubTree := d8 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 2 d1_l2 = true := checkDesubChildren_cons_of d8_ok d1_l3_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 1) d9 = true := rfl
private def d1_l1 : List DesubTree := d9 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 1 d1_l1 = true := checkDesubChildren_cons_of d9_ok d1_l2_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2186 ((A0.setP 0 1).setS 0 0) d10 = true := rfl
private def d1_l0 : List DesubTree := d10 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl st_2186 (A0.setP 0 1) 0 T 0 d1_l0 = true := checkDesubChildren_cons_of d10_ok d1_l1_ok
private def d1 : DesubTree := BS 0 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2186 (A0.setP 0 1) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l1 : List DesubTree := d1 :: d0_tl
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_2186 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2186 (A0.setP 0 0) d11 = true := rfl
private def d0_l0 : List DesubTree := d11 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_2186 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d11_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2186 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_2186_ok : ∃ st mv, certSigmaS1Tbl.get 2186 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2186) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def sl0 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2187 sl0 = true := rfl

private def st_2189 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d12_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 A0 0 F 2 d12_tl = true := rfl
private def d13_tl : List DesubTree := []
private theorem d13_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 11 d13_tl = true := rfl
private def d14_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d14_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 10) 1 F 2 d14_tl = true := rfl
private def d15_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d15_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d15_tl = true := rfl
private def d16 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d16 = true := rfl
private def d15_l8 : List DesubTree := d16 :: d15_tl
private theorem d15_l8_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d15_l8 = true := checkDesubChildren_cons_of d16_ok d15_tl_ok
private def d17 : DesubTree := (DL 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d17 = true := rfl
private def d15_l7 : List DesubTree := d17 :: d15_l8
private theorem d15_l7_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d15_l7 = true := checkDesubChildren_cons_of d17_ok d15_l8_ok
private def d18 : DesubTree := (DL 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d18 = true := rfl
private def d15_l6 : List DesubTree := d18 :: d15_l7
private theorem d15_l6_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d15_l6 = true := checkDesubChildren_cons_of d18_ok d15_l7_ok
private def d19 : DesubTree := (DL 0)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d19 = true := rfl
private def d15_l5 : List DesubTree := d19 :: d15_l6
private theorem d15_l5_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d15_l5 = true := checkDesubChildren_cons_of d19_ok d15_l6_ok
private def d20 : DesubTree := (DL 0)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d20 = true := rfl
private def d15_l4 : List DesubTree := d20 :: d15_l5
private theorem d15_l4_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d15_l4 = true := checkDesubChildren_cons_of d20_ok d15_l5_ok
private def d21 : DesubTree := (DL 0)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d21 = true := rfl
private def d15_l3 : List DesubTree := d21 :: d15_l4
private theorem d15_l3_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d15_l3 = true := checkDesubChildren_cons_of d21_ok d15_l4_ok
private def d22 : DesubTree := (DL 0)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d22 = true := rfl
private def d15_l2 : List DesubTree := d22 :: d15_l3
private theorem d15_l2_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d15_l2 = true := checkDesubChildren_cons_of d22_ok d15_l3_ok
private def d23 : DesubTree := (DL 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d23 = true := rfl
private def d15_l1 : List DesubTree := d23 :: d15_l2
private theorem d15_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d15_l1 = true := checkDesubChildren_cons_of d23_ok d15_l2_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d24 = true := rfl
private def d15_l0 : List DesubTree := d24 :: d15_l1
private theorem d15_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d15_l0 = true := checkDesubChildren_cons_of d24_ok d15_l1_ok
private def d15 : DesubTree := BS 0 d15_l0
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 1) d15 = true := checkDesubTree_branchS_of rfl d15_l0_ok
private def d14_l1 : List DesubTree := d15 :: d14_tl
private theorem d14_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 10) 1 F 1 d14_l1 = true := checkDesubChildren_cons_of d15_ok d14_tl_ok
private def d25 : DesubTree := (DR 4)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 10).setP 1 0) d25 = true := rfl
private def d14_l0 : List DesubTree := d25 :: d14_l1
private theorem d14_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 10) 1 F 0 d14_l0 = true := checkDesubChildren_cons_of d25_ok d14_l1_ok
private def d14 : DesubTree := BP 1 d14_l0
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 10) d14 = true := checkDesubTree_branchP_of rfl d14_l0_ok
private def d13_l10 : List DesubTree := d14 :: d13_tl
private theorem d13_l10_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 10 d13_l10 = true := checkDesubChildren_cons_of d14_ok d13_tl_ok
private def d26 : DesubTree := (DG 2 0)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 9) d26 = true := rfl
private def d13_l9 : List DesubTree := d26 :: d13_l10
private theorem d13_l9_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 9 d13_l9 = true := checkDesubChildren_cons_of d26_ok d13_l10_ok
private def d27_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d27_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 8) 1 F 2 d27_tl = true := rfl
private def d28_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d28_tl_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d28_tl = true := rfl
private def d29 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d29 = true := rfl
private def d28_l8 : List DesubTree := d29 :: d28_tl
private theorem d28_l8_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d28_l8 = true := checkDesubChildren_cons_of d29_ok d28_tl_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d30 = true := rfl
private def d28_l7 : List DesubTree := d30 :: d28_l8
private theorem d28_l7_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d28_l7 = true := checkDesubChildren_cons_of d30_ok d28_l8_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d31 = true := rfl
private def d28_l6 : List DesubTree := d31 :: d28_l7
private theorem d28_l6_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d28_l6 = true := checkDesubChildren_cons_of d31_ok d28_l7_ok
private def d32 : DesubTree := (DL 0)
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d32 = true := rfl
private def d28_l5 : List DesubTree := d32 :: d28_l6
private theorem d28_l5_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d28_l5 = true := checkDesubChildren_cons_of d32_ok d28_l6_ok
private def d33 : DesubTree := (DL 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d33 = true := rfl
private def d28_l4 : List DesubTree := d33 :: d28_l5
private theorem d28_l4_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d28_l4 = true := checkDesubChildren_cons_of d33_ok d28_l5_ok
private def d34 : DesubTree := (DL 0)
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d34 = true := rfl
private def d28_l3 : List DesubTree := d34 :: d28_l4
private theorem d28_l3_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d28_l3 = true := checkDesubChildren_cons_of d34_ok d28_l4_ok
private def d35 : DesubTree := (DL 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d35 = true := rfl
private def d28_l2 : List DesubTree := d35 :: d28_l3
private theorem d28_l2_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d28_l2 = true := checkDesubChildren_cons_of d35_ok d28_l3_ok
private def d36 : DesubTree := (DL 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d36 = true := rfl
private def d28_l1 : List DesubTree := d36 :: d28_l2
private theorem d28_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d28_l1 = true := checkDesubChildren_cons_of d36_ok d28_l2_ok
private def d37 : DesubTree := (DL 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2189 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d37 = true := rfl
private def d28_l0 : List DesubTree := d37 :: d28_l1
private theorem d28_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d28_l0 = true := checkDesubChildren_cons_of d37_ok d28_l1_ok
private def d28 : DesubTree := BS 0 d28_l0
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 1) d28 = true := checkDesubTree_branchS_of rfl d28_l0_ok
private def d27_l1 : List DesubTree := d28 :: d27_tl
private theorem d27_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 8) 1 F 1 d27_l1 = true := checkDesubChildren_cons_of d28_ok d27_tl_ok
private def d38 : DesubTree := (DR 4)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2189 (((A0.setP 0 1).setS 1 8).setP 1 0) d38 = true := rfl
private def d27_l0 : List DesubTree := d38 :: d27_l1
private theorem d27_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 8) 1 F 0 d27_l0 = true := checkDesubChildren_cons_of d38_ok d27_l1_ok
private def d27 : DesubTree := BP 1 d27_l0
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 8) d27 = true := checkDesubTree_branchP_of rfl d27_l0_ok
private def d13_l8 : List DesubTree := d27 :: d13_l9
private theorem d13_l8_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 8 d13_l8 = true := checkDesubChildren_cons_of d27_ok d13_l9_ok
private def d39 : DesubTree := (DG 2 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 7) d39 = true := rfl
private def d13_l7 : List DesubTree := d39 :: d13_l8
private theorem d13_l7_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 7 d13_l7 = true := checkDesubChildren_cons_of d39_ok d13_l8_ok
private def d40 : DesubTree := (DG 2 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 6) d40 = true := rfl
private def d13_l6 : List DesubTree := d40 :: d13_l7
private theorem d13_l6_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 6 d13_l6 = true := checkDesubChildren_cons_of d40_ok d13_l7_ok
private def d41 : DesubTree := (DG 2 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 5) d41 = true := rfl
private def d13_l5 : List DesubTree := d41 :: d13_l6
private theorem d13_l5_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 5 d13_l5 = true := checkDesubChildren_cons_of d41_ok d13_l6_ok
private def d42 : DesubTree := (DG 2 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 4) d42 = true := rfl
private def d13_l4 : List DesubTree := d42 :: d13_l5
private theorem d13_l4_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 4 d13_l4 = true := checkDesubChildren_cons_of d42_ok d13_l5_ok
private def d43 : DesubTree := (DG 2 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 3) d43 = true := rfl
private def d13_l3 : List DesubTree := d43 :: d13_l4
private theorem d13_l3_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 3 d13_l3 = true := checkDesubChildren_cons_of d43_ok d13_l4_ok
private def d44 : DesubTree := (DG 2 0)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 2) d44 = true := rfl
private def d13_l2 : List DesubTree := d44 :: d13_l3
private theorem d13_l2_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 2 d13_l2 = true := checkDesubChildren_cons_of d44_ok d13_l3_ok
private def d45 : DesubTree := (DG 2 0)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 1) d45 = true := rfl
private def d13_l1 : List DesubTree := d45 :: d13_l2
private theorem d13_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 1 d13_l1 = true := checkDesubChildren_cons_of d45_ok d13_l2_ok
private def d46 : DesubTree := (DG 2 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2189 ((A0.setP 0 1).setS 1 0) d46 = true := rfl
private def d13_l0 : List DesubTree := d46 :: d13_l1
private theorem d13_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 (A0.setP 0 1) 1 T 0 d13_l0 = true := checkDesubChildren_cons_of d46_ok d13_l1_ok
private def d13 : DesubTree := BS 1 d13_l0
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2189 (A0.setP 0 1) d13 = true := checkDesubTree_branchS_of rfl d13_l0_ok
private def d12_l1 : List DesubTree := d13 :: d12_tl
private theorem d12_l1_ok : checkDesubChildren certSigmaS1Tbl st_2189 A0 0 F 1 d12_l1 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d47 : DesubTree := (DR 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2189 (A0.setP 0 0) d47 = true := rfl
private def d12_l0 : List DesubTree := d47 :: d12_l1
private theorem d12_l0_ok : checkDesubChildren certSigmaS1Tbl st_2189 A0 0 F 0 d12_l0 = true := checkDesubChildren_cons_of d47_ok d12_l1_ok
private def d12 : DesubTree := BP 0 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2189 A0 d12 = true := checkDesubTree_branchP_of rfl d12_l0_ok
private theorem st_2189_ok : ∃ st mv, certSigmaS1Tbl.get 2189 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2189) (mv := MD d12) rfl (checkSigmaMove_desub_of rfl d12_ok)

private def st_2190 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d48_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS1Tbl st_2190 A0 0 F 2 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d49_tl_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 9 d49_tl = true := rfl
private def d50 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 8) d50 = true := rfl
private def d49_l8 : List DesubTree := d50 :: d49_tl
private theorem d49_l8_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 8 d49_l8 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DL 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 7) d51 = true := rfl
private def d49_l7 : List DesubTree := d51 :: d49_l8
private theorem d49_l7_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 7 d49_l7 = true := checkDesubChildren_cons_of d51_ok d49_l8_ok
private def d52 : DesubTree := (DL 0)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 6) d52 = true := rfl
private def d49_l6 : List DesubTree := d52 :: d49_l7
private theorem d49_l6_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 6 d49_l6 = true := checkDesubChildren_cons_of d52_ok d49_l7_ok
private def d53 : DesubTree := (DL 0)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 5) d53 = true := rfl
private def d49_l5 : List DesubTree := d53 :: d49_l6
private theorem d49_l5_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 5 d49_l5 = true := checkDesubChildren_cons_of d53_ok d49_l6_ok
private def d54 : DesubTree := (DL 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 4) d54 = true := rfl
private def d49_l4 : List DesubTree := d54 :: d49_l5
private theorem d49_l4_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 4 d49_l4 = true := checkDesubChildren_cons_of d54_ok d49_l5_ok
private def d55 : DesubTree := (DL 0)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 3) d55 = true := rfl
private def d49_l3 : List DesubTree := d55 :: d49_l4
private theorem d49_l3_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 3 d49_l3 = true := checkDesubChildren_cons_of d55_ok d49_l4_ok
private def d56 : DesubTree := (DL 0)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 2) d56 = true := rfl
private def d49_l2 : List DesubTree := d56 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 2 d49_l2 = true := checkDesubChildren_cons_of d56_ok d49_l3_ok
private def d57 : DesubTree := (DL 0)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 1) d57 = true := rfl
private def d49_l1 : List DesubTree := d57 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 1 d49_l1 = true := checkDesubChildren_cons_of d57_ok d49_l2_ok
private def d58 : DesubTree := (DL 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2190 ((A0.setP 0 1).setS 0 0) d58 = true := rfl
private def d49_l0 : List DesubTree := d58 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS1Tbl st_2190 (A0.setP 0 1) 0 T 0 d49_l0 = true := checkDesubChildren_cons_of d58_ok d49_l1_ok
private def d49 : DesubTree := BS 0 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2190 (A0.setP 0 1) d49 = true := checkDesubTree_branchS_of rfl d49_l0_ok
private def d48_l1 : List DesubTree := d49 :: d48_tl
private theorem d48_l1_ok : checkDesubChildren certSigmaS1Tbl st_2190 A0 0 F 1 d48_l1 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d59 : DesubTree := (DR 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2190 (A0.setP 0 0) d59 = true := rfl
private def d48_l0 : List DesubTree := d59 :: d48_l1
private theorem d48_l0_ok : checkDesubChildren certSigmaS1Tbl st_2190 A0 0 F 0 d48_l0 = true := checkDesubChildren_cons_of d59_ok d48_l1_ok
private def d48 : DesubTree := BP 0 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2190 A0 d48 = true := checkDesubTree_branchP_of rfl d48_l0_ok
private theorem st_2190_ok : ∃ st mv, certSigmaS1Tbl.get 2190 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2190) (mv := MD d48) rfl (checkSigmaMove_desub_of rfl d48_ok)

private def st_2191 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d60_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS1Tbl st_2191 A0 0 F 2 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d61_tl_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 9 d61_tl = true := rfl
private def d62 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 8) d62 = true := rfl
private def d61_l8 : List DesubTree := d62 :: d61_tl
private theorem d61_l8_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 8 d61_l8 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DL 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 7) d63 = true := rfl
private def d61_l7 : List DesubTree := d63 :: d61_l8
private theorem d61_l7_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 7 d61_l7 = true := checkDesubChildren_cons_of d63_ok d61_l8_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 6) d64 = true := rfl
private def d61_l6 : List DesubTree := d64 :: d61_l7
private theorem d61_l6_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 6 d61_l6 = true := checkDesubChildren_cons_of d64_ok d61_l7_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 5) d65 = true := rfl
private def d61_l5 : List DesubTree := d65 :: d61_l6
private theorem d61_l5_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 5 d61_l5 = true := checkDesubChildren_cons_of d65_ok d61_l6_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 4) d66 = true := rfl
private def d61_l4 : List DesubTree := d66 :: d61_l5
private theorem d61_l4_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 4 d61_l4 = true := checkDesubChildren_cons_of d66_ok d61_l5_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 3) d67 = true := rfl
private def d61_l3 : List DesubTree := d67 :: d61_l4
private theorem d61_l3_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 3 d61_l3 = true := checkDesubChildren_cons_of d67_ok d61_l4_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 2) d68 = true := rfl
private def d61_l2 : List DesubTree := d68 :: d61_l3
private theorem d61_l2_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 2 d61_l2 = true := checkDesubChildren_cons_of d68_ok d61_l3_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 1) d69 = true := rfl
private def d61_l1 : List DesubTree := d69 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 1 d61_l1 = true := checkDesubChildren_cons_of d69_ok d61_l2_ok
private def d70 : DesubTree := (DL 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2191 ((A0.setP 0 1).setS 0 0) d70 = true := rfl
private def d61_l0 : List DesubTree := d70 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS1Tbl st_2191 (A0.setP 0 1) 0 T 0 d61_l0 = true := checkDesubChildren_cons_of d70_ok d61_l1_ok
private def d61 : DesubTree := BS 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2191 (A0.setP 0 1) d61 = true := checkDesubTree_branchS_of rfl d61_l0_ok
private def d60_l1 : List DesubTree := d61 :: d60_tl
private theorem d60_l1_ok : checkDesubChildren certSigmaS1Tbl st_2191 A0 0 F 1 d60_l1 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d71 : DesubTree := (DR 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2191 (A0.setP 0 0) d71 = true := rfl
private def d60_l0 : List DesubTree := d71 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS1Tbl st_2191 A0 0 F 0 d60_l0 = true := checkDesubChildren_cons_of d71_ok d60_l1_ok
private def d60 : DesubTree := BP 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2191 A0 d60 = true := checkDesubTree_branchP_of rfl d60_l0_ok
private theorem st_2191_ok : ∃ st mv, certSigmaS1Tbl.get 2191 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2191) (mv := MD d60) rfl (checkSigmaMove_desub_of rfl d60_ok)

private def st_2192 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d72_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d72_tl_ok : checkDesubChildren certSigmaS1Tbl st_2192 A0 0 F 2 d72_tl = true := rfl
private def d73_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d73_tl_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 9 d73_tl = true := rfl
private def d74 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 8) d74 = true := rfl
private def d73_l8 : List DesubTree := d74 :: d73_tl
private theorem d73_l8_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 8 d73_l8 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DL 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 7) d75 = true := rfl
private def d73_l7 : List DesubTree := d75 :: d73_l8
private theorem d73_l7_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 7 d73_l7 = true := checkDesubChildren_cons_of d75_ok d73_l8_ok
private def d76 : DesubTree := (DL 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 6) d76 = true := rfl
private def d73_l6 : List DesubTree := d76 :: d73_l7
private theorem d73_l6_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 6 d73_l6 = true := checkDesubChildren_cons_of d76_ok d73_l7_ok
private def d77 : DesubTree := (DL 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 5) d77 = true := rfl
private def d73_l5 : List DesubTree := d77 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 5 d73_l5 = true := checkDesubChildren_cons_of d77_ok d73_l6_ok
private def d78 : DesubTree := (DL 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 4) d78 = true := rfl
private def d73_l4 : List DesubTree := d78 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 4 d73_l4 = true := checkDesubChildren_cons_of d78_ok d73_l5_ok
private def d79 : DesubTree := (DL 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 3) d79 = true := rfl
private def d73_l3 : List DesubTree := d79 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 3 d73_l3 = true := checkDesubChildren_cons_of d79_ok d73_l4_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 2) d80 = true := rfl
private def d73_l2 : List DesubTree := d80 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 2 d73_l2 = true := checkDesubChildren_cons_of d80_ok d73_l3_ok
private def d81 : DesubTree := (DL 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 1) d81 = true := rfl
private def d73_l1 : List DesubTree := d81 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 1 d73_l1 = true := checkDesubChildren_cons_of d81_ok d73_l2_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2192 ((A0.setP 0 1).setS 0 0) d82 = true := rfl
private def d73_l0 : List DesubTree := d82 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS1Tbl st_2192 (A0.setP 0 1) 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d82_ok d73_l1_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2192 (A0.setP 0 1) d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def d72_l1 : List DesubTree := d73 :: d72_tl
private theorem d72_l1_ok : checkDesubChildren certSigmaS1Tbl st_2192 A0 0 F 1 d72_l1 = true := checkDesubChildren_cons_of d73_ok d72_tl_ok
private def d83 : DesubTree := (DR 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2192 (A0.setP 0 0) d83 = true := rfl
private def d72_l0 : List DesubTree := d83 :: d72_l1
private theorem d72_l0_ok : checkDesubChildren certSigmaS1Tbl st_2192 A0 0 F 0 d72_l0 = true := checkDesubChildren_cons_of d83_ok d72_l1_ok
private def d72 : DesubTree := BP 0 d72_l0
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2192 A0 d72 = true := checkDesubTree_branchP_of rfl d72_l0_ok
private theorem st_2192_ok : ∃ st mv, certSigmaS1Tbl.get 2192 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2192) (mv := MD d72) rfl (checkSigmaMove_desub_of rfl d72_ok)

private def st_2193 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 7)
private def d84_tl : List DesubTree := []
private theorem d84_tl_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 11 d84_tl = true := rfl
private def d85_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d85_tl_ok : checkDesubChildren certSigmaS1Tbl st_2193 (A0.setS 0 10) 1 F 2 d85_tl = true := rfl
private def d86_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d86_tl_ok : checkDesubChildren certSigmaS1Tbl st_2193 ((A0.setS 0 10).setP 1 1) 1 T 0 d86_tl = true := rfl
private def d86 : DesubTree := BS 1 d86_tl
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2193 ((A0.setS 0 10).setP 1 1) d86 = true := checkDesubTree_branchS_of rfl d86_tl_ok
private def d85_l1 : List DesubTree := d86 :: d85_tl
private theorem d85_l1_ok : checkDesubChildren certSigmaS1Tbl st_2193 (A0.setS 0 10) 1 F 1 d85_l1 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d87 : DesubTree := (DG 2 1)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2193 ((A0.setS 0 10).setP 1 0) d87 = true := rfl
private def d85_l0 : List DesubTree := d87 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS1Tbl st_2193 (A0.setS 0 10) 1 F 0 d85_l0 = true := checkDesubChildren_cons_of d87_ok d85_l1_ok
private def d85 : DesubTree := BP 1 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 10) d85 = true := checkDesubTree_branchP_of rfl d85_l0_ok
private def d84_l10 : List DesubTree := d85 :: d84_tl
private theorem d84_l10_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 10 d84_l10 = true := checkDesubChildren_cons_of d85_ok d84_tl_ok
private def d88 : DesubTree := (DL 0)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 9) d88 = true := rfl
private def d84_l9 : List DesubTree := d88 :: d84_l10
private theorem d84_l9_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 9 d84_l9 = true := checkDesubChildren_cons_of d88_ok d84_l10_ok
private def d89 : DesubTree := (DL 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 8) d89 = true := rfl
private def d84_l8 : List DesubTree := d89 :: d84_l9
private theorem d84_l8_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 8 d84_l8 = true := checkDesubChildren_cons_of d89_ok d84_l9_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 7) d90 = true := rfl
private def d84_l7 : List DesubTree := d90 :: d84_l8
private theorem d84_l7_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 7 d84_l7 = true := checkDesubChildren_cons_of d90_ok d84_l8_ok
private def d91 : DesubTree := (DL 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 6) d91 = true := rfl
private def d84_l6 : List DesubTree := d91 :: d84_l7
private theorem d84_l6_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 6 d84_l6 = true := checkDesubChildren_cons_of d91_ok d84_l7_ok
private def d92 : DesubTree := (DL 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 5) d92 = true := rfl
private def d84_l5 : List DesubTree := d92 :: d84_l6
private theorem d84_l5_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 5 d84_l5 = true := checkDesubChildren_cons_of d92_ok d84_l6_ok
private def d93 : DesubTree := (DL 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 4) d93 = true := rfl
private def d84_l4 : List DesubTree := d93 :: d84_l5
private theorem d84_l4_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 4 d84_l4 = true := checkDesubChildren_cons_of d93_ok d84_l5_ok
private def d94 : DesubTree := (DL 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 3) d94 = true := rfl
private def d84_l3 : List DesubTree := d94 :: d84_l4
private theorem d84_l3_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 3 d84_l3 = true := checkDesubChildren_cons_of d94_ok d84_l4_ok
private def d95 : DesubTree := (DL 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 2) d95 = true := rfl
private def d84_l2 : List DesubTree := d95 :: d84_l3
private theorem d84_l2_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 2 d84_l2 = true := checkDesubChildren_cons_of d95_ok d84_l3_ok
private def d96 : DesubTree := (DL 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 1) d96 = true := rfl
private def d84_l1 : List DesubTree := d96 :: d84_l2
private theorem d84_l1_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 1 d84_l1 = true := checkDesubChildren_cons_of d96_ok d84_l2_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2193 (A0.setS 0 0) d97 = true := rfl
private def d84_l0 : List DesubTree := d97 :: d84_l1
private theorem d84_l0_ok : checkDesubChildren certSigmaS1Tbl st_2193 A0 0 T 0 d84_l0 = true := checkDesubChildren_cons_of d97_ok d84_l1_ok
private def d84 : DesubTree := BS 0 d84_l0
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2193 A0 d84 = true := checkDesubTree_branchS_of rfl d84_l0_ok
private theorem st_2193_ok : ∃ st mv, certSigmaS1Tbl.get 2193 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2193) (mv := MD d84) rfl (checkSigmaMove_desub_of rfl d84_ok)

private def st_2194 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d98_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d98_tl_ok : checkDesubChildren certSigmaS1Tbl st_2194 A0 0 T 0 d98_tl = true := rfl
private def d98 : DesubTree := BS 0 d98_tl
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2194 A0 d98 = true := checkDesubTree_branchS_of rfl d98_tl_ok
private theorem st_2194_ok : ∃ st mv, certSigmaS1Tbl.get 2194 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2194) (mv := MD d98) rfl (checkSigmaMove_desub_of rfl d98_ok)

private def st_2195 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d99_tl : List DesubTree := [(DL 0)]
private theorem d99_tl_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 10 d99_tl = true := rfl
private def d100_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d100_tl_ok : checkDesubChildren certSigmaS1Tbl st_2195 (A0.setS 0 9) 1 F 4 d100_tl = true := rfl
private def d101_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d101_tl_ok : checkDesubChildren certSigmaS1Tbl st_2195 ((A0.setS 0 9).setP 1 3) 1 T 0 d101_tl = true := rfl
private def d101 : DesubTree := BS 1 d101_tl
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2195 ((A0.setS 0 9).setP 1 3) d101 = true := checkDesubTree_branchS_of rfl d101_tl_ok
private def d100_l3 : List DesubTree := d101 :: d100_tl
private theorem d100_l3_ok : checkDesubChildren certSigmaS1Tbl st_2195 (A0.setS 0 9) 1 F 3 d100_l3 = true := checkDesubChildren_cons_of d101_ok d100_tl_ok
private def d102 : DesubTree := (DG 2 1)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2195 ((A0.setS 0 9).setP 1 2) d102 = true := rfl
private def d100_l2 : List DesubTree := d102 :: d100_l3
private theorem d100_l2_ok : checkDesubChildren certSigmaS1Tbl st_2195 (A0.setS 0 9) 1 F 2 d100_l2 = true := checkDesubChildren_cons_of d102_ok d100_l3_ok
private def d103 : DesubTree := (DG 2 1)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2195 ((A0.setS 0 9).setP 1 1) d103 = true := rfl
private def d100_l1 : List DesubTree := d103 :: d100_l2
private theorem d100_l1_ok : checkDesubChildren certSigmaS1Tbl st_2195 (A0.setS 0 9) 1 F 1 d100_l1 = true := checkDesubChildren_cons_of d103_ok d100_l2_ok
private def d104 : DesubTree := (DG 2 1)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2195 ((A0.setS 0 9).setP 1 0) d104 = true := rfl
private def d100_l0 : List DesubTree := d104 :: d100_l1
private theorem d100_l0_ok : checkDesubChildren certSigmaS1Tbl st_2195 (A0.setS 0 9) 1 F 0 d100_l0 = true := checkDesubChildren_cons_of d104_ok d100_l1_ok
private def d100 : DesubTree := BP 1 d100_l0
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 9) d100 = true := checkDesubTree_branchP_of rfl d100_l0_ok
private def d99_l9 : List DesubTree := d100 :: d99_tl
private theorem d99_l9_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 9 d99_l9 = true := checkDesubChildren_cons_of d100_ok d99_tl_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 8) d105 = true := rfl
private def d99_l8 : List DesubTree := d105 :: d99_l9
private theorem d99_l8_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 8 d99_l8 = true := checkDesubChildren_cons_of d105_ok d99_l9_ok
private def d106 : DesubTree := (DL 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 7) d106 = true := rfl
private def d99_l7 : List DesubTree := d106 :: d99_l8
private theorem d99_l7_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 7 d99_l7 = true := checkDesubChildren_cons_of d106_ok d99_l8_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 6) d107 = true := rfl
private def d99_l6 : List DesubTree := d107 :: d99_l7
private theorem d99_l6_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 6 d99_l6 = true := checkDesubChildren_cons_of d107_ok d99_l7_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 5) d108 = true := rfl
private def d99_l5 : List DesubTree := d108 :: d99_l6
private theorem d99_l5_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 5 d99_l5 = true := checkDesubChildren_cons_of d108_ok d99_l6_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 4) d109 = true := rfl
private def d99_l4 : List DesubTree := d109 :: d99_l5
private theorem d99_l4_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 4 d99_l4 = true := checkDesubChildren_cons_of d109_ok d99_l5_ok
private def d110 : DesubTree := (DL 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 3) d110 = true := rfl
private def d99_l3 : List DesubTree := d110 :: d99_l4
private theorem d99_l3_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 3 d99_l3 = true := checkDesubChildren_cons_of d110_ok d99_l4_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 2) d111 = true := rfl
private def d99_l2 : List DesubTree := d111 :: d99_l3
private theorem d99_l2_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 2 d99_l2 = true := checkDesubChildren_cons_of d111_ok d99_l3_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 1) d112 = true := rfl
private def d99_l1 : List DesubTree := d112 :: d99_l2
private theorem d99_l1_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 1 d99_l1 = true := checkDesubChildren_cons_of d112_ok d99_l2_ok
private def d113 : DesubTree := (DL 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2195 (A0.setS 0 0) d113 = true := rfl
private def d99_l0 : List DesubTree := d113 :: d99_l1
private theorem d99_l0_ok : checkDesubChildren certSigmaS1Tbl st_2195 A0 0 T 0 d99_l0 = true := checkDesubChildren_cons_of d113_ok d99_l1_ok
private def d99 : DesubTree := BS 0 d99_l0
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2195 A0 d99 = true := checkDesubTree_branchS_of rfl d99_l0_ok
private theorem st_2195_ok : ∃ st mv, certSigmaS1Tbl.get 2195 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2195) (mv := MD d99) rfl (checkSigmaMove_desub_of rfl d99_ok)

private def st_2196 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d114_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS1Tbl st_2196 A0 0 T 0 d114_tl = true := rfl
private def d114 : DesubTree := BS 0 d114_tl
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2196 A0 d114 = true := checkDesubTree_branchS_of rfl d114_tl_ok
private theorem st_2196_ok : ∃ st mv, certSigmaS1Tbl.get 2196 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2196) (mv := MD d114) rfl (checkSigmaMove_desub_of rfl d114_ok)

private def st_2197 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def d115_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d115_tl_ok : checkDesubChildren certSigmaS1Tbl st_2197 A0 0 T 0 d115_tl = true := rfl
private def d115 : DesubTree := BS 0 d115_tl
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2197 A0 d115 = true := checkDesubTree_branchS_of rfl d115_tl_ok
private theorem st_2197_ok : ∃ st mv, certSigmaS1Tbl.get 2197 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2197) (mv := MD d115) rfl (checkSigmaMove_desub_of rfl d115_ok)

private def st_2198 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 7)
private def d116_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl st_2198 A0 0 F 4 d116_tl = true := rfl
private def d117_tl : List DesubTree := [(DG 2 0)]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 10 d117_tl = true := rfl
private def d118_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d118_tl_ok : checkDesubChildren certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 9) 1 F 0 d118_tl = true := rfl
private def d118 : DesubTree := BP 1 d118_tl
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 9) d118 = true := checkDesubTree_branchP_of rfl d118_tl_ok
private def d117_l9 : List DesubTree := d118 :: d117_tl
private theorem d117_l9_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 9 d117_l9 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DG 2 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 8) d119 = true := rfl
private def d117_l8 : List DesubTree := d119 :: d117_l9
private theorem d117_l8_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 8 d117_l8 = true := checkDesubChildren_cons_of d119_ok d117_l9_ok
private def d120 : DesubTree := (DG 2 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 7) d120 = true := rfl
private def d117_l7 : List DesubTree := d120 :: d117_l8
private theorem d117_l7_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 7 d117_l7 = true := checkDesubChildren_cons_of d120_ok d117_l8_ok
private def d121 : DesubTree := (DG 2 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 6) d121 = true := rfl
private def d117_l6 : List DesubTree := d121 :: d117_l7
private theorem d117_l6_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 6 d117_l6 = true := checkDesubChildren_cons_of d121_ok d117_l7_ok
private def d122 : DesubTree := (DG 2 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 5) d122 = true := rfl
private def d117_l5 : List DesubTree := d122 :: d117_l6
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 5 d117_l5 = true := checkDesubChildren_cons_of d122_ok d117_l6_ok
private def d123 : DesubTree := (DG 2 0)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 4) d123 = true := rfl
private def d117_l4 : List DesubTree := d123 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 4 d117_l4 = true := checkDesubChildren_cons_of d123_ok d117_l5_ok
private def d124 : DesubTree := (DG 2 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 3) d124 = true := rfl
private def d117_l3 : List DesubTree := d124 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 3 d117_l3 = true := checkDesubChildren_cons_of d124_ok d117_l4_ok
private def d125 : DesubTree := (DG 2 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 2) d125 = true := rfl
private def d117_l2 : List DesubTree := d125 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 2 d117_l2 = true := checkDesubChildren_cons_of d125_ok d117_l3_ok
private def d126 : DesubTree := (DG 2 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 1) d126 = true := rfl
private def d117_l1 : List DesubTree := d126 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 1 d117_l1 = true := checkDesubChildren_cons_of d126_ok d117_l2_ok
private def d127 : DesubTree := (DG 2 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2198 ((A0.setP 0 3).setS 1 0) d127 = true := rfl
private def d117_l0 : List DesubTree := d127 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl st_2198 (A0.setP 0 3) 1 T 0 d117_l0 = true := checkDesubChildren_cons_of d127_ok d117_l1_ok
private def d117 : DesubTree := BS 1 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2198 (A0.setP 0 3) d117 = true := checkDesubTree_branchS_of rfl d117_l0_ok
private def d116_l3 : List DesubTree := d117 :: d116_tl
private theorem d116_l3_ok : checkDesubChildren certSigmaS1Tbl st_2198 A0 0 F 3 d116_l3 = true := checkDesubChildren_cons_of d117_ok d116_tl_ok
private def d128 : DesubTree := (DR 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2198 (A0.setP 0 2) d128 = true := rfl
private def d116_l2 : List DesubTree := d128 :: d116_l3
private theorem d116_l2_ok : checkDesubChildren certSigmaS1Tbl st_2198 A0 0 F 2 d116_l2 = true := checkDesubChildren_cons_of d128_ok d116_l3_ok
private def d129 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2198 (A0.setP 0 1) d129 = true := rfl
private def d116_l1 : List DesubTree := d129 :: d116_l2
private theorem d116_l1_ok : checkDesubChildren certSigmaS1Tbl st_2198 A0 0 F 1 d116_l1 = true := checkDesubChildren_cons_of d129_ok d116_l2_ok
private def d130 : DesubTree := (DR 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2198 (A0.setP 0 0) d130 = true := rfl
private def d116_l0 : List DesubTree := d130 :: d116_l1
private theorem d116_l0_ok : checkDesubChildren certSigmaS1Tbl st_2198 A0 0 F 0 d116_l0 = true := checkDesubChildren_cons_of d130_ok d116_l1_ok
private def d116 : DesubTree := BP 0 d116_l0
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2198 A0 d116 = true := checkDesubTree_branchP_of rfl d116_l0_ok
private theorem st_2198_ok : ∃ st mv, certSigmaS1Tbl.get 2198 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2198) (mv := MD d116) rfl (checkSigmaMove_desub_of rfl d116_ok)

private def st_2199 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d131_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d131_tl_ok : checkDesubChildren certSigmaS1Tbl st_2199 A0 0 F 2 d131_tl = true := rfl
private def d132 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2199 (A0.setP 0 1) d132 = true := rfl
private def d131_l1 : List DesubTree := d132 :: d131_tl
private theorem d131_l1_ok : checkDesubChildren certSigmaS1Tbl st_2199 A0 0 F 1 d131_l1 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d133 : DesubTree := (DR 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2199 (A0.setP 0 0) d133 = true := rfl
private def d131_l0 : List DesubTree := d133 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS1Tbl st_2199 A0 0 F 0 d131_l0 = true := checkDesubChildren_cons_of d133_ok d131_l1_ok
private def d131 : DesubTree := BP 0 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2199 A0 d131 = true := checkDesubTree_branchP_of rfl d131_l0_ok
private theorem st_2199_ok : ∃ st mv, certSigmaS1Tbl.get 2199 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2199) (mv := MD d131) rfl (checkSigmaMove_desub_of rfl d131_ok)

private def st_2200 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 7)
private def d134_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d134_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 A0 0 F 1 d134_tl = true := rfl
private def d135_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d135_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 6 d135_tl = true := rfl
private def d136_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d136_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 5) 1 F 1 d136_tl = true := rfl
private def d137_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d137_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d137_tl = true := rfl
private def d138 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d138 = true := rfl
private def d137_l3 : List DesubTree := d138 :: d137_tl
private theorem d137_l3_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d137_l3 = true := checkDesubChildren_cons_of d138_ok d137_tl_ok
private def d139 : DesubTree := (DL 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d139 = true := rfl
private def d137_l2 : List DesubTree := d139 :: d137_l3
private theorem d137_l2_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d137_l2 = true := checkDesubChildren_cons_of d139_ok d137_l3_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d140 = true := rfl
private def d137_l1 : List DesubTree := d140 :: d137_l2
private theorem d137_l1_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d137_l1 = true := checkDesubChildren_cons_of d140_ok d137_l2_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d141 = true := rfl
private def d137_l0 : List DesubTree := d141 :: d137_l1
private theorem d137_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d137_l0 = true := checkDesubChildren_cons_of d141_ok d137_l1_ok
private def d137 : DesubTree := BS 0 d137_l0
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 5).setP 1 0) d137 = true := checkDesubTree_branchS_of rfl d137_l0_ok
private def d136_l0 : List DesubTree := d137 :: d136_tl
private theorem d136_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 5) 1 F 0 d136_l0 = true := checkDesubChildren_cons_of d137_ok d136_tl_ok
private def d136 : DesubTree := BP 1 d136_l0
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 5) d136 = true := checkDesubTree_branchP_of rfl d136_l0_ok
private def d135_l5 : List DesubTree := d136 :: d135_tl
private theorem d135_l5_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 5 d135_l5 = true := checkDesubChildren_cons_of d136_ok d135_tl_ok
private def d142 : DesubTree := (DG 2 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 4) d142 = true := rfl
private def d135_l4 : List DesubTree := d142 :: d135_l5
private theorem d135_l4_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 4 d135_l4 = true := checkDesubChildren_cons_of d142_ok d135_l5_ok
private def d143_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d143_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 3) 1 F 1 d143_tl = true := rfl
private def d144_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d144_tl = true := rfl
private def d145 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d145 = true := rfl
private def d144_l3 : List DesubTree := d145 :: d144_tl
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d144_l3 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d146 = true := rfl
private def d144_l2 : List DesubTree := d146 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d144_l2 = true := checkDesubChildren_cons_of d146_ok d144_l3_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d147 = true := rfl
private def d144_l1 : List DesubTree := d147 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d144_l1 = true := checkDesubChildren_cons_of d147_ok d144_l2_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2200 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d148 = true := rfl
private def d144_l0 : List DesubTree := d148 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d144_l0 = true := checkDesubChildren_cons_of d148_ok d144_l1_ok
private def d144 : DesubTree := BS 0 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2200 (((A0.setP 0 0).setS 1 3).setP 1 0) d144 = true := checkDesubTree_branchS_of rfl d144_l0_ok
private def d143_l0 : List DesubTree := d144 :: d143_tl
private theorem d143_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 3) 1 F 0 d143_l0 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d143 : DesubTree := BP 1 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 3) d143 = true := checkDesubTree_branchP_of rfl d143_l0_ok
private def d135_l3 : List DesubTree := d143 :: d135_l4
private theorem d135_l3_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 3 d135_l3 = true := checkDesubChildren_cons_of d143_ok d135_l4_ok
private def d149 : DesubTree := (DG 2 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 2) d149 = true := rfl
private def d135_l2 : List DesubTree := d149 :: d135_l3
private theorem d135_l2_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 2 d135_l2 = true := checkDesubChildren_cons_of d149_ok d135_l3_ok
private def d150 : DesubTree := (DG 2 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 1) d150 = true := rfl
private def d135_l1 : List DesubTree := d150 :: d135_l2
private theorem d135_l1_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 1 d135_l1 = true := checkDesubChildren_cons_of d150_ok d135_l2_ok
private def d151 : DesubTree := (DG 2 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2200 ((A0.setP 0 0).setS 1 0) d151 = true := rfl
private def d135_l0 : List DesubTree := d151 :: d135_l1
private theorem d135_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 (A0.setP 0 0) 1 T 0 d135_l0 = true := checkDesubChildren_cons_of d151_ok d135_l1_ok
private def d135 : DesubTree := BS 1 d135_l0
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2200 (A0.setP 0 0) d135 = true := checkDesubTree_branchS_of rfl d135_l0_ok
private def d134_l0 : List DesubTree := d135 :: d134_tl
private theorem d134_l0_ok : checkDesubChildren certSigmaS1Tbl st_2200 A0 0 F 0 d134_l0 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d134 : DesubTree := BP 0 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2200 A0 d134 = true := checkDesubTree_branchP_of rfl d134_l0_ok
private theorem st_2200_ok : ∃ st mv, certSigmaS1Tbl.get 2200 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2200) (mv := MD d134) rfl (checkSigmaMove_desub_of rfl d134_ok)

private def st_2201 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d152_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl st_2201 A0 0 F 1 d152_tl = true := rfl
private def d153_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl st_2201 (A0.setP 0 0) 0 T 4 d153_tl = true := rfl
private def d154 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2201 ((A0.setP 0 0).setS 0 3) d154 = true := rfl
private def d153_l3 : List DesubTree := d154 :: d153_tl
private theorem d153_l3_ok : checkDesubChildren certSigmaS1Tbl st_2201 (A0.setP 0 0) 0 T 3 d153_l3 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2201 ((A0.setP 0 0).setS 0 2) d155 = true := rfl
private def d153_l2 : List DesubTree := d155 :: d153_l3
private theorem d153_l2_ok : checkDesubChildren certSigmaS1Tbl st_2201 (A0.setP 0 0) 0 T 2 d153_l2 = true := checkDesubChildren_cons_of d155_ok d153_l3_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2201 ((A0.setP 0 0).setS 0 1) d156 = true := rfl
private def d153_l1 : List DesubTree := d156 :: d153_l2
private theorem d153_l1_ok : checkDesubChildren certSigmaS1Tbl st_2201 (A0.setP 0 0) 0 T 1 d153_l1 = true := checkDesubChildren_cons_of d156_ok d153_l2_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2201 ((A0.setP 0 0).setS 0 0) d157 = true := rfl
private def d153_l0 : List DesubTree := d157 :: d153_l1
private theorem d153_l0_ok : checkDesubChildren certSigmaS1Tbl st_2201 (A0.setP 0 0) 0 T 0 d153_l0 = true := checkDesubChildren_cons_of d157_ok d153_l1_ok
private def d153 : DesubTree := BS 0 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2201 (A0.setP 0 0) d153 = true := checkDesubTree_branchS_of rfl d153_l0_ok
private def d152_l0 : List DesubTree := d153 :: d152_tl
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl st_2201 A0 0 F 0 d152_l0 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d152 : DesubTree := BP 0 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2201 A0 d152 = true := checkDesubTree_branchP_of rfl d152_l0_ok
private theorem st_2201_ok : ∃ st mv, certSigmaS1Tbl.get 2201 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2201) (mv := MD d152) rfl (checkSigmaMove_desub_of rfl d152_ok)

private def st_2202 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d158_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d158_tl_ok : checkDesubChildren certSigmaS1Tbl st_2202 A0 0 F 0 d158_tl = true := rfl
private def d158 : DesubTree := BP 0 d158_tl
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2202 A0 d158 = true := checkDesubTree_branchP_of rfl d158_tl_ok
private theorem st_2202_ok : ∃ st mv, certSigmaS1Tbl.get 2202 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2202) (mv := MD d158) rfl (checkSigmaMove_desub_of rfl d158_ok)

private def st_2203 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d159_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d159_tl_ok : checkDesubChildren certSigmaS1Tbl st_2203 A0 0 F 1 d159_tl = true := rfl
private def d160_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d160_tl_ok : checkDesubChildren certSigmaS1Tbl st_2203 (A0.setP 0 0) 0 T 4 d160_tl = true := rfl
private def d161 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2203 ((A0.setP 0 0).setS 0 3) d161 = true := rfl
private def d160_l3 : List DesubTree := d161 :: d160_tl
private theorem d160_l3_ok : checkDesubChildren certSigmaS1Tbl st_2203 (A0.setP 0 0) 0 T 3 d160_l3 = true := checkDesubChildren_cons_of d161_ok d160_tl_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2203 ((A0.setP 0 0).setS 0 2) d162 = true := rfl
private def d160_l2 : List DesubTree := d162 :: d160_l3
private theorem d160_l2_ok : checkDesubChildren certSigmaS1Tbl st_2203 (A0.setP 0 0) 0 T 2 d160_l2 = true := checkDesubChildren_cons_of d162_ok d160_l3_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2203 ((A0.setP 0 0).setS 0 1) d163 = true := rfl
private def d160_l1 : List DesubTree := d163 :: d160_l2
private theorem d160_l1_ok : checkDesubChildren certSigmaS1Tbl st_2203 (A0.setP 0 0) 0 T 1 d160_l1 = true := checkDesubChildren_cons_of d163_ok d160_l2_ok
private def d164 : DesubTree := (DL 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2203 ((A0.setP 0 0).setS 0 0) d164 = true := rfl
private def d160_l0 : List DesubTree := d164 :: d160_l1
private theorem d160_l0_ok : checkDesubChildren certSigmaS1Tbl st_2203 (A0.setP 0 0) 0 T 0 d160_l0 = true := checkDesubChildren_cons_of d164_ok d160_l1_ok
private def d160 : DesubTree := BS 0 d160_l0
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2203 (A0.setP 0 0) d160 = true := checkDesubTree_branchS_of rfl d160_l0_ok
private def d159_l0 : List DesubTree := d160 :: d159_tl
private theorem d159_l0_ok : checkDesubChildren certSigmaS1Tbl st_2203 A0 0 F 0 d159_l0 = true := checkDesubChildren_cons_of d160_ok d159_tl_ok
private def d159 : DesubTree := BP 0 d159_l0
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2203 A0 d159 = true := checkDesubTree_branchP_of rfl d159_l0_ok
private theorem st_2203_ok : ∃ st mv, certSigmaS1Tbl.get 2203 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2203) (mv := MD d159) rfl (checkSigmaMove_desub_of rfl d159_ok)

private def st_2204 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 3)
private def d165_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS1Tbl st_2204 A0 0 F 1 d165_tl = true := rfl
private def d166_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS1Tbl st_2204 (A0.setP 0 0) 0 T 4 d166_tl = true := rfl
private def d167 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2204 ((A0.setP 0 0).setS 0 3) d167 = true := rfl
private def d166_l3 : List DesubTree := d167 :: d166_tl
private theorem d166_l3_ok : checkDesubChildren certSigmaS1Tbl st_2204 (A0.setP 0 0) 0 T 3 d166_l3 = true := checkDesubChildren_cons_of d167_ok d166_tl_ok
private def d168 : DesubTree := (DL 0)
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2204 ((A0.setP 0 0).setS 0 2) d168 = true := rfl
private def d166_l2 : List DesubTree := d168 :: d166_l3
private theorem d166_l2_ok : checkDesubChildren certSigmaS1Tbl st_2204 (A0.setP 0 0) 0 T 2 d166_l2 = true := checkDesubChildren_cons_of d168_ok d166_l3_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2204 ((A0.setP 0 0).setS 0 1) d169 = true := rfl
private def d166_l1 : List DesubTree := d169 :: d166_l2
private theorem d166_l1_ok : checkDesubChildren certSigmaS1Tbl st_2204 (A0.setP 0 0) 0 T 1 d166_l1 = true := checkDesubChildren_cons_of d169_ok d166_l2_ok
private def d170 : DesubTree := (DL 0)
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2204 ((A0.setP 0 0).setS 0 0) d170 = true := rfl
private def d166_l0 : List DesubTree := d170 :: d166_l1
private theorem d166_l0_ok : checkDesubChildren certSigmaS1Tbl st_2204 (A0.setP 0 0) 0 T 0 d166_l0 = true := checkDesubChildren_cons_of d170_ok d166_l1_ok
private def d166 : DesubTree := BS 0 d166_l0
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2204 (A0.setP 0 0) d166 = true := checkDesubTree_branchS_of rfl d166_l0_ok
private def d165_l0 : List DesubTree := d166 :: d165_tl
private theorem d165_l0_ok : checkDesubChildren certSigmaS1Tbl st_2204 A0 0 F 0 d165_l0 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d165 : DesubTree := BP 0 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2204 A0 d165 = true := checkDesubTree_branchP_of rfl d165_l0_ok
private theorem st_2204_ok : ∃ st mv, certSigmaS1Tbl.get 2204 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2204) (mv := MD d165) rfl (checkSigmaMove_desub_of rfl d165_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2205 sl1 = true := rfl

private def st_2206 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 3)
private def d171_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DN (SW 2709 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS1Tbl st_2206 A0 0 T 0 d171_tl = true := rfl
private def d171 : DesubTree := BS 0 d171_tl
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2206 A0 d171 = true := checkDesubTree_branchS_of rfl d171_tl_ok
private theorem st_2206_ok : ∃ st mv, certSigmaS1Tbl.get 2206 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2206) (mv := MD d171) rfl (checkSigmaMove_desub_of rfl d171_ok)

private def st_2207 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 7)
private def d172_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d172_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 A0 0 F 1 d172_tl = true := rfl
private def d173_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d173_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 6 d173_tl = true := rfl
private def d174_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d174_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 5) 1 F 1 d174_tl = true := rfl
private def d175_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d175_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d175_tl = true := rfl
private def d176 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d176 = true := rfl
private def d175_l3 : List DesubTree := d176 :: d175_tl
private theorem d175_l3_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d175_l3 = true := checkDesubChildren_cons_of d176_ok d175_tl_ok
private def d177 : DesubTree := (DL 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d177 = true := rfl
private def d175_l2 : List DesubTree := d177 :: d175_l3
private theorem d175_l2_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d175_l2 = true := checkDesubChildren_cons_of d177_ok d175_l3_ok
private def d178 : DesubTree := (DL 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d178 = true := rfl
private def d175_l1 : List DesubTree := d178 :: d175_l2
private theorem d175_l1_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d175_l1 = true := checkDesubChildren_cons_of d178_ok d175_l2_ok
private def d179 : DesubTree := (DL 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d179 = true := rfl
private def d175_l0 : List DesubTree := d179 :: d175_l1
private theorem d175_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d175_l0 = true := checkDesubChildren_cons_of d179_ok d175_l1_ok
private def d175 : DesubTree := BS 0 d175_l0
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 5).setP 1 0) d175 = true := checkDesubTree_branchS_of rfl d175_l0_ok
private def d174_l0 : List DesubTree := d175 :: d174_tl
private theorem d174_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 5) 1 F 0 d174_l0 = true := checkDesubChildren_cons_of d175_ok d174_tl_ok
private def d174 : DesubTree := BP 1 d174_l0
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 5) d174 = true := checkDesubTree_branchP_of rfl d174_l0_ok
private def d173_l5 : List DesubTree := d174 :: d173_tl
private theorem d173_l5_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 5 d173_l5 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d180 : DesubTree := (DG 2 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 4) d180 = true := rfl
private def d173_l4 : List DesubTree := d180 :: d173_l5
private theorem d173_l4_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 4 d173_l4 = true := checkDesubChildren_cons_of d180_ok d173_l5_ok
private def d181_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 3) 1 F 1 d181_tl = true := rfl
private def d182_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d182_tl = true := rfl
private def d183 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d183 = true := rfl
private def d182_l3 : List DesubTree := d183 :: d182_tl
private theorem d182_l3_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d182_l3 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d184 = true := rfl
private def d182_l2 : List DesubTree := d184 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d182_l2 = true := checkDesubChildren_cons_of d184_ok d182_l3_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d185 = true := rfl
private def d182_l1 : List DesubTree := d185 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d182_l1 = true := checkDesubChildren_cons_of d185_ok d182_l2_ok
private def d186 : DesubTree := (DL 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2207 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d186 = true := rfl
private def d182_l0 : List DesubTree := d186 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d182_l0 = true := checkDesubChildren_cons_of d186_ok d182_l1_ok
private def d182 : DesubTree := BS 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2207 (((A0.setP 0 0).setS 1 3).setP 1 0) d182 = true := checkDesubTree_branchS_of rfl d182_l0_ok
private def d181_l0 : List DesubTree := d182 :: d181_tl
private theorem d181_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 3) 1 F 0 d181_l0 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d181 : DesubTree := BP 1 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 3) d181 = true := checkDesubTree_branchP_of rfl d181_l0_ok
private def d173_l3 : List DesubTree := d181 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 3 d173_l3 = true := checkDesubChildren_cons_of d181_ok d173_l4_ok
private def d187 : DesubTree := (DG 2 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 2) d187 = true := rfl
private def d173_l2 : List DesubTree := d187 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 2 d173_l2 = true := checkDesubChildren_cons_of d187_ok d173_l3_ok
private def d188 : DesubTree := (DG 2 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 1) d188 = true := rfl
private def d173_l1 : List DesubTree := d188 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 1 d173_l1 = true := checkDesubChildren_cons_of d188_ok d173_l2_ok
private def d189 : DesubTree := (DG 2 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2207 ((A0.setP 0 0).setS 1 0) d189 = true := rfl
private def d173_l0 : List DesubTree := d189 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 (A0.setP 0 0) 1 T 0 d173_l0 = true := checkDesubChildren_cons_of d189_ok d173_l1_ok
private def d173 : DesubTree := BS 1 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2207 (A0.setP 0 0) d173 = true := checkDesubTree_branchS_of rfl d173_l0_ok
private def d172_l0 : List DesubTree := d173 :: d172_tl
private theorem d172_l0_ok : checkDesubChildren certSigmaS1Tbl st_2207 A0 0 F 0 d172_l0 = true := checkDesubChildren_cons_of d173_ok d172_tl_ok
private def d172 : DesubTree := BP 0 d172_l0
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2207 A0 d172 = true := checkDesubTree_branchP_of rfl d172_l0_ok
private theorem st_2207_ok : ∃ st mv, certSigmaS1Tbl.get 2207 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2207) (mv := MD d172) rfl (checkSigmaMove_desub_of rfl d172_ok)

private def st_2208 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d190_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS1Tbl st_2208 A0 0 F 1 d190_tl = true := rfl
private def d191_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d191_tl_ok : checkDesubChildren certSigmaS1Tbl st_2208 (A0.setP 0 0) 0 T 4 d191_tl = true := rfl
private def d192 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2208 ((A0.setP 0 0).setS 0 3) d192 = true := rfl
private def d191_l3 : List DesubTree := d192 :: d191_tl
private theorem d191_l3_ok : checkDesubChildren certSigmaS1Tbl st_2208 (A0.setP 0 0) 0 T 3 d191_l3 = true := checkDesubChildren_cons_of d192_ok d191_tl_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2208 ((A0.setP 0 0).setS 0 2) d193 = true := rfl
private def d191_l2 : List DesubTree := d193 :: d191_l3
private theorem d191_l2_ok : checkDesubChildren certSigmaS1Tbl st_2208 (A0.setP 0 0) 0 T 2 d191_l2 = true := checkDesubChildren_cons_of d193_ok d191_l3_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2208 ((A0.setP 0 0).setS 0 1) d194 = true := rfl
private def d191_l1 : List DesubTree := d194 :: d191_l2
private theorem d191_l1_ok : checkDesubChildren certSigmaS1Tbl st_2208 (A0.setP 0 0) 0 T 1 d191_l1 = true := checkDesubChildren_cons_of d194_ok d191_l2_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2208 ((A0.setP 0 0).setS 0 0) d195 = true := rfl
private def d191_l0 : List DesubTree := d195 :: d191_l1
private theorem d191_l0_ok : checkDesubChildren certSigmaS1Tbl st_2208 (A0.setP 0 0) 0 T 0 d191_l0 = true := checkDesubChildren_cons_of d195_ok d191_l1_ok
private def d191 : DesubTree := BS 0 d191_l0
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2208 (A0.setP 0 0) d191 = true := checkDesubTree_branchS_of rfl d191_l0_ok
private def d190_l0 : List DesubTree := d191 :: d190_tl
private theorem d190_l0_ok : checkDesubChildren certSigmaS1Tbl st_2208 A0 0 F 0 d190_l0 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d190 : DesubTree := BP 0 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2208 A0 d190 = true := checkDesubTree_branchP_of rfl d190_l0_ok
private theorem st_2208_ok : ∃ st mv, certSigmaS1Tbl.get 2208 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2208) (mv := MD d190) rfl (checkSigmaMove_desub_of rfl d190_ok)

private def st_2209 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d196_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d196_tl_ok : checkDesubChildren certSigmaS1Tbl st_2209 A0 0 F 1 d196_tl = true := rfl
private def d197_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS1Tbl st_2209 (A0.setP 0 0) 0 T 4 d197_tl = true := rfl
private def d198 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2209 ((A0.setP 0 0).setS 0 3) d198 = true := rfl
private def d197_l3 : List DesubTree := d198 :: d197_tl
private theorem d197_l3_ok : checkDesubChildren certSigmaS1Tbl st_2209 (A0.setP 0 0) 0 T 3 d197_l3 = true := checkDesubChildren_cons_of d198_ok d197_tl_ok
private def d199 : DesubTree := (DL 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2209 ((A0.setP 0 0).setS 0 2) d199 = true := rfl
private def d197_l2 : List DesubTree := d199 :: d197_l3
private theorem d197_l2_ok : checkDesubChildren certSigmaS1Tbl st_2209 (A0.setP 0 0) 0 T 2 d197_l2 = true := checkDesubChildren_cons_of d199_ok d197_l3_ok
private def d200 : DesubTree := (DL 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2209 ((A0.setP 0 0).setS 0 1) d200 = true := rfl
private def d197_l1 : List DesubTree := d200 :: d197_l2
private theorem d197_l1_ok : checkDesubChildren certSigmaS1Tbl st_2209 (A0.setP 0 0) 0 T 1 d197_l1 = true := checkDesubChildren_cons_of d200_ok d197_l2_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2209 ((A0.setP 0 0).setS 0 0) d201 = true := rfl
private def d197_l0 : List DesubTree := d201 :: d197_l1
private theorem d197_l0_ok : checkDesubChildren certSigmaS1Tbl st_2209 (A0.setP 0 0) 0 T 0 d197_l0 = true := checkDesubChildren_cons_of d201_ok d197_l1_ok
private def d197 : DesubTree := BS 0 d197_l0
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2209 (A0.setP 0 0) d197 = true := checkDesubTree_branchS_of rfl d197_l0_ok
private def d196_l0 : List DesubTree := d197 :: d196_tl
private theorem d196_l0_ok : checkDesubChildren certSigmaS1Tbl st_2209 A0 0 F 0 d196_l0 = true := checkDesubChildren_cons_of d197_ok d196_tl_ok
private def d196 : DesubTree := BP 0 d196_l0
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2209 A0 d196 = true := checkDesubTree_branchP_of rfl d196_l0_ok
private theorem st_2209_ok : ∃ st mv, certSigmaS1Tbl.get 2209 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2209) (mv := MD d196) rfl (checkSigmaMove_desub_of rfl d196_ok)

private def st_2210 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 3)
private def d202_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl st_2210 A0 0 F 1 d202_tl = true := rfl
private def d203_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d203_tl_ok : checkDesubChildren certSigmaS1Tbl st_2210 (A0.setP 0 0) 0 T 4 d203_tl = true := rfl
private def d204 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2210 ((A0.setP 0 0).setS 0 3) d204 = true := rfl
private def d203_l3 : List DesubTree := d204 :: d203_tl
private theorem d203_l3_ok : checkDesubChildren certSigmaS1Tbl st_2210 (A0.setP 0 0) 0 T 3 d203_l3 = true := checkDesubChildren_cons_of d204_ok d203_tl_ok
private def d205 : DesubTree := (DL 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2210 ((A0.setP 0 0).setS 0 2) d205 = true := rfl
private def d203_l2 : List DesubTree := d205 :: d203_l3
private theorem d203_l2_ok : checkDesubChildren certSigmaS1Tbl st_2210 (A0.setP 0 0) 0 T 2 d203_l2 = true := checkDesubChildren_cons_of d205_ok d203_l3_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2210 ((A0.setP 0 0).setS 0 1) d206 = true := rfl
private def d203_l1 : List DesubTree := d206 :: d203_l2
private theorem d203_l1_ok : checkDesubChildren certSigmaS1Tbl st_2210 (A0.setP 0 0) 0 T 1 d203_l1 = true := checkDesubChildren_cons_of d206_ok d203_l2_ok
private def d207 : DesubTree := (DL 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2210 ((A0.setP 0 0).setS 0 0) d207 = true := rfl
private def d203_l0 : List DesubTree := d207 :: d203_l1
private theorem d203_l0_ok : checkDesubChildren certSigmaS1Tbl st_2210 (A0.setP 0 0) 0 T 0 d203_l0 = true := checkDesubChildren_cons_of d207_ok d203_l1_ok
private def d203 : DesubTree := BS 0 d203_l0
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2210 (A0.setP 0 0) d203 = true := checkDesubTree_branchS_of rfl d203_l0_ok
private def d202_l0 : List DesubTree := d203 :: d202_tl
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl st_2210 A0 0 F 0 d202_l0 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d202 : DesubTree := BP 0 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2210 A0 d202 = true := checkDesubTree_branchP_of rfl d202_l0_ok
private theorem st_2210_ok : ∃ st mv, certSigmaS1Tbl.get 2210 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2210) (mv := MD d202) rfl (checkSigmaMove_desub_of rfl d202_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2211 sl2 = true := rfl

private def st_2213 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def d208_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d208_tl_ok : checkDesubChildren certSigmaS1Tbl st_2213 A0 0 F 1 d208_tl = true := rfl
private def d209_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d209_tl_ok : checkDesubChildren certSigmaS1Tbl st_2213 (A0.setP 0 0) 0 T 4 d209_tl = true := rfl
private def d210 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2213 ((A0.setP 0 0).setS 0 3) d210 = true := rfl
private def d209_l3 : List DesubTree := d210 :: d209_tl
private theorem d209_l3_ok : checkDesubChildren certSigmaS1Tbl st_2213 (A0.setP 0 0) 0 T 3 d209_l3 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d211 : DesubTree := (DL 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2213 ((A0.setP 0 0).setS 0 2) d211 = true := rfl
private def d209_l2 : List DesubTree := d211 :: d209_l3
private theorem d209_l2_ok : checkDesubChildren certSigmaS1Tbl st_2213 (A0.setP 0 0) 0 T 2 d209_l2 = true := checkDesubChildren_cons_of d211_ok d209_l3_ok
private def d212 : DesubTree := (DL 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2213 ((A0.setP 0 0).setS 0 1) d212 = true := rfl
private def d209_l1 : List DesubTree := d212 :: d209_l2
private theorem d209_l1_ok : checkDesubChildren certSigmaS1Tbl st_2213 (A0.setP 0 0) 0 T 1 d209_l1 = true := checkDesubChildren_cons_of d212_ok d209_l2_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2213 ((A0.setP 0 0).setS 0 0) d213 = true := rfl
private def d209_l0 : List DesubTree := d213 :: d209_l1
private theorem d209_l0_ok : checkDesubChildren certSigmaS1Tbl st_2213 (A0.setP 0 0) 0 T 0 d209_l0 = true := checkDesubChildren_cons_of d213_ok d209_l1_ok
private def d209 : DesubTree := BS 0 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2213 (A0.setP 0 0) d209 = true := checkDesubTree_branchS_of rfl d209_l0_ok
private def d208_l0 : List DesubTree := d209 :: d208_tl
private theorem d208_l0_ok : checkDesubChildren certSigmaS1Tbl st_2213 A0 0 F 0 d208_l0 = true := checkDesubChildren_cons_of d209_ok d208_tl_ok
private def d208 : DesubTree := BP 0 d208_l0
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2213 A0 d208 = true := checkDesubTree_branchP_of rfl d208_l0_ok
private theorem st_2213_ok : ∃ st mv, certSigmaS1Tbl.get 2213 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2213) (mv := MD d208) rfl (checkSigmaMove_desub_of rfl d208_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2214 sl3 = true := rfl

private def st_2215 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T])] 7)
private def d214_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d214_tl_ok : checkDesubChildren certSigmaS1Tbl st_2215 A0 0 T 3 d214_tl = true := rfl
private def d215_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d215_tl_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 7 d215_tl = true := rfl
private def d216_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d216_tl_ok : checkDesubChildren certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 6) 1 T 0 d216_tl = true := rfl
private def d216 : DesubTree := BS 1 d216_tl
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 6) d216 = true := checkDesubTree_branchS_of rfl d216_tl_ok
private def d215_l6 : List DesubTree := d216 :: d215_tl
private theorem d215_l6_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 6 d215_l6 = true := checkDesubChildren_cons_of d216_ok d215_tl_ok
private def d217 : DesubTree := (DG 2 1)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 5) d217 = true := rfl
private def d215_l5 : List DesubTree := d217 :: d215_l6
private theorem d215_l5_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 5 d215_l5 = true := checkDesubChildren_cons_of d217_ok d215_l6_ok
private def d218 : DesubTree := (DG 2 1)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 4) d218 = true := rfl
private def d215_l4 : List DesubTree := d218 :: d215_l5
private theorem d215_l4_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 4 d215_l4 = true := checkDesubChildren_cons_of d218_ok d215_l5_ok
private def d219 : DesubTree := (DG 2 1)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 3) d219 = true := rfl
private def d215_l3 : List DesubTree := d219 :: d215_l4
private theorem d215_l3_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 3 d215_l3 = true := checkDesubChildren_cons_of d219_ok d215_l4_ok
private def d220 : DesubTree := (DG 2 1)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 2) d220 = true := rfl
private def d215_l2 : List DesubTree := d220 :: d215_l3
private theorem d215_l2_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 2 d215_l2 = true := checkDesubChildren_cons_of d220_ok d215_l3_ok
private def d221 : DesubTree := (DG 2 1)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 1) d221 = true := rfl
private def d215_l1 : List DesubTree := d221 :: d215_l2
private theorem d215_l1_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 1 d215_l1 = true := checkDesubChildren_cons_of d221_ok d215_l2_ok
private def d222 : DesubTree := (DG 2 1)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2215 ((A0.setS 0 2).setP 1 0) d222 = true := rfl
private def d215_l0 : List DesubTree := d222 :: d215_l1
private theorem d215_l0_ok : checkDesubChildren certSigmaS1Tbl st_2215 (A0.setS 0 2) 1 F 0 d215_l0 = true := checkDesubChildren_cons_of d222_ok d215_l1_ok
private def d215 : DesubTree := BP 1 d215_l0
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2215 (A0.setS 0 2) d215 = true := checkDesubTree_branchP_of rfl d215_l0_ok
private def d214_l2 : List DesubTree := d215 :: d214_tl
private theorem d214_l2_ok : checkDesubChildren certSigmaS1Tbl st_2215 A0 0 T 2 d214_l2 = true := checkDesubChildren_cons_of d215_ok d214_tl_ok
private def d223 : DesubTree := (DL 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2215 (A0.setS 0 1) d223 = true := rfl
private def d214_l1 : List DesubTree := d223 :: d214_l2
private theorem d214_l1_ok : checkDesubChildren certSigmaS1Tbl st_2215 A0 0 T 1 d214_l1 = true := checkDesubChildren_cons_of d223_ok d214_l2_ok
private def d224 : DesubTree := (DL 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2215 (A0.setS 0 0) d224 = true := rfl
private def d214_l0 : List DesubTree := d224 :: d214_l1
private theorem d214_l0_ok : checkDesubChildren certSigmaS1Tbl st_2215 A0 0 T 0 d214_l0 = true := checkDesubChildren_cons_of d224_ok d214_l1_ok
private def d214 : DesubTree := BS 0 d214_l0
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2215 A0 d214 = true := checkDesubTree_branchS_of rfl d214_l0_ok
private theorem st_2215_ok : ∃ st mv, certSigmaS1Tbl.get 2215 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2215) (mv := MD d214) rfl (checkSigmaMove_desub_of rfl d214_ok)

private def st_2216 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T])] 7)
private def d225_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d225_tl_ok : checkDesubChildren certSigmaS1Tbl st_2216 A0 0 T 3 d225_tl = true := rfl
private def d226_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d226_tl_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 7 d226_tl = true := rfl
private def d227_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d227_tl_ok : checkDesubChildren certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 6) 1 T 0 d227_tl = true := rfl
private def d227 : DesubTree := BS 1 d227_tl
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 6) d227 = true := checkDesubTree_branchS_of rfl d227_tl_ok
private def d226_l6 : List DesubTree := d227 :: d226_tl
private theorem d226_l6_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 6 d226_l6 = true := checkDesubChildren_cons_of d227_ok d226_tl_ok
private def d228 : DesubTree := (DG 2 1)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 5) d228 = true := rfl
private def d226_l5 : List DesubTree := d228 :: d226_l6
private theorem d226_l5_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 5 d226_l5 = true := checkDesubChildren_cons_of d228_ok d226_l6_ok
private def d229 : DesubTree := (DG 2 1)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 4) d229 = true := rfl
private def d226_l4 : List DesubTree := d229 :: d226_l5
private theorem d226_l4_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 4 d226_l4 = true := checkDesubChildren_cons_of d229_ok d226_l5_ok
private def d230 : DesubTree := (DG 2 1)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 3) d230 = true := rfl
private def d226_l3 : List DesubTree := d230 :: d226_l4
private theorem d226_l3_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 3 d226_l3 = true := checkDesubChildren_cons_of d230_ok d226_l4_ok
private def d231 : DesubTree := (DG 2 1)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 2) d231 = true := rfl
private def d226_l2 : List DesubTree := d231 :: d226_l3
private theorem d226_l2_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 2 d226_l2 = true := checkDesubChildren_cons_of d231_ok d226_l3_ok
private def d232 : DesubTree := (DG 2 1)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 1) d232 = true := rfl
private def d226_l1 : List DesubTree := d232 :: d226_l2
private theorem d226_l1_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 1 d226_l1 = true := checkDesubChildren_cons_of d232_ok d226_l2_ok
private def d233 : DesubTree := (DG 2 1)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2216 ((A0.setS 0 2).setP 1 0) d233 = true := rfl
private def d226_l0 : List DesubTree := d233 :: d226_l1
private theorem d226_l0_ok : checkDesubChildren certSigmaS1Tbl st_2216 (A0.setS 0 2) 1 F 0 d226_l0 = true := checkDesubChildren_cons_of d233_ok d226_l1_ok
private def d226 : DesubTree := BP 1 d226_l0
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2216 (A0.setS 0 2) d226 = true := checkDesubTree_branchP_of rfl d226_l0_ok
private def d225_l2 : List DesubTree := d226 :: d225_tl
private theorem d225_l2_ok : checkDesubChildren certSigmaS1Tbl st_2216 A0 0 T 2 d225_l2 = true := checkDesubChildren_cons_of d226_ok d225_tl_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2216 (A0.setS 0 1) d234 = true := rfl
private def d225_l1 : List DesubTree := d234 :: d225_l2
private theorem d225_l1_ok : checkDesubChildren certSigmaS1Tbl st_2216 A0 0 T 1 d225_l1 = true := checkDesubChildren_cons_of d234_ok d225_l2_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2216 (A0.setS 0 0) d235 = true := rfl
private def d225_l0 : List DesubTree := d235 :: d225_l1
private theorem d225_l0_ok : checkDesubChildren certSigmaS1Tbl st_2216 A0 0 T 0 d225_l0 = true := checkDesubChildren_cons_of d235_ok d225_l1_ok
private def d225 : DesubTree := BS 0 d225_l0
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2216 A0 d225 = true := checkDesubTree_branchS_of rfl d225_l0_ok
private theorem st_2216_ok : ∃ st mv, certSigmaS1Tbl.get 2216 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2216) (mv := MD d225) rfl (checkSigmaMove_desub_of rfl d225_ok)

private def st_2217 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T])] 7)
private def d236_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 A0 0 F 1 d236_tl = true := rfl
private def d237_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 6 d237_tl = true := rfl
private def d238_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d238_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 5) 1 F 1 d238_tl = true := rfl
private def d239_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d239_tl = true := rfl
private def d240 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d240 = true := rfl
private def d239_l3 : List DesubTree := d240 :: d239_tl
private theorem d239_l3_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d239_l3 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d241 = true := rfl
private def d239_l2 : List DesubTree := d241 :: d239_l3
private theorem d239_l2_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d239_l2 = true := checkDesubChildren_cons_of d241_ok d239_l3_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d242 = true := rfl
private def d239_l1 : List DesubTree := d242 :: d239_l2
private theorem d239_l1_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d239_l1 = true := checkDesubChildren_cons_of d242_ok d239_l2_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d243 = true := rfl
private def d239_l0 : List DesubTree := d243 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d239_l0 = true := checkDesubChildren_cons_of d243_ok d239_l1_ok
private def d239 : DesubTree := BS 0 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 5).setP 1 0) d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def d238_l0 : List DesubTree := d239 :: d238_tl
private theorem d238_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 5) 1 F 0 d238_l0 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d238 : DesubTree := BP 1 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 5) d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private def d237_l5 : List DesubTree := d238 :: d237_tl
private theorem d237_l5_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 5 d237_l5 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d244 : DesubTree := (DG 2 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 4) d244 = true := rfl
private def d237_l4 : List DesubTree := d244 :: d237_l5
private theorem d237_l4_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 4 d237_l4 = true := checkDesubChildren_cons_of d244_ok d237_l5_ok
private def d245_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d245_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 3) 1 F 1 d245_tl = true := rfl
private def d246_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d246_tl = true := rfl
private def d247 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d247 = true := rfl
private def d246_l3 : List DesubTree := d247 :: d246_tl
private theorem d246_l3_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d246_l3 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d248 = true := rfl
private def d246_l2 : List DesubTree := d248 :: d246_l3
private theorem d246_l2_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d246_l2 = true := checkDesubChildren_cons_of d248_ok d246_l3_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d249 = true := rfl
private def d246_l1 : List DesubTree := d249 :: d246_l2
private theorem d246_l1_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d246_l1 = true := checkDesubChildren_cons_of d249_ok d246_l2_ok
private def d250 : DesubTree := (DL 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2217 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d250 = true := rfl
private def d246_l0 : List DesubTree := d250 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d246_l0 = true := checkDesubChildren_cons_of d250_ok d246_l1_ok
private def d246 : DesubTree := BS 0 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2217 (((A0.setP 0 0).setS 1 3).setP 1 0) d246 = true := checkDesubTree_branchS_of rfl d246_l0_ok
private def d245_l0 : List DesubTree := d246 :: d245_tl
private theorem d245_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 3) 1 F 0 d245_l0 = true := checkDesubChildren_cons_of d246_ok d245_tl_ok
private def d245 : DesubTree := BP 1 d245_l0
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 3) d245 = true := checkDesubTree_branchP_of rfl d245_l0_ok
private def d237_l3 : List DesubTree := d245 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 3 d237_l3 = true := checkDesubChildren_cons_of d245_ok d237_l4_ok
private def d251 : DesubTree := (DG 2 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 2) d251 = true := rfl
private def d237_l2 : List DesubTree := d251 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 2 d237_l2 = true := checkDesubChildren_cons_of d251_ok d237_l3_ok
private def d252 : DesubTree := (DG 2 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 1) d252 = true := rfl
private def d237_l1 : List DesubTree := d252 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 1 d237_l1 = true := checkDesubChildren_cons_of d252_ok d237_l2_ok
private def d253 : DesubTree := (DG 2 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2217 ((A0.setP 0 0).setS 1 0) d253 = true := rfl
private def d237_l0 : List DesubTree := d253 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 (A0.setP 0 0) 1 T 0 d237_l0 = true := checkDesubChildren_cons_of d253_ok d237_l1_ok
private def d237 : DesubTree := BS 1 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2217 (A0.setP 0 0) d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private def d236_l0 : List DesubTree := d237 :: d236_tl
private theorem d236_l0_ok : checkDesubChildren certSigmaS1Tbl st_2217 A0 0 F 0 d236_l0 = true := checkDesubChildren_cons_of d237_ok d236_tl_ok
private def d236 : DesubTree := BP 0 d236_l0
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2217 A0 d236 = true := checkDesubTree_branchP_of rfl d236_l0_ok
private theorem st_2217_ok : ∃ st mv, certSigmaS1Tbl.get 2217 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2217) (mv := MD d236) rfl (checkSigmaMove_desub_of rfl d236_ok)

private def st_2218 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d254_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS1Tbl st_2218 A0 0 F 1 d254_tl = true := rfl
private def d255_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS1Tbl st_2218 (A0.setP 0 0) 0 T 4 d255_tl = true := rfl
private def d256 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2218 ((A0.setP 0 0).setS 0 3) d256 = true := rfl
private def d255_l3 : List DesubTree := d256 :: d255_tl
private theorem d255_l3_ok : checkDesubChildren certSigmaS1Tbl st_2218 (A0.setP 0 0) 0 T 3 d255_l3 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2218 ((A0.setP 0 0).setS 0 2) d257 = true := rfl
private def d255_l2 : List DesubTree := d257 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS1Tbl st_2218 (A0.setP 0 0) 0 T 2 d255_l2 = true := checkDesubChildren_cons_of d257_ok d255_l3_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2218 ((A0.setP 0 0).setS 0 1) d258 = true := rfl
private def d255_l1 : List DesubTree := d258 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS1Tbl st_2218 (A0.setP 0 0) 0 T 1 d255_l1 = true := checkDesubChildren_cons_of d258_ok d255_l2_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2218 ((A0.setP 0 0).setS 0 0) d259 = true := rfl
private def d255_l0 : List DesubTree := d259 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS1Tbl st_2218 (A0.setP 0 0) 0 T 0 d255_l0 = true := checkDesubChildren_cons_of d259_ok d255_l1_ok
private def d255 : DesubTree := BS 0 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2218 (A0.setP 0 0) d255 = true := checkDesubTree_branchS_of rfl d255_l0_ok
private def d254_l0 : List DesubTree := d255 :: d254_tl
private theorem d254_l0_ok : checkDesubChildren certSigmaS1Tbl st_2218 A0 0 F 0 d254_l0 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d254 : DesubTree := BP 0 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2218 A0 d254 = true := checkDesubTree_branchP_of rfl d254_l0_ok
private theorem st_2218_ok : ∃ st mv, certSigmaS1Tbl.get 2218 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2218) (mv := MD d254) rfl (checkSigmaMove_desub_of rfl d254_ok)

private def st_2219 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d260_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS1Tbl st_2219 A0 0 F 1 d260_tl = true := rfl
private def d261_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d261_tl_ok : checkDesubChildren certSigmaS1Tbl st_2219 (A0.setP 0 0) 0 T 4 d261_tl = true := rfl
private def d262 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2219 ((A0.setP 0 0).setS 0 3) d262 = true := rfl
private def d261_l3 : List DesubTree := d262 :: d261_tl
private theorem d261_l3_ok : checkDesubChildren certSigmaS1Tbl st_2219 (A0.setP 0 0) 0 T 3 d261_l3 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2219 ((A0.setP 0 0).setS 0 2) d263 = true := rfl
private def d261_l2 : List DesubTree := d263 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS1Tbl st_2219 (A0.setP 0 0) 0 T 2 d261_l2 = true := checkDesubChildren_cons_of d263_ok d261_l3_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2219 ((A0.setP 0 0).setS 0 1) d264 = true := rfl
private def d261_l1 : List DesubTree := d264 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS1Tbl st_2219 (A0.setP 0 0) 0 T 1 d261_l1 = true := checkDesubChildren_cons_of d264_ok d261_l2_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2219 ((A0.setP 0 0).setS 0 0) d265 = true := rfl
private def d261_l0 : List DesubTree := d265 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS1Tbl st_2219 (A0.setP 0 0) 0 T 0 d261_l0 = true := checkDesubChildren_cons_of d265_ok d261_l1_ok
private def d261 : DesubTree := BS 0 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2219 (A0.setP 0 0) d261 = true := checkDesubTree_branchS_of rfl d261_l0_ok
private def d260_l0 : List DesubTree := d261 :: d260_tl
private theorem d260_l0_ok : checkDesubChildren certSigmaS1Tbl st_2219 A0 0 F 0 d260_l0 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d260 : DesubTree := BP 0 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2219 A0 d260 = true := checkDesubTree_branchP_of rfl d260_l0_ok
private theorem st_2219_ok : ∃ st mv, certSigmaS1Tbl.get 2219 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2219) (mv := MD d260) rfl (checkSigmaMove_desub_of rfl d260_ok)

private def st_2220 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d266_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS1Tbl st_2220 A0 0 F 1 d266_tl = true := rfl
private def d267_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS1Tbl st_2220 (A0.setP 0 0) 0 T 4 d267_tl = true := rfl
private def d268 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2220 ((A0.setP 0 0).setS 0 3) d268 = true := rfl
private def d267_l3 : List DesubTree := d268 :: d267_tl
private theorem d267_l3_ok : checkDesubChildren certSigmaS1Tbl st_2220 (A0.setP 0 0) 0 T 3 d267_l3 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2220 ((A0.setP 0 0).setS 0 2) d269 = true := rfl
private def d267_l2 : List DesubTree := d269 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS1Tbl st_2220 (A0.setP 0 0) 0 T 2 d267_l2 = true := checkDesubChildren_cons_of d269_ok d267_l3_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2220 ((A0.setP 0 0).setS 0 1) d270 = true := rfl
private def d267_l1 : List DesubTree := d270 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS1Tbl st_2220 (A0.setP 0 0) 0 T 1 d267_l1 = true := checkDesubChildren_cons_of d270_ok d267_l2_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2220 ((A0.setP 0 0).setS 0 0) d271 = true := rfl
private def d267_l0 : List DesubTree := d271 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS1Tbl st_2220 (A0.setP 0 0) 0 T 0 d267_l0 = true := checkDesubChildren_cons_of d271_ok d267_l1_ok
private def d267 : DesubTree := BS 0 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2220 (A0.setP 0 0) d267 = true := checkDesubTree_branchS_of rfl d267_l0_ok
private def d266_l0 : List DesubTree := d267 :: d266_tl
private theorem d266_l0_ok : checkDesubChildren certSigmaS1Tbl st_2220 A0 0 F 0 d266_l0 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d266 : DesubTree := BP 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2220 A0 d266 = true := checkDesubTree_branchP_of rfl d266_l0_ok
private theorem st_2220_ok : ∃ st mv, certSigmaS1Tbl.get 2220 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2220) (mv := MD d266) rfl (checkSigmaMove_desub_of rfl d266_ok)

private def st_2221 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def d272_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d272_tl_ok : checkDesubChildren certSigmaS1Tbl st_2221 A0 0 F 1 d272_tl = true := rfl
private def d273_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d273_tl_ok : checkDesubChildren certSigmaS1Tbl st_2221 (A0.setP 0 0) 0 T 4 d273_tl = true := rfl
private def d274 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2221 ((A0.setP 0 0).setS 0 3) d274 = true := rfl
private def d273_l3 : List DesubTree := d274 :: d273_tl
private theorem d273_l3_ok : checkDesubChildren certSigmaS1Tbl st_2221 (A0.setP 0 0) 0 T 3 d273_l3 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d275 : DesubTree := (DL 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2221 ((A0.setP 0 0).setS 0 2) d275 = true := rfl
private def d273_l2 : List DesubTree := d275 :: d273_l3
private theorem d273_l2_ok : checkDesubChildren certSigmaS1Tbl st_2221 (A0.setP 0 0) 0 T 2 d273_l2 = true := checkDesubChildren_cons_of d275_ok d273_l3_ok
private def d276 : DesubTree := (DL 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2221 ((A0.setP 0 0).setS 0 1) d276 = true := rfl
private def d273_l1 : List DesubTree := d276 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS1Tbl st_2221 (A0.setP 0 0) 0 T 1 d273_l1 = true := checkDesubChildren_cons_of d276_ok d273_l2_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2221 ((A0.setP 0 0).setS 0 0) d277 = true := rfl
private def d273_l0 : List DesubTree := d277 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS1Tbl st_2221 (A0.setP 0 0) 0 T 0 d273_l0 = true := checkDesubChildren_cons_of d277_ok d273_l1_ok
private def d273 : DesubTree := BS 0 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2221 (A0.setP 0 0) d273 = true := checkDesubTree_branchS_of rfl d273_l0_ok
private def d272_l0 : List DesubTree := d273 :: d272_tl
private theorem d272_l0_ok : checkDesubChildren certSigmaS1Tbl st_2221 A0 0 F 0 d272_l0 = true := checkDesubChildren_cons_of d273_ok d272_tl_ok
private def d272 : DesubTree := BP 0 d272_l0
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2221 A0 d272 = true := checkDesubTree_branchP_of rfl d272_l0_ok
private theorem st_2221_ok : ∃ st mv, certSigmaS1Tbl.get 2221 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2221) (mv := MD d272) rfl (checkSigmaMove_desub_of rfl d272_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2222 sl4 = true := rfl

private def st_2224 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 7)
private def d278_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d278_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 A0 0 F 1 d278_tl = true := rfl
private def d279_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d279_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 6 d279_tl = true := rfl
private def d280_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d280_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 5) 1 F 1 d280_tl = true := rfl
private def d281_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d281_tl = true := rfl
private def d282 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d282 = true := rfl
private def d281_l3 : List DesubTree := d282 :: d281_tl
private theorem d281_l3_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d281_l3 = true := checkDesubChildren_cons_of d282_ok d281_tl_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d283 = true := rfl
private def d281_l2 : List DesubTree := d283 :: d281_l3
private theorem d281_l2_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d281_l2 = true := checkDesubChildren_cons_of d283_ok d281_l3_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d284 = true := rfl
private def d281_l1 : List DesubTree := d284 :: d281_l2
private theorem d281_l1_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d281_l1 = true := checkDesubChildren_cons_of d284_ok d281_l2_ok
private def d285 : DesubTree := (DL 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d285 = true := rfl
private def d281_l0 : List DesubTree := d285 :: d281_l1
private theorem d281_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d281_l0 = true := checkDesubChildren_cons_of d285_ok d281_l1_ok
private def d281 : DesubTree := BS 0 d281_l0
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 5).setP 1 0) d281 = true := checkDesubTree_branchS_of rfl d281_l0_ok
private def d280_l0 : List DesubTree := d281 :: d280_tl
private theorem d280_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 5) 1 F 0 d280_l0 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d280 : DesubTree := BP 1 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 5) d280 = true := checkDesubTree_branchP_of rfl d280_l0_ok
private def d279_l5 : List DesubTree := d280 :: d279_tl
private theorem d279_l5_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 5 d279_l5 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d286 : DesubTree := (DG 2 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 4) d286 = true := rfl
private def d279_l4 : List DesubTree := d286 :: d279_l5
private theorem d279_l4_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 4 d279_l4 = true := checkDesubChildren_cons_of d286_ok d279_l5_ok
private def d287_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 3) 1 F 1 d287_tl = true := rfl
private def d288_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d288_tl_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d288_tl = true := rfl
private def d289 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d289 = true := rfl
private def d288_l3 : List DesubTree := d289 :: d288_tl
private theorem d288_l3_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d288_l3 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d290 = true := rfl
private def d288_l2 : List DesubTree := d290 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d288_l2 = true := checkDesubChildren_cons_of d290_ok d288_l3_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d291 = true := rfl
private def d288_l1 : List DesubTree := d291 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d288_l1 = true := checkDesubChildren_cons_of d291_ok d288_l2_ok
private def d292 : DesubTree := (DL 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2224 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d292 = true := rfl
private def d288_l0 : List DesubTree := d292 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d288_l0 = true := checkDesubChildren_cons_of d292_ok d288_l1_ok
private def d288 : DesubTree := BS 0 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2224 (((A0.setP 0 0).setS 1 3).setP 1 0) d288 = true := checkDesubTree_branchS_of rfl d288_l0_ok
private def d287_l0 : List DesubTree := d288 :: d287_tl
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 3) 1 F 0 d287_l0 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d287 : DesubTree := BP 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 3) d287 = true := checkDesubTree_branchP_of rfl d287_l0_ok
private def d279_l3 : List DesubTree := d287 :: d279_l4
private theorem d279_l3_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 3 d279_l3 = true := checkDesubChildren_cons_of d287_ok d279_l4_ok
private def d293 : DesubTree := (DG 2 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 2) d293 = true := rfl
private def d279_l2 : List DesubTree := d293 :: d279_l3
private theorem d279_l2_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 2 d279_l2 = true := checkDesubChildren_cons_of d293_ok d279_l3_ok
private def d294 : DesubTree := (DG 2 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 1) d294 = true := rfl
private def d279_l1 : List DesubTree := d294 :: d279_l2
private theorem d279_l1_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 1 d279_l1 = true := checkDesubChildren_cons_of d294_ok d279_l2_ok
private def d295 : DesubTree := (DG 2 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2224 ((A0.setP 0 0).setS 1 0) d295 = true := rfl
private def d279_l0 : List DesubTree := d295 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 (A0.setP 0 0) 1 T 0 d279_l0 = true := checkDesubChildren_cons_of d295_ok d279_l1_ok
private def d279 : DesubTree := BS 1 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2224 (A0.setP 0 0) d279 = true := checkDesubTree_branchS_of rfl d279_l0_ok
private def d278_l0 : List DesubTree := d279 :: d278_tl
private theorem d278_l0_ok : checkDesubChildren certSigmaS1Tbl st_2224 A0 0 F 0 d278_l0 = true := checkDesubChildren_cons_of d279_ok d278_tl_ok
private def d278 : DesubTree := BP 0 d278_l0
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2224 A0 d278 = true := checkDesubTree_branchP_of rfl d278_l0_ok
private theorem st_2224_ok : ∃ st mv, certSigmaS1Tbl.get 2224 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2224) (mv := MD d278) rfl (checkSigmaMove_desub_of rfl d278_ok)

private def st_2225 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d296_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS1Tbl st_2225 A0 0 F 1 d296_tl = true := rfl
private def d297_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d297_tl_ok : checkDesubChildren certSigmaS1Tbl st_2225 (A0.setP 0 0) 0 T 4 d297_tl = true := rfl
private def d298 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2225 ((A0.setP 0 0).setS 0 3) d298 = true := rfl
private def d297_l3 : List DesubTree := d298 :: d297_tl
private theorem d297_l3_ok : checkDesubChildren certSigmaS1Tbl st_2225 (A0.setP 0 0) 0 T 3 d297_l3 = true := checkDesubChildren_cons_of d298_ok d297_tl_ok
private def d299 : DesubTree := (DL 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2225 ((A0.setP 0 0).setS 0 2) d299 = true := rfl
private def d297_l2 : List DesubTree := d299 :: d297_l3
private theorem d297_l2_ok : checkDesubChildren certSigmaS1Tbl st_2225 (A0.setP 0 0) 0 T 2 d297_l2 = true := checkDesubChildren_cons_of d299_ok d297_l3_ok
private def d300 : DesubTree := (DL 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2225 ((A0.setP 0 0).setS 0 1) d300 = true := rfl
private def d297_l1 : List DesubTree := d300 :: d297_l2
private theorem d297_l1_ok : checkDesubChildren certSigmaS1Tbl st_2225 (A0.setP 0 0) 0 T 1 d297_l1 = true := checkDesubChildren_cons_of d300_ok d297_l2_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2225 ((A0.setP 0 0).setS 0 0) d301 = true := rfl
private def d297_l0 : List DesubTree := d301 :: d297_l1
private theorem d297_l0_ok : checkDesubChildren certSigmaS1Tbl st_2225 (A0.setP 0 0) 0 T 0 d297_l0 = true := checkDesubChildren_cons_of d301_ok d297_l1_ok
private def d297 : DesubTree := BS 0 d297_l0
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2225 (A0.setP 0 0) d297 = true := checkDesubTree_branchS_of rfl d297_l0_ok
private def d296_l0 : List DesubTree := d297 :: d296_tl
private theorem d296_l0_ok : checkDesubChildren certSigmaS1Tbl st_2225 A0 0 F 0 d296_l0 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d296 : DesubTree := BP 0 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2225 A0 d296 = true := checkDesubTree_branchP_of rfl d296_l0_ok
private theorem st_2225_ok : ∃ st mv, certSigmaS1Tbl.get 2225 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2225) (mv := MD d296) rfl (checkSigmaMove_desub_of rfl d296_ok)

private def st_2226 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d302_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl st_2226 A0 0 F 1 d302_tl = true := rfl
private def d303_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS1Tbl st_2226 (A0.setP 0 0) 0 T 4 d303_tl = true := rfl
private def d304 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2226 ((A0.setP 0 0).setS 0 3) d304 = true := rfl
private def d303_l3 : List DesubTree := d304 :: d303_tl
private theorem d303_l3_ok : checkDesubChildren certSigmaS1Tbl st_2226 (A0.setP 0 0) 0 T 3 d303_l3 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2226 ((A0.setP 0 0).setS 0 2) d305 = true := rfl
private def d303_l2 : List DesubTree := d305 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS1Tbl st_2226 (A0.setP 0 0) 0 T 2 d303_l2 = true := checkDesubChildren_cons_of d305_ok d303_l3_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2226 ((A0.setP 0 0).setS 0 1) d306 = true := rfl
private def d303_l1 : List DesubTree := d306 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS1Tbl st_2226 (A0.setP 0 0) 0 T 1 d303_l1 = true := checkDesubChildren_cons_of d306_ok d303_l2_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2226 ((A0.setP 0 0).setS 0 0) d307 = true := rfl
private def d303_l0 : List DesubTree := d307 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS1Tbl st_2226 (A0.setP 0 0) 0 T 0 d303_l0 = true := checkDesubChildren_cons_of d307_ok d303_l1_ok
private def d303 : DesubTree := BS 0 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2226 (A0.setP 0 0) d303 = true := checkDesubTree_branchS_of rfl d303_l0_ok
private def d302_l0 : List DesubTree := d303 :: d302_tl
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl st_2226 A0 0 F 0 d302_l0 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d302 : DesubTree := BP 0 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2226 A0 d302 = true := checkDesubTree_branchP_of rfl d302_l0_ok
private theorem st_2226_ok : ∃ st mv, certSigmaS1Tbl.get 2226 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2226) (mv := MD d302) rfl (checkSigmaMove_desub_of rfl d302_ok)

private def st_2227 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d308_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d308_tl_ok : checkDesubChildren certSigmaS1Tbl st_2227 A0 0 F 1 d308_tl = true := rfl
private def d309_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d309_tl_ok : checkDesubChildren certSigmaS1Tbl st_2227 (A0.setP 0 0) 0 T 4 d309_tl = true := rfl
private def d310 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2227 ((A0.setP 0 0).setS 0 3) d310 = true := rfl
private def d309_l3 : List DesubTree := d310 :: d309_tl
private theorem d309_l3_ok : checkDesubChildren certSigmaS1Tbl st_2227 (A0.setP 0 0) 0 T 3 d309_l3 = true := checkDesubChildren_cons_of d310_ok d309_tl_ok
private def d311 : DesubTree := (DL 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2227 ((A0.setP 0 0).setS 0 2) d311 = true := rfl
private def d309_l2 : List DesubTree := d311 :: d309_l3
private theorem d309_l2_ok : checkDesubChildren certSigmaS1Tbl st_2227 (A0.setP 0 0) 0 T 2 d309_l2 = true := checkDesubChildren_cons_of d311_ok d309_l3_ok
private def d312 : DesubTree := (DL 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2227 ((A0.setP 0 0).setS 0 1) d312 = true := rfl
private def d309_l1 : List DesubTree := d312 :: d309_l2
private theorem d309_l1_ok : checkDesubChildren certSigmaS1Tbl st_2227 (A0.setP 0 0) 0 T 1 d309_l1 = true := checkDesubChildren_cons_of d312_ok d309_l2_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2227 ((A0.setP 0 0).setS 0 0) d313 = true := rfl
private def d309_l0 : List DesubTree := d313 :: d309_l1
private theorem d309_l0_ok : checkDesubChildren certSigmaS1Tbl st_2227 (A0.setP 0 0) 0 T 0 d309_l0 = true := checkDesubChildren_cons_of d313_ok d309_l1_ok
private def d309 : DesubTree := BS 0 d309_l0
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2227 (A0.setP 0 0) d309 = true := checkDesubTree_branchS_of rfl d309_l0_ok
private def d308_l0 : List DesubTree := d309 :: d308_tl
private theorem d308_l0_ok : checkDesubChildren certSigmaS1Tbl st_2227 A0 0 F 0 d308_l0 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d308 : DesubTree := BP 0 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2227 A0 d308 = true := checkDesubTree_branchP_of rfl d308_l0_ok
private theorem st_2227_ok : ∃ st mv, certSigmaS1Tbl.get 2227 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2227) (mv := MD d308) rfl (checkSigmaMove_desub_of rfl d308_ok)

private def st_2228 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T])] 7)
private def d314_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 6 d314_tl = true := rfl
private def d315_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl st_2228 (A0.setS 0 5) 1 F 1 d315_tl = true := rfl
private def d316_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DN (SW 2710 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS1Tbl st_2228 ((A0.setS 0 5).setP 1 0) 1 T 0 d316_tl = true := rfl
private def d316 : DesubTree := BS 1 d316_tl
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2228 ((A0.setS 0 5).setP 1 0) d316 = true := checkDesubTree_branchS_of rfl d316_tl_ok
private def d315_l0 : List DesubTree := d316 :: d315_tl
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl st_2228 (A0.setS 0 5) 1 F 0 d315_l0 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d315 : DesubTree := BP 1 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 5) d315 = true := checkDesubTree_branchP_of rfl d315_l0_ok
private def d314_l5 : List DesubTree := d315 :: d314_tl
private theorem d314_l5_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 5 d314_l5 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 4) d317 = true := rfl
private def d314_l4 : List DesubTree := d317 :: d314_l5
private theorem d314_l4_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d317_ok d314_l5_ok
private def d318 : DesubTree := (DL 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 3) d318 = true := rfl
private def d314_l3 : List DesubTree := d318 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d318_ok d314_l4_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 2) d319 = true := rfl
private def d314_l2 : List DesubTree := d319 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d319_ok d314_l3_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 1) d320 = true := rfl
private def d314_l1 : List DesubTree := d320 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d320_ok d314_l2_ok
private def d321 : DesubTree := (DL 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2228 (A0.setS 0 0) d321 = true := rfl
private def d314_l0 : List DesubTree := d321 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS1Tbl st_2228 A0 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d321_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2228 A0 d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private theorem st_2228_ok : ∃ st mv, certSigmaS1Tbl.get 2228 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2228) (mv := MD d314) rfl (checkSigmaMove_desub_of rfl d314_ok)

private def st_2229 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d322_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DN (SW 2711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d322_tl_ok : checkDesubChildren certSigmaS1Tbl st_2229 A0 0 T 0 d322_tl = true := rfl
private def d322 : DesubTree := BS 0 d322_tl
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2229 A0 d322 = true := checkDesubTree_branchS_of rfl d322_tl_ok
private theorem st_2229_ok : ∃ st mv, certSigmaS1Tbl.get 2229 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2229) (mv := MD d322) rfl (checkSigmaMove_desub_of rfl d322_ok)

private def st_2230 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 15)
private def d323_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d323_tl_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 6 d323_tl = true := rfl
private def d324 : DesubTree := (DL 6)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 5) d324 = true := rfl
private def d323_l5 : List DesubTree := d324 :: d323_tl
private theorem d323_l5_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 5 d323_l5 = true := checkDesubChildren_cons_of d324_ok d323_tl_ok
private def d325 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 4) d325 = true := rfl
private def d323_l4 : List DesubTree := d325 :: d323_l5
private theorem d323_l4_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 4 d323_l4 = true := checkDesubChildren_cons_of d325_ok d323_l5_ok
private def d326 : DesubTree := (DL 6)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 3) d326 = true := rfl
private def d323_l3 : List DesubTree := d326 :: d323_l4
private theorem d323_l3_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 3 d323_l3 = true := checkDesubChildren_cons_of d326_ok d323_l4_ok
private def d327 : DesubTree := (DL 6)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 2) d327 = true := rfl
private def d323_l2 : List DesubTree := d327 :: d323_l3
private theorem d323_l2_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 2 d323_l2 = true := checkDesubChildren_cons_of d327_ok d323_l3_ok
private def d328_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl st_2230 (A0.setS 3 1) 0 F 4 d328_tl = true := rfl
private def d329_tl : List DesubTree := [(DG 0 0)]
private theorem d329_tl_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 10 d329_tl = true := rfl
private def d330_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d330_tl_ok : checkDesubChildren certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) 1 F 4 d330_tl = true := rfl
private def d331_tl : List DesubTree := [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DN (SW 601 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 1 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 1 3) 0 T 0 d331_tl = true := rfl
private def d331 : DesubTree := BS 0 d331_tl
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2230 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 1 3) d331 = true := checkDesubTree_branchS_of rfl d331_tl_ok
private def d330_l3 : List DesubTree := d331 :: d330_tl
private theorem d330_l3_ok : checkDesubChildren certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) 1 F 3 d330_l3 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d332 : DesubTree := (DG 5 0)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2230 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 1 2) d332 = true := rfl
private def d330_l2 : List DesubTree := d332 :: d330_l3
private theorem d330_l2_ok : checkDesubChildren certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) 1 F 2 d330_l2 = true := checkDesubChildren_cons_of d332_ok d330_l3_ok
private def d333 : DesubTree := (DG 5 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2230 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 1 1) d333 = true := rfl
private def d330_l1 : List DesubTree := d333 :: d330_l2
private theorem d330_l1_ok : checkDesubChildren certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) 1 F 1 d330_l1 = true := checkDesubChildren_cons_of d333_ok d330_l2_ok
private def d334 : DesubTree := (DG 5 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2230 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 1 0) d334 = true := rfl
private def d330_l0 : List DesubTree := d334 :: d330_l1
private theorem d330_l0_ok : checkDesubChildren certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) 1 F 0 d330_l0 = true := checkDesubChildren_cons_of d334_ok d330_l1_ok
private def d330 : DesubTree := BP 1 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 9) d330 = true := checkDesubTree_branchP_of rfl d330_l0_ok
private def d329_l9 : List DesubTree := d330 :: d329_tl
private theorem d329_l9_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 9 d329_l9 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d335 : DesubTree := (DG 0 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 8) d335 = true := rfl
private def d329_l8 : List DesubTree := d335 :: d329_l9
private theorem d329_l8_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 8 d329_l8 = true := checkDesubChildren_cons_of d335_ok d329_l9_ok
private def d336 : DesubTree := (DG 0 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 7) d336 = true := rfl
private def d329_l7 : List DesubTree := d336 :: d329_l8
private theorem d329_l7_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 7 d329_l7 = true := checkDesubChildren_cons_of d336_ok d329_l8_ok
private def d337 : DesubTree := (DG 0 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 6) d337 = true := rfl
private def d329_l6 : List DesubTree := d337 :: d329_l7
private theorem d329_l6_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 6 d329_l6 = true := checkDesubChildren_cons_of d337_ok d329_l7_ok
private def d338 : DesubTree := (DG 0 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 5) d338 = true := rfl
private def d329_l5 : List DesubTree := d338 :: d329_l6
private theorem d329_l5_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 5 d329_l5 = true := checkDesubChildren_cons_of d338_ok d329_l6_ok
private def d339 : DesubTree := (DG 0 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 4) d339 = true := rfl
private def d329_l4 : List DesubTree := d339 :: d329_l5
private theorem d329_l4_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 4 d329_l4 = true := checkDesubChildren_cons_of d339_ok d329_l5_ok
private def d340 : DesubTree := (DG 0 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 3) d340 = true := rfl
private def d329_l3 : List DesubTree := d340 :: d329_l4
private theorem d329_l3_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 3 d329_l3 = true := checkDesubChildren_cons_of d340_ok d329_l4_ok
private def d341 : DesubTree := (DG 0 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 2) d341 = true := rfl
private def d329_l2 : List DesubTree := d341 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 2 d329_l2 = true := checkDesubChildren_cons_of d341_ok d329_l3_ok
private def d342 : DesubTree := (DG 0 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 1) d342 = true := rfl
private def d329_l1 : List DesubTree := d342 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 1 d329_l1 = true := checkDesubChildren_cons_of d342_ok d329_l2_ok
private def d343 : DesubTree := (DG 0 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2230 (((A0.setS 3 1).setP 0 3).setS 1 0) d343 = true := rfl
private def d329_l0 : List DesubTree := d343 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) 1 T 0 d329_l0 = true := checkDesubChildren_cons_of d343_ok d329_l1_ok
private def d329 : DesubTree := BS 1 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 3) d329 = true := checkDesubTree_branchS_of rfl d329_l0_ok
private def d328_l3 : List DesubTree := d329 :: d328_tl
private theorem d328_l3_ok : checkDesubChildren certSigmaS1Tbl st_2230 (A0.setS 3 1) 0 F 3 d328_l3 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d344 : DesubTree := (DG 2 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 2) d344 = true := rfl
private def d328_l2 : List DesubTree := d344 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS1Tbl st_2230 (A0.setS 3 1) 0 F 2 d328_l2 = true := checkDesubChildren_cons_of d344_ok d328_l3_ok
private def d345 : DesubTree := (DG 2 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 1) d345 = true := rfl
private def d328_l1 : List DesubTree := d345 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl st_2230 (A0.setS 3 1) 0 F 1 d328_l1 = true := checkDesubChildren_cons_of d345_ok d328_l2_ok
private def d346 : DesubTree := (DG 2 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2230 ((A0.setS 3 1).setP 0 0) d346 = true := rfl
private def d328_l0 : List DesubTree := d346 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl st_2230 (A0.setS 3 1) 0 F 0 d328_l0 = true := checkDesubChildren_cons_of d346_ok d328_l1_ok
private def d328 : DesubTree := BP 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 1) d328 = true := checkDesubTree_branchP_of rfl d328_l0_ok
private def d323_l1 : List DesubTree := d328 :: d323_l2
private theorem d323_l1_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 1 d323_l1 = true := checkDesubChildren_cons_of d328_ok d323_l2_ok
private def d347 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2230 (A0.setS 3 0) d347 = true := rfl
private def d323_l0 : List DesubTree := d347 :: d323_l1
private theorem d323_l0_ok : checkDesubChildren certSigmaS1Tbl st_2230 A0 3 T 0 d323_l0 = true := checkDesubChildren_cons_of d347_ok d323_l1_ok
private def d323 : DesubTree := BS 3 d323_l0
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2230 A0 d323 = true := checkDesubTree_branchS_of rfl d323_l0_ok
private theorem st_2230_ok : ∃ st mv, certSigmaS1Tbl.get 2230 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2230) (mv := MD d323) rfl (checkSigmaMove_desub_of rfl d323_ok)

private def st_2231 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 7)
private def d348_tl : List DesubTree := [(DL 0)]
private theorem d348_tl_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 10 d348_tl = true := rfl
private def d349_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d349_tl_ok : checkDesubChildren certSigmaS1Tbl st_2231 (A0.setS 0 9) 1 F 4 d349_tl = true := rfl
private def d350_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d350_tl_ok : checkDesubChildren certSigmaS1Tbl st_2231 ((A0.setS 0 9).setP 1 3) 1 T 0 d350_tl = true := rfl
private def d350 : DesubTree := BS 1 d350_tl
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2231 ((A0.setS 0 9).setP 1 3) d350 = true := checkDesubTree_branchS_of rfl d350_tl_ok
private def d349_l3 : List DesubTree := d350 :: d349_tl
private theorem d349_l3_ok : checkDesubChildren certSigmaS1Tbl st_2231 (A0.setS 0 9) 1 F 3 d349_l3 = true := checkDesubChildren_cons_of d350_ok d349_tl_ok
private def d351 : DesubTree := (DG 2 1)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2231 ((A0.setS 0 9).setP 1 2) d351 = true := rfl
private def d349_l2 : List DesubTree := d351 :: d349_l3
private theorem d349_l2_ok : checkDesubChildren certSigmaS1Tbl st_2231 (A0.setS 0 9) 1 F 2 d349_l2 = true := checkDesubChildren_cons_of d351_ok d349_l3_ok
private def d352 : DesubTree := (DG 2 1)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2231 ((A0.setS 0 9).setP 1 1) d352 = true := rfl
private def d349_l1 : List DesubTree := d352 :: d349_l2
private theorem d349_l1_ok : checkDesubChildren certSigmaS1Tbl st_2231 (A0.setS 0 9) 1 F 1 d349_l1 = true := checkDesubChildren_cons_of d352_ok d349_l2_ok
private def d353 : DesubTree := (DG 2 1)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2231 ((A0.setS 0 9).setP 1 0) d353 = true := rfl
private def d349_l0 : List DesubTree := d353 :: d349_l1
private theorem d349_l0_ok : checkDesubChildren certSigmaS1Tbl st_2231 (A0.setS 0 9) 1 F 0 d349_l0 = true := checkDesubChildren_cons_of d353_ok d349_l1_ok
private def d349 : DesubTree := BP 1 d349_l0
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 9) d349 = true := checkDesubTree_branchP_of rfl d349_l0_ok
private def d348_l9 : List DesubTree := d349 :: d348_tl
private theorem d348_l9_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 9 d348_l9 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 8) d354 = true := rfl
private def d348_l8 : List DesubTree := d354 :: d348_l9
private theorem d348_l8_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 8 d348_l8 = true := checkDesubChildren_cons_of d354_ok d348_l9_ok
private def d355 : DesubTree := (DL 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 7) d355 = true := rfl
private def d348_l7 : List DesubTree := d355 :: d348_l8
private theorem d348_l7_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 7 d348_l7 = true := checkDesubChildren_cons_of d355_ok d348_l8_ok
private def d356 : DesubTree := (DL 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 6) d356 = true := rfl
private def d348_l6 : List DesubTree := d356 :: d348_l7
private theorem d348_l6_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 6 d348_l6 = true := checkDesubChildren_cons_of d356_ok d348_l7_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 5) d357 = true := rfl
private def d348_l5 : List DesubTree := d357 :: d348_l6
private theorem d348_l5_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 5 d348_l5 = true := checkDesubChildren_cons_of d357_ok d348_l6_ok
private def d358 : DesubTree := (DL 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 4) d358 = true := rfl
private def d348_l4 : List DesubTree := d358 :: d348_l5
private theorem d348_l4_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 4 d348_l4 = true := checkDesubChildren_cons_of d358_ok d348_l5_ok
private def d359 : DesubTree := (DL 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 3) d359 = true := rfl
private def d348_l3 : List DesubTree := d359 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 3 d348_l3 = true := checkDesubChildren_cons_of d359_ok d348_l4_ok
private def d360 : DesubTree := (DL 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 2) d360 = true := rfl
private def d348_l2 : List DesubTree := d360 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 2 d348_l2 = true := checkDesubChildren_cons_of d360_ok d348_l3_ok
private def d361 : DesubTree := (DL 0)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 1) d361 = true := rfl
private def d348_l1 : List DesubTree := d361 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 1 d348_l1 = true := checkDesubChildren_cons_of d361_ok d348_l2_ok
private def d362 : DesubTree := (DL 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2231 (A0.setS 0 0) d362 = true := rfl
private def d348_l0 : List DesubTree := d362 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS1Tbl st_2231 A0 0 T 0 d348_l0 = true := checkDesubChildren_cons_of d362_ok d348_l1_ok
private def d348 : DesubTree := BS 0 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2231 A0 d348 = true := checkDesubTree_branchS_of rfl d348_l0_ok
private theorem st_2231_ok : ∃ st mv, certSigmaS1Tbl.get 2231 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2231) (mv := MD d348) rfl (checkSigmaMove_desub_of rfl d348_ok)

private def st_2232 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 7)
private def d363_tl : List DesubTree := [(DL 0)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 10 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl st_2232 (A0.setS 0 9) 1 F 4 d364_tl = true := rfl
private def d365_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl st_2232 ((A0.setS 0 9).setP 1 3) 1 T 0 d365_tl = true := rfl
private def d365 : DesubTree := BS 1 d365_tl
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2232 ((A0.setS 0 9).setP 1 3) d365 = true := checkDesubTree_branchS_of rfl d365_tl_ok
private def d364_l3 : List DesubTree := d365 :: d364_tl
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl st_2232 (A0.setS 0 9) 1 F 3 d364_l3 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DG 2 1)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2232 ((A0.setS 0 9).setP 1 2) d366 = true := rfl
private def d364_l2 : List DesubTree := d366 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl st_2232 (A0.setS 0 9) 1 F 2 d364_l2 = true := checkDesubChildren_cons_of d366_ok d364_l3_ok
private def d367 : DesubTree := (DG 2 1)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2232 ((A0.setS 0 9).setP 1 1) d367 = true := rfl
private def d364_l1 : List DesubTree := d367 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl st_2232 (A0.setS 0 9) 1 F 1 d364_l1 = true := checkDesubChildren_cons_of d367_ok d364_l2_ok
private def d368 : DesubTree := (DG 2 1)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2232 ((A0.setS 0 9).setP 1 0) d368 = true := rfl
private def d364_l0 : List DesubTree := d368 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl st_2232 (A0.setS 0 9) 1 F 0 d364_l0 = true := checkDesubChildren_cons_of d368_ok d364_l1_ok
private def d364 : DesubTree := BP 1 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 9) d364 = true := checkDesubTree_branchP_of rfl d364_l0_ok
private def d363_l9 : List DesubTree := d364 :: d363_tl
private theorem d363_l9_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 9 d363_l9 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 8) d369 = true := rfl
private def d363_l8 : List DesubTree := d369 :: d363_l9
private theorem d363_l8_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 8 d363_l8 = true := checkDesubChildren_cons_of d369_ok d363_l9_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 7) d370 = true := rfl
private def d363_l7 : List DesubTree := d370 :: d363_l8
private theorem d363_l7_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 7 d363_l7 = true := checkDesubChildren_cons_of d370_ok d363_l8_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 6) d371 = true := rfl
private def d363_l6 : List DesubTree := d371 :: d363_l7
private theorem d363_l6_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 6 d363_l6 = true := checkDesubChildren_cons_of d371_ok d363_l7_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 5) d372 = true := rfl
private def d363_l5 : List DesubTree := d372 :: d363_l6
private theorem d363_l5_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 5 d363_l5 = true := checkDesubChildren_cons_of d372_ok d363_l6_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 4) d373 = true := rfl
private def d363_l4 : List DesubTree := d373 :: d363_l5
private theorem d363_l4_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 4 d363_l4 = true := checkDesubChildren_cons_of d373_ok d363_l5_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 3) d374 = true := rfl
private def d363_l3 : List DesubTree := d374 :: d363_l4
private theorem d363_l3_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 3 d363_l3 = true := checkDesubChildren_cons_of d374_ok d363_l4_ok
private def d375 : DesubTree := (DL 0)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 2) d375 = true := rfl
private def d363_l2 : List DesubTree := d375 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 2 d363_l2 = true := checkDesubChildren_cons_of d375_ok d363_l3_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 1) d376 = true := rfl
private def d363_l1 : List DesubTree := d376 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 1 d363_l1 = true := checkDesubChildren_cons_of d376_ok d363_l2_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2232 (A0.setS 0 0) d377 = true := rfl
private def d363_l0 : List DesubTree := d377 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS1Tbl st_2232 A0 0 T 0 d363_l0 = true := checkDesubChildren_cons_of d377_ok d363_l1_ok
private def d363 : DesubTree := BS 0 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2232 A0 d363 = true := checkDesubTree_branchS_of rfl d363_l0_ok
private theorem st_2232_ok : ∃ st mv, certSigmaS1Tbl.get 2232 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2232) (mv := MD d363) rfl (checkSigmaMove_desub_of rfl d363_ok)

private def st_2233 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d378_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 6 d378_tl = true := rfl
private def d379 : DesubTree := (DL 6)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 5) d379 = true := rfl
private def d378_l5 : List DesubTree := d379 :: d378_tl
private theorem d378_l5_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 5 d378_l5 = true := checkDesubChildren_cons_of d379_ok d378_tl_ok
private def d380 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 4) d380 = true := rfl
private def d378_l4 : List DesubTree := d380 :: d378_l5
private theorem d378_l4_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 4 d378_l4 = true := checkDesubChildren_cons_of d380_ok d378_l5_ok
private def d381 : DesubTree := (DL 6)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 3) d381 = true := rfl
private def d378_l3 : List DesubTree := d381 :: d378_l4
private theorem d378_l3_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 3 d378_l3 = true := checkDesubChildren_cons_of d381_ok d378_l4_ok
private def d382 : DesubTree := (DL 6)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 2) d382 = true := rfl
private def d378_l2 : List DesubTree := d382 :: d378_l3
private theorem d378_l2_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 2 d378_l2 = true := checkDesubChildren_cons_of d382_ok d378_l3_ok
private def d383_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl st_2233 (A0.setS 2 1) 0 F 4 d383_tl = true := rfl
private def d384_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS1Tbl st_2233 ((A0.setS 2 1).setP 0 3) 1 T 0 d384_tl = true := rfl
private def d384 : DesubTree := BS 1 d384_tl
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2233 ((A0.setS 2 1).setP 0 3) d384 = true := checkDesubTree_branchS_of rfl d384_tl_ok
private def d383_l3 : List DesubTree := d384 :: d383_tl
private theorem d383_l3_ok : checkDesubChildren certSigmaS1Tbl st_2233 (A0.setS 2 1) 0 F 3 d383_l3 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DG 2 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2233 ((A0.setS 2 1).setP 0 2) d385 = true := rfl
private def d383_l2 : List DesubTree := d385 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS1Tbl st_2233 (A0.setS 2 1) 0 F 2 d383_l2 = true := checkDesubChildren_cons_of d385_ok d383_l3_ok
private def d386 : DesubTree := (DG 2 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2233 ((A0.setS 2 1).setP 0 1) d386 = true := rfl
private def d383_l1 : List DesubTree := d386 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS1Tbl st_2233 (A0.setS 2 1) 0 F 1 d383_l1 = true := checkDesubChildren_cons_of d386_ok d383_l2_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2233 ((A0.setS 2 1).setP 0 0) d387 = true := rfl
private def d383_l0 : List DesubTree := d387 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS1Tbl st_2233 (A0.setS 2 1) 0 F 0 d383_l0 = true := checkDesubChildren_cons_of d387_ok d383_l1_ok
private def d383 : DesubTree := BP 0 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 1) d383 = true := checkDesubTree_branchP_of rfl d383_l0_ok
private def d378_l1 : List DesubTree := d383 :: d378_l2
private theorem d378_l1_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 1 d378_l1 = true := checkDesubChildren_cons_of d383_ok d378_l2_ok
private def d388 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])])
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2233 (A0.setS 2 0) d388 = true := rfl
private def d378_l0 : List DesubTree := d388 :: d378_l1
private theorem d378_l0_ok : checkDesubChildren certSigmaS1Tbl st_2233 A0 2 T 0 d378_l0 = true := checkDesubChildren_cons_of d388_ok d378_l1_ok
private def d378 : DesubTree := BS 2 d378_l0
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2233 A0 d378 = true := checkDesubTree_branchS_of rfl d378_l0_ok
private theorem st_2233_ok : ∃ st mv, certSigmaS1Tbl.get 2233 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2233) (mv := MD d378) rfl (checkSigmaMove_desub_of rfl d378_ok)

private def st_2234 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d389_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d389_tl_ok : checkDesubChildren certSigmaS1Tbl st_2234 A0 0 T 0 d389_tl = true := rfl
private def d389 : DesubTree := BS 0 d389_tl
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2234 A0 d389 = true := checkDesubTree_branchS_of rfl d389_tl_ok
private theorem st_2234_ok : ∃ st mv, certSigmaS1Tbl.get 2234 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2234) (mv := MD d389) rfl (checkSigmaMove_desub_of rfl d389_ok)

private def st_2235 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d390_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d390_tl_ok : checkDesubChildren certSigmaS1Tbl st_2235 A0 0 T 0 d390_tl = true := rfl
private def d390 : DesubTree := BS 0 d390_tl
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2235 A0 d390 = true := checkDesubTree_branchS_of rfl d390_tl_ok
private theorem st_2235_ok : ∃ st mv, certSigmaS1Tbl.get 2235 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2235) (mv := MD d390) rfl (checkSigmaMove_desub_of rfl d390_ok)

private def st_2236 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d391_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 6 d391_tl = true := rfl
private def d392 : DesubTree := (DL 6)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 5) d392 = true := rfl
private def d391_l5 : List DesubTree := d392 :: d391_tl
private theorem d391_l5_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 5 d391_l5 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d393 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 4) d393 = true := rfl
private def d391_l4 : List DesubTree := d393 :: d391_l5
private theorem d391_l4_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 4 d391_l4 = true := checkDesubChildren_cons_of d393_ok d391_l5_ok
private def d394 : DesubTree := (DL 6)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 3) d394 = true := rfl
private def d391_l3 : List DesubTree := d394 :: d391_l4
private theorem d391_l3_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 3 d391_l3 = true := checkDesubChildren_cons_of d394_ok d391_l4_ok
private def d395 : DesubTree := (DL 6)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 2) d395 = true := rfl
private def d391_l2 : List DesubTree := d395 :: d391_l3
private theorem d391_l2_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 2 d391_l2 = true := checkDesubChildren_cons_of d395_ok d391_l3_ok
private def d396_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d396_tl_ok : checkDesubChildren certSigmaS1Tbl st_2236 (A0.setS 2 1) 0 F 4 d396_tl = true := rfl
private def d397_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]
private theorem d397_tl_ok : checkDesubChildren certSigmaS1Tbl st_2236 ((A0.setS 2 1).setP 0 3) 1 T 0 d397_tl = true := rfl
private def d397 : DesubTree := BS 1 d397_tl
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2236 ((A0.setS 2 1).setP 0 3) d397 = true := checkDesubTree_branchS_of rfl d397_tl_ok
private def d396_l3 : List DesubTree := d397 :: d396_tl
private theorem d396_l3_ok : checkDesubChildren certSigmaS1Tbl st_2236 (A0.setS 2 1) 0 F 3 d396_l3 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d398 : DesubTree := (DG 2 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2236 ((A0.setS 2 1).setP 0 2) d398 = true := rfl
private def d396_l2 : List DesubTree := d398 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS1Tbl st_2236 (A0.setS 2 1) 0 F 2 d396_l2 = true := checkDesubChildren_cons_of d398_ok d396_l3_ok
private def d399 : DesubTree := (DG 2 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2236 ((A0.setS 2 1).setP 0 1) d399 = true := rfl
private def d396_l1 : List DesubTree := d399 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS1Tbl st_2236 (A0.setS 2 1) 0 F 1 d396_l1 = true := checkDesubChildren_cons_of d399_ok d396_l2_ok
private def d400 : DesubTree := (DG 2 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2236 ((A0.setS 2 1).setP 0 0) d400 = true := rfl
private def d396_l0 : List DesubTree := d400 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS1Tbl st_2236 (A0.setS 2 1) 0 F 0 d396_l0 = true := checkDesubChildren_cons_of d400_ok d396_l1_ok
private def d396 : DesubTree := BP 0 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 1) d396 = true := checkDesubTree_branchP_of rfl d396_l0_ok
private def d391_l1 : List DesubTree := d396 :: d391_l2
private theorem d391_l1_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 1 d391_l1 = true := checkDesubChildren_cons_of d396_ok d391_l2_ok
private def d401 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])])
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2236 (A0.setS 2 0) d401 = true := rfl
private def d391_l0 : List DesubTree := d401 :: d391_l1
private theorem d391_l0_ok : checkDesubChildren certSigmaS1Tbl st_2236 A0 2 T 0 d391_l0 = true := checkDesubChildren_cons_of d401_ok d391_l1_ok
private def d391 : DesubTree := BS 2 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2236 A0 d391 = true := checkDesubTree_branchS_of rfl d391_l0_ok
private theorem st_2236_ok : ∃ st mv, certSigmaS1Tbl.get 2236 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2236) (mv := MD d391) rfl (checkSigmaMove_desub_of rfl d391_ok)

private def st_2237 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d402_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS1Tbl st_2237 A0 0 T 0 d402_tl = true := rfl
private def d402 : DesubTree := BS 0 d402_tl
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2237 A0 d402 = true := checkDesubTree_branchS_of rfl d402_tl_ok
private theorem st_2237_ok : ∃ st mv, certSigmaS1Tbl.get 2237 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2237) (mv := MD d402) rfl (checkSigmaMove_desub_of rfl d402_ok)

private def st_2238 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d403_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d403_tl_ok : checkDesubChildren certSigmaS1Tbl st_2238 A0 0 T 0 d403_tl = true := rfl
private def d403 : DesubTree := BS 0 d403_tl
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2238 A0 d403 = true := checkDesubTree_branchS_of rfl d403_tl_ok
private theorem st_2238_ok : ∃ st mv, certSigmaS1Tbl.get 2238 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2238) (mv := MD d403) rfl (checkSigmaMove_desub_of rfl d403_ok)

private def st_2239 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d404_tl : List DesubTree := [(DL 0)]
private theorem d404_tl_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 10 d404_tl = true := rfl
private def d405_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d405_tl_ok : checkDesubChildren certSigmaS1Tbl st_2239 (A0.setS 0 9) 2 F 4 d405_tl = true := rfl
private def d406_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d406_tl_ok : checkDesubChildren certSigmaS1Tbl st_2239 ((A0.setS 0 9).setP 2 3) 1 T 0 d406_tl = true := rfl
private def d406 : DesubTree := BS 1 d406_tl
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2239 ((A0.setS 0 9).setP 2 3) d406 = true := checkDesubTree_branchS_of rfl d406_tl_ok
private def d405_l3 : List DesubTree := d406 :: d405_tl
private theorem d405_l3_ok : checkDesubChildren certSigmaS1Tbl st_2239 (A0.setS 0 9) 2 F 3 d405_l3 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d407 : DesubTree := (DG 3 1)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2239 ((A0.setS 0 9).setP 2 2) d407 = true := rfl
private def d405_l2 : List DesubTree := d407 :: d405_l3
private theorem d405_l2_ok : checkDesubChildren certSigmaS1Tbl st_2239 (A0.setS 0 9) 2 F 2 d405_l2 = true := checkDesubChildren_cons_of d407_ok d405_l3_ok
private def d408 : DesubTree := (DG 3 1)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2239 ((A0.setS 0 9).setP 2 1) d408 = true := rfl
private def d405_l1 : List DesubTree := d408 :: d405_l2
private theorem d405_l1_ok : checkDesubChildren certSigmaS1Tbl st_2239 (A0.setS 0 9) 2 F 1 d405_l1 = true := checkDesubChildren_cons_of d408_ok d405_l2_ok
private def d409 : DesubTree := (DG 3 1)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2239 ((A0.setS 0 9).setP 2 0) d409 = true := rfl
private def d405_l0 : List DesubTree := d409 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS1Tbl st_2239 (A0.setS 0 9) 2 F 0 d405_l0 = true := checkDesubChildren_cons_of d409_ok d405_l1_ok
private def d405 : DesubTree := BP 2 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 9) d405 = true := checkDesubTree_branchP_of rfl d405_l0_ok
private def d404_l9 : List DesubTree := d405 :: d404_tl
private theorem d404_l9_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 9 d404_l9 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d410 : DesubTree := (DL 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 8) d410 = true := rfl
private def d404_l8 : List DesubTree := d410 :: d404_l9
private theorem d404_l8_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 8 d404_l8 = true := checkDesubChildren_cons_of d410_ok d404_l9_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 7) d411 = true := rfl
private def d404_l7 : List DesubTree := d411 :: d404_l8
private theorem d404_l7_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 7 d404_l7 = true := checkDesubChildren_cons_of d411_ok d404_l8_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 6) d412 = true := rfl
private def d404_l6 : List DesubTree := d412 :: d404_l7
private theorem d404_l6_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 6 d404_l6 = true := checkDesubChildren_cons_of d412_ok d404_l7_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 5) d413 = true := rfl
private def d404_l5 : List DesubTree := d413 :: d404_l6
private theorem d404_l5_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 5 d404_l5 = true := checkDesubChildren_cons_of d413_ok d404_l6_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 4) d414 = true := rfl
private def d404_l4 : List DesubTree := d414 :: d404_l5
private theorem d404_l4_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 4 d404_l4 = true := checkDesubChildren_cons_of d414_ok d404_l5_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 3) d415 = true := rfl
private def d404_l3 : List DesubTree := d415 :: d404_l4
private theorem d404_l3_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 3 d404_l3 = true := checkDesubChildren_cons_of d415_ok d404_l4_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 2) d416 = true := rfl
private def d404_l2 : List DesubTree := d416 :: d404_l3
private theorem d404_l2_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 2 d404_l2 = true := checkDesubChildren_cons_of d416_ok d404_l3_ok
private def d417 : DesubTree := (DL 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 1) d417 = true := rfl
private def d404_l1 : List DesubTree := d417 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 1 d404_l1 = true := checkDesubChildren_cons_of d417_ok d404_l2_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2239 (A0.setS 0 0) d418 = true := rfl
private def d404_l0 : List DesubTree := d418 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS1Tbl st_2239 A0 0 T 0 d404_l0 = true := checkDesubChildren_cons_of d418_ok d404_l1_ok
private def d404 : DesubTree := BS 0 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2239 A0 d404 = true := checkDesubTree_branchS_of rfl d404_l0_ok
private theorem st_2239_ok : ∃ st mv, certSigmaS1Tbl.get 2239 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2239) (mv := MD d404) rfl (checkSigmaMove_desub_of rfl d404_ok)

private def st_2240 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d419_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS1Tbl st_2240 A0 0 T 0 d419_tl = true := rfl
private def d419 : DesubTree := BS 0 d419_tl
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2240 A0 d419 = true := checkDesubTree_branchS_of rfl d419_tl_ok
private theorem st_2240_ok : ∃ st mv, certSigmaS1Tbl.get 2240 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2240) (mv := MD d419) rfl (checkSigmaMove_desub_of rfl d419_ok)

private def st_2241 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d420_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d420_tl_ok : checkDesubChildren certSigmaS1Tbl st_2241 A0 0 T 0 d420_tl = true := rfl
private def d420 : DesubTree := BS 0 d420_tl
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2241 A0 d420 = true := checkDesubTree_branchS_of rfl d420_tl_ok
private theorem st_2241_ok : ∃ st mv, certSigmaS1Tbl.get 2241 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2241) (mv := MD d420) rfl (checkSigmaMove_desub_of rfl d420_ok)

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2242 sl5 = true := rfl

private def st_2243 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d421_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 3),(DR 2),(BS 1 [(DL 2),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1219 0 1 0 0 [0,1,2,3,4,5,6])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0)]
private theorem d421_tl_ok : checkDesubChildren certSigmaS1Tbl st_2243 A0 0 T 0 d421_tl = true := rfl
private def d421 : DesubTree := BS 0 d421_tl
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2243 A0 d421 = true := checkDesubTree_branchS_of rfl d421_tl_ok
private theorem st_2243_ok : ∃ st mv, certSigmaS1Tbl.get 2243 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2243) (mv := MD d421) rfl (checkSigmaMove_desub_of rfl d421_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2244 sl6 = true := rfl

private def st_2245 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d422_tl : List DesubTree := [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]
private theorem d422_tl_ok : checkDesubChildren certSigmaS1Tbl st_2245 A0 2 T 2 d422_tl = true := rfl
private def d423_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d423_tl_ok : checkDesubChildren certSigmaS1Tbl st_2245 (A0.setS 2 1) 0 F 4 d423_tl = true := rfl
private def d424_tl : List DesubTree := [(DR 4),(DG 7 1),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 645 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d424_tl_ok : checkDesubChildren certSigmaS1Tbl st_2245 ((A0.setS 2 1).setP 0 3) 1 F 0 d424_tl = true := rfl
private def d424 : DesubTree := BP 1 d424_tl
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2245 ((A0.setS 2 1).setP 0 3) d424 = true := checkDesubTree_branchP_of rfl d424_tl_ok
private def d423_l3 : List DesubTree := d424 :: d423_tl
private theorem d423_l3_ok : checkDesubChildren certSigmaS1Tbl st_2245 (A0.setS 2 1) 0 F 3 d423_l3 = true := checkDesubChildren_cons_of d424_ok d423_tl_ok
private def d425 : DesubTree := (DR 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2245 ((A0.setS 2 1).setP 0 2) d425 = true := rfl
private def d423_l2 : List DesubTree := d425 :: d423_l3
private theorem d423_l2_ok : checkDesubChildren certSigmaS1Tbl st_2245 (A0.setS 2 1) 0 F 2 d423_l2 = true := checkDesubChildren_cons_of d425_ok d423_l3_ok
private def d426 : DesubTree := (DG 3 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2245 ((A0.setS 2 1).setP 0 1) d426 = true := rfl
private def d423_l1 : List DesubTree := d426 :: d423_l2
private theorem d423_l1_ok : checkDesubChildren certSigmaS1Tbl st_2245 (A0.setS 2 1) 0 F 1 d423_l1 = true := checkDesubChildren_cons_of d426_ok d423_l2_ok
private def d427 : DesubTree := (DR 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2245 ((A0.setS 2 1).setP 0 0) d427 = true := rfl
private def d423_l0 : List DesubTree := d427 :: d423_l1
private theorem d423_l0_ok : checkDesubChildren certSigmaS1Tbl st_2245 (A0.setS 2 1) 0 F 0 d423_l0 = true := checkDesubChildren_cons_of d427_ok d423_l1_ok
private def d423 : DesubTree := BP 0 d423_l0
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2245 (A0.setS 2 1) d423 = true := checkDesubTree_branchP_of rfl d423_l0_ok
private def d422_l1 : List DesubTree := d423 :: d422_tl
private theorem d422_l1_ok : checkDesubChildren certSigmaS1Tbl st_2245 A0 2 T 1 d422_l1 = true := checkDesubChildren_cons_of d423_ok d422_tl_ok
private def d428 : DesubTree := (DL 5)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2245 (A0.setS 2 0) d428 = true := rfl
private def d422_l0 : List DesubTree := d428 :: d422_l1
private theorem d422_l0_ok : checkDesubChildren certSigmaS1Tbl st_2245 A0 2 T 0 d422_l0 = true := checkDesubChildren_cons_of d428_ok d422_l1_ok
private def d422 : DesubTree := BS 2 d422_l0
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2245 A0 d422 = true := checkDesubTree_branchS_of rfl d422_l0_ok
private theorem st_2245_ok : ∃ st mv, certSigmaS1Tbl.get 2245 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2245) (mv := MD d422) rfl (checkSigmaMove_desub_of rfl d422_ok)

private def st_2246 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d429_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d429_tl_ok : checkDesubChildren certSigmaS1Tbl st_2246 A0 1 T 0 d429_tl = true := rfl
private def d429 : DesubTree := BS 1 d429_tl
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2246 A0 d429 = true := checkDesubTree_branchS_of rfl d429_tl_ok
private theorem st_2246_ok : ∃ st mv, certSigmaS1Tbl.get 2246 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2246) (mv := MD d429) rfl (checkSigmaMove_desub_of rfl d429_ok)

private def st_2247 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 3)
private def d430_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS1Tbl st_2247 A0 0 T 0 d430_tl = true := rfl
private def d430 : DesubTree := BS 0 d430_tl
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2247 A0 d430 = true := checkDesubTree_branchS_of rfl d430_tl_ok
private theorem st_2247_ok : ∃ st mv, certSigmaS1Tbl.get 2247 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2247) (mv := MD d430) rfl (checkSigmaMove_desub_of rfl d430_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2248 sl7 = true := rfl

private def st_2249 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d431_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d431_tl_ok : checkDesubChildren certSigmaS1Tbl st_2249 A0 0 T 0 d431_tl = true := rfl
private def d431 : DesubTree := BS 0 d431_tl
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2249 A0 d431 = true := checkDesubTree_branchS_of rfl d431_tl_ok
private theorem st_2249_ok : ∃ st mv, certSigmaS1Tbl.get 2249 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2249) (mv := MD d431) rfl (checkSigmaMove_desub_of rfl d431_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 2250 sl8 = true := rfl

private def st_2251 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d432_tl : List DesubTree := [(DL 3),(DL 3),(DL 3)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 8 d432_tl = true := rfl
private def d433_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 7) 0 F 3 d433_tl = true := rfl
private def d434_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 5 d434_tl = true := rfl
private def d435 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 7).setP 0 2).setS 3 4) d435 = true := rfl
private def d434_l4 : List DesubTree := d435 :: d434_tl
private theorem d434_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 4 d434_l4 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d436 : DesubTree := (DG 2 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 7).setP 0 2).setS 3 3) d436 = true := rfl
private def d434_l3 : List DesubTree := d436 :: d434_l4
private theorem d434_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 3 d434_l3 = true := checkDesubChildren_cons_of d436_ok d434_l4_ok
private def d437 : DesubTree := (DG 2 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 7).setP 0 2).setS 3 2) d437 = true := rfl
private def d434_l2 : List DesubTree := d437 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 2 d434_l2 = true := checkDesubChildren_cons_of d437_ok d434_l3_ok
private def d438 : DesubTree := (DG 2 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 7).setP 0 2).setS 3 1) d438 = true := rfl
private def d434_l1 : List DesubTree := d438 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 1 d434_l1 = true := checkDesubChildren_cons_of d438_ok d434_l2_ok
private def d439 : DesubTree := (DG 2 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 7).setP 0 2).setS 3 0) d439 = true := rfl
private def d434_l0 : List DesubTree := d439 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) 3 T 0 d434_l0 = true := checkDesubChildren_cons_of d439_ok d434_l1_ok
private def d434 : DesubTree := BS 3 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 2) d434 = true := checkDesubTree_branchS_of rfl d434_l0_ok
private def d433_l2 : List DesubTree := d434 :: d433_tl
private theorem d433_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 7) 0 F 2 d433_l2 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d440 : DesubTree := (DG 1 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 1) d440 = true := rfl
private def d433_l1 : List DesubTree := d440 :: d433_l2
private theorem d433_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 7) 0 F 1 d433_l1 = true := checkDesubChildren_cons_of d440_ok d433_l2_ok
private def d441 : DesubTree := (DG 1 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 7).setP 0 0) d441 = true := rfl
private def d433_l0 : List DesubTree := d441 :: d433_l1
private theorem d433_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 7) 0 F 0 d433_l0 = true := checkDesubChildren_cons_of d441_ok d433_l1_ok
private def d433 : DesubTree := BP 0 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 7) d433 = true := checkDesubTree_branchP_of rfl d433_l0_ok
private def d432_l7 : List DesubTree := d433 :: d432_tl
private theorem d432_l7_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 7 d432_l7 = true := checkDesubChildren_cons_of d433_ok d432_tl_ok
private def d442_tl : List DesubTree := [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d442_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 6) 0 F 4 d442_tl = true := rfl
private def d443 : DesubTree := (DG 1 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 6).setP 0 3) d443 = true := rfl
private def d442_l3 : List DesubTree := d443 :: d442_tl
private theorem d442_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 6) 0 F 3 d442_l3 = true := checkDesubChildren_cons_of d443_ok d442_tl_ok
private def d444 : DesubTree := (DG 1 0)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 6).setP 0 2) d444 = true := rfl
private def d442_l2 : List DesubTree := d444 :: d442_l3
private theorem d442_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 6) 0 F 2 d442_l2 = true := checkDesubChildren_cons_of d444_ok d442_l3_ok
private def d445 : DesubTree := (DG 1 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 6).setP 0 1) d445 = true := rfl
private def d442_l1 : List DesubTree := d445 :: d442_l2
private theorem d442_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 6) 0 F 1 d442_l1 = true := checkDesubChildren_cons_of d445_ok d442_l2_ok
private def d446 : DesubTree := (DG 1 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 6).setP 0 0) d446 = true := rfl
private def d442_l0 : List DesubTree := d446 :: d442_l1
private theorem d442_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 6) 0 F 0 d442_l0 = true := checkDesubChildren_cons_of d446_ok d442_l1_ok
private def d442 : DesubTree := BP 0 d442_l0
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 6) d442 = true := checkDesubTree_branchP_of rfl d442_l0_ok
private def d432_l6 : List DesubTree := d442 :: d432_l7
private theorem d432_l6_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 6 d432_l6 = true := checkDesubChildren_cons_of d442_ok d432_l7_ok
private def d447 : DesubTree := (DL 3)
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 5) d447 = true := rfl
private def d432_l5 : List DesubTree := d447 :: d432_l6
private theorem d432_l5_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 5 d432_l5 = true := checkDesubChildren_cons_of d447_ok d432_l6_ok
private def d448_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d448_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 4) 0 F 3 d448_tl = true := rfl
private def d449_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d449_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 5 d449_tl = true := rfl
private def d450 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 4).setP 0 2).setS 3 4) d450 = true := rfl
private def d449_l4 : List DesubTree := d450 :: d449_tl
private theorem d449_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 4 d449_l4 = true := checkDesubChildren_cons_of d450_ok d449_tl_ok
private def d451 : DesubTree := (DG 2 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 4).setP 0 2).setS 3 3) d451 = true := rfl
private def d449_l3 : List DesubTree := d451 :: d449_l4
private theorem d449_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 3 d449_l3 = true := checkDesubChildren_cons_of d451_ok d449_l4_ok
private def d452 : DesubTree := (DG 2 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 4).setP 0 2).setS 3 2) d452 = true := rfl
private def d449_l2 : List DesubTree := d452 :: d449_l3
private theorem d449_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 2 d449_l2 = true := checkDesubChildren_cons_of d452_ok d449_l3_ok
private def d453 : DesubTree := (DG 2 0)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 4).setP 0 2).setS 3 1) d453 = true := rfl
private def d449_l1 : List DesubTree := d453 :: d449_l2
private theorem d449_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 1 d449_l1 = true := checkDesubChildren_cons_of d453_ok d449_l2_ok
private def d454 : DesubTree := (DG 2 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 4).setP 0 2).setS 3 0) d454 = true := rfl
private def d449_l0 : List DesubTree := d454 :: d449_l1
private theorem d449_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) 3 T 0 d449_l0 = true := checkDesubChildren_cons_of d454_ok d449_l1_ok
private def d449 : DesubTree := BS 3 d449_l0
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 2) d449 = true := checkDesubTree_branchS_of rfl d449_l0_ok
private def d448_l2 : List DesubTree := d449 :: d448_tl
private theorem d448_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 4) 0 F 2 d448_l2 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d455 : DesubTree := (DG 1 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 1) d455 = true := rfl
private def d448_l1 : List DesubTree := d455 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 4) 0 F 1 d448_l1 = true := checkDesubChildren_cons_of d455_ok d448_l2_ok
private def d456 : DesubTree := (DG 1 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 4).setP 0 0) d456 = true := rfl
private def d448_l0 : List DesubTree := d456 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 4) 0 F 0 d448_l0 = true := checkDesubChildren_cons_of d456_ok d448_l1_ok
private def d448 : DesubTree := BP 0 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 4) d448 = true := checkDesubTree_branchP_of rfl d448_l0_ok
private def d432_l4 : List DesubTree := d448 :: d432_l5
private theorem d432_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 4 d432_l4 = true := checkDesubChildren_cons_of d448_ok d432_l5_ok
private def d457 : DesubTree := (DL 3)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 3) d457 = true := rfl
private def d432_l3 : List DesubTree := d457 :: d432_l4
private theorem d432_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 3 d432_l3 = true := checkDesubChildren_cons_of d457_ok d432_l4_ok
private def d458 : DesubTree := (DL 3)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 2) d458 = true := rfl
private def d432_l2 : List DesubTree := d458 :: d432_l3
private theorem d432_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 2 d432_l2 = true := checkDesubChildren_cons_of d458_ok d432_l3_ok
private def d459_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d459_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 1) 0 F 4 d459_tl = true := rfl
private def d460_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 3) 3 T 2 d460_tl = true := rfl
private def d461_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d461_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 4 d461_tl = true := rfl
private def d462_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DN (SW 602 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 3) 2 F 0 d462_tl = true := rfl
private def d462 : DesubTree := BP 2 d462_tl
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 3) d462 = true := checkDesubTree_branchP_of rfl d462_tl_ok
private def d461_l3 : List DesubTree := d462 :: d461_tl
private theorem d461_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 3 d461_l3 = true := checkDesubChildren_cons_of d462_ok d461_tl_ok
private def d463 : DesubTree := (DG 4 1)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 2) d463 = true := rfl
private def d461_l2 : List DesubTree := d463 :: d461_l3
private theorem d461_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 2 d461_l2 = true := checkDesubChildren_cons_of d463_ok d461_l3_ok
private def d464 : DesubTree := (DG 4 1)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 1) d464 = true := rfl
private def d461_l1 : List DesubTree := d464 :: d461_l2
private theorem d461_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 1 d461_l1 = true := checkDesubChildren_cons_of d464_ok d461_l2_ok
private def d465 : DesubTree := (DG 4 1)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 0) d465 = true := rfl
private def d461_l0 : List DesubTree := d465 :: d461_l1
private theorem d461_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 0 d461_l0 = true := checkDesubChildren_cons_of d465_ok d461_l1_ok
private def d461 : DesubTree := BP 1 d461_l0
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 1) d461 = true := checkDesubTree_branchP_of rfl d461_l0_ok
private def d460_l1 : List DesubTree := d461 :: d460_tl
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 3) 3 T 1 d460_l1 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d466 : DesubTree := (DG 2 0)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 1).setP 0 3).setS 3 0) d466 = true := rfl
private def d460_l0 : List DesubTree := d466 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 3) 3 T 0 d460_l0 = true := checkDesubChildren_cons_of d466_ok d460_l1_ok
private def d460 : DesubTree := BS 3 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 3) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d459_l3 : List DesubTree := d460 :: d459_tl
private theorem d459_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 1) 0 F 3 d459_l3 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d467 : DesubTree := (DG 1 0)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 2) d467 = true := rfl
private def d459_l2 : List DesubTree := d467 :: d459_l3
private theorem d459_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 1) 0 F 2 d459_l2 = true := checkDesubChildren_cons_of d467_ok d459_l3_ok
private def d468 : DesubTree := (DG 1 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 1) d468 = true := rfl
private def d459_l1 : List DesubTree := d468 :: d459_l2
private theorem d459_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 1) 0 F 1 d459_l1 = true := checkDesubChildren_cons_of d468_ok d459_l2_ok
private def d469 : DesubTree := (DG 1 0)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 1).setP 0 0) d469 = true := rfl
private def d459_l0 : List DesubTree := d469 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 1) 0 F 0 d459_l0 = true := checkDesubChildren_cons_of d469_ok d459_l1_ok
private def d459 : DesubTree := BP 0 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 1) d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private def d432_l1 : List DesubTree := d459 :: d432_l2
private theorem d432_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 1 d432_l1 = true := checkDesubChildren_cons_of d459_ok d432_l2_ok
private def d470_tl : List DesubTree := []
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 9 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d471_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 8) 3 T 1 d471_tl = true := rfl
private def d472_tl : List DesubTree := [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])]
private theorem d472_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 6 d472_tl = true := rfl
private def d473 : DesubTree := (BP 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 5) d473 = true := rfl
private def d472_l5 : List DesubTree := d473 :: d472_tl
private theorem d472_l5_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 5 d472_l5 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d474 : DesubTree := (DG 4 1)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 4) d474 = true := rfl
private def d472_l4 : List DesubTree := d474 :: d472_l5
private theorem d472_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 4 d472_l4 = true := checkDesubChildren_cons_of d474_ok d472_l5_ok
private def d475 : DesubTree := (DG 4 1)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 3) d475 = true := rfl
private def d472_l3 : List DesubTree := d475 :: d472_l4
private theorem d472_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 3 d472_l3 = true := checkDesubChildren_cons_of d475_ok d472_l4_ok
private def d476 : DesubTree := (DG 4 1)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 2) d476 = true := rfl
private def d472_l2 : List DesubTree := d476 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 2 d472_l2 = true := checkDesubChildren_cons_of d476_ok d472_l3_ok
private def d477 : DesubTree := (DG 4 1)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 1) d477 = true := rfl
private def d472_l1 : List DesubTree := d477 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 1 d472_l1 = true := checkDesubChildren_cons_of d477_ok d472_l2_ok
private def d478 : DesubTree := (DG 4 1)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 8).setS 3 0).setP 1 0) d478 = true := rfl
private def d472_l0 : List DesubTree := d478 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) 1 F 0 d472_l0 = true := checkDesubChildren_cons_of d478_ok d472_l1_ok
private def d472 : DesubTree := BP 1 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 8).setS 3 0) d472 = true := checkDesubTree_branchP_of rfl d472_l0_ok
private def d471_l0 : List DesubTree := d472 :: d471_tl
private theorem d471_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 8) 3 T 0 d471_l0 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d471 : DesubTree := BS 3 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 8) d471 = true := checkDesubTree_branchS_of rfl d471_l0_ok
private def d470_l8 : List DesubTree := d471 :: d470_tl
private theorem d470_l8_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 8 d470_l8 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d479 : DesubTree := (DG 1 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 7) d479 = true := rfl
private def d470_l7 : List DesubTree := d479 :: d470_l8
private theorem d470_l7_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 7 d470_l7 = true := checkDesubChildren_cons_of d479_ok d470_l8_ok
private def d480 : DesubTree := (DG 1 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 6) d480 = true := rfl
private def d470_l6 : List DesubTree := d480 :: d470_l7
private theorem d470_l6_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 6 d470_l6 = true := checkDesubChildren_cons_of d480_ok d470_l7_ok
private def d481_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 5) 3 T 1 d481_tl = true := rfl
private def d482_tl : List DesubTree := [(DG 4 1),(DG 4 1),(BP 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 6 d482_tl = true := rfl
private def d483 : DesubTree := (BP 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 5) d483 = true := rfl
private def d482_l5 : List DesubTree := d483 :: d482_tl
private theorem d482_l5_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 5 d482_l5 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d484 : DesubTree := (DG 4 1)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 4) d484 = true := rfl
private def d482_l4 : List DesubTree := d484 :: d482_l5
private theorem d482_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 4 d482_l4 = true := checkDesubChildren_cons_of d484_ok d482_l5_ok
private def d485 : DesubTree := (DG 4 1)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 3) d485 = true := rfl
private def d482_l3 : List DesubTree := d485 :: d482_l4
private theorem d482_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 3 d482_l3 = true := checkDesubChildren_cons_of d485_ok d482_l4_ok
private def d486 : DesubTree := (DG 4 1)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 2) d486 = true := rfl
private def d482_l2 : List DesubTree := d486 :: d482_l3
private theorem d482_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 2 d482_l2 = true := checkDesubChildren_cons_of d486_ok d482_l3_ok
private def d487 : DesubTree := (DG 4 1)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 1) d487 = true := rfl
private def d482_l1 : List DesubTree := d487 :: d482_l2
private theorem d482_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 1 d482_l1 = true := checkDesubChildren_cons_of d487_ok d482_l2_ok
private def d488 : DesubTree := (DG 4 1)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2251 ((((A0.setS 2 0).setP 0 5).setS 3 0).setP 1 0) d488 = true := rfl
private def d482_l0 : List DesubTree := d488 :: d482_l1
private theorem d482_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) 1 F 0 d482_l0 = true := checkDesubChildren_cons_of d488_ok d482_l1_ok
private def d482 : DesubTree := BP 1 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2251 (((A0.setS 2 0).setP 0 5).setS 3 0) d482 = true := checkDesubTree_branchP_of rfl d482_l0_ok
private def d481_l0 : List DesubTree := d482 :: d481_tl
private theorem d481_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 5) 3 T 0 d481_l0 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d481 : DesubTree := BS 3 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 5) d481 = true := checkDesubTree_branchS_of rfl d481_l0_ok
private def d470_l5 : List DesubTree := d481 :: d470_l6
private theorem d470_l5_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 5 d470_l5 = true := checkDesubChildren_cons_of d481_ok d470_l6_ok
private def d489 : DesubTree := (DG 1 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 4) d489 = true := rfl
private def d470_l4 : List DesubTree := d489 :: d470_l5
private theorem d470_l4_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 4 d470_l4 = true := checkDesubChildren_cons_of d489_ok d470_l5_ok
private def d490 : DesubTree := (DG 1 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 3) d490 = true := rfl
private def d470_l3 : List DesubTree := d490 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 3 d470_l3 = true := checkDesubChildren_cons_of d490_ok d470_l4_ok
private def d491 : DesubTree := (DG 1 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 2) d491 = true := rfl
private def d470_l2 : List DesubTree := d491 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 2 d470_l2 = true := checkDesubChildren_cons_of d491_ok d470_l3_ok
private def d492 : DesubTree := (DG 1 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 1) d492 = true := rfl
private def d470_l1 : List DesubTree := d492 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 1 d470_l1 = true := checkDesubChildren_cons_of d492_ok d470_l2_ok
private def d493 : DesubTree := (DG 1 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2251 ((A0.setS 2 0).setP 0 0) d493 = true := rfl
private def d470_l0 : List DesubTree := d493 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 (A0.setS 2 0) 0 F 0 d470_l0 = true := checkDesubChildren_cons_of d493_ok d470_l1_ok
private def d470 : DesubTree := BP 0 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2251 (A0.setS 2 0) d470 = true := checkDesubTree_branchP_of rfl d470_l0_ok
private def d432_l0 : List DesubTree := d470 :: d432_l1
private theorem d432_l0_ok : checkDesubChildren certSigmaS1Tbl st_2251 A0 2 T 0 d432_l0 = true := checkDesubChildren_cons_of d470_ok d432_l1_ok
private def d432 : DesubTree := BS 2 d432_l0
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2251 A0 d432 = true := checkDesubTree_branchS_of rfl d432_l0_ok
private theorem st_2251_ok : ∃ st mv, certSigmaS1Tbl.get 2251 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2251) (mv := MD d432) rfl (checkSigmaMove_desub_of rfl d432_ok)

private def st_2252 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d494_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 7 d494_tl = true := rfl
private def d495 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 6) d495 = true := rfl
private def d494_l6 : List DesubTree := d495 :: d494_tl
private theorem d494_l6_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 6 d494_l6 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DL 3)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 5) d496 = true := rfl
private def d494_l5 : List DesubTree := d496 :: d494_l6
private theorem d494_l5_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 5 d494_l5 = true := checkDesubChildren_cons_of d496_ok d494_l6_ok
private def d497 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 4) d497 = true := rfl
private def d494_l4 : List DesubTree := d497 :: d494_l5
private theorem d494_l4_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 4 d494_l4 = true := checkDesubChildren_cons_of d497_ok d494_l5_ok
private def d498 : DesubTree := (DL 3)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 3) d498 = true := rfl
private def d494_l3 : List DesubTree := d498 :: d494_l4
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 3 d494_l3 = true := checkDesubChildren_cons_of d498_ok d494_l4_ok
private def d499 : DesubTree := (DL 3)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 2) d499 = true := rfl
private def d494_l2 : List DesubTree := d499 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 2 d494_l2 = true := checkDesubChildren_cons_of d499_ok d494_l3_ok
private def d500_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 1) 0 F 4 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl st_2252 ((A0.setS 1 1).setP 0 3) 2 T 0 d501_tl = true := rfl
private def d501 : DesubTree := BS 2 d501_tl
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 1).setP 0 3) d501 = true := checkDesubTree_branchS_of rfl d501_tl_ok
private def d500_l3 : List DesubTree := d501 :: d500_tl
private theorem d500_l3_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 1) 0 F 3 d500_l3 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DG 1 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 1).setP 0 2) d502 = true := rfl
private def d500_l2 : List DesubTree := d502 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 1) 0 F 2 d500_l2 = true := checkDesubChildren_cons_of d502_ok d500_l3_ok
private def d503 : DesubTree := (DG 1 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 1).setP 0 1) d503 = true := rfl
private def d500_l1 : List DesubTree := d503 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 1) 0 F 1 d500_l1 = true := checkDesubChildren_cons_of d503_ok d500_l2_ok
private def d504 : DesubTree := (DG 1 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 1).setP 0 0) d504 = true := rfl
private def d500_l0 : List DesubTree := d504 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 1) 0 F 0 d500_l0 = true := checkDesubChildren_cons_of d504_ok d500_l1_ok
private def d500 : DesubTree := BP 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 1) d500 = true := checkDesubTree_branchP_of rfl d500_l0_ok
private def d494_l1 : List DesubTree := d500 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 1 d494_l1 = true := checkDesubChildren_cons_of d500_ok d494_l2_ok
private def d505_tl : List DesubTree := [(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d505_tl_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 0) 0 F 4 d505_tl = true := rfl
private def d506 : DesubTree := (DG 1 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 0).setP 0 3) d506 = true := rfl
private def d505_l3 : List DesubTree := d506 :: d505_tl
private theorem d505_l3_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 0) 0 F 3 d505_l3 = true := checkDesubChildren_cons_of d506_ok d505_tl_ok
private def d507 : DesubTree := (DG 1 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 0).setP 0 2) d507 = true := rfl
private def d505_l2 : List DesubTree := d507 :: d505_l3
private theorem d505_l2_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 0) 0 F 2 d505_l2 = true := checkDesubChildren_cons_of d507_ok d505_l3_ok
private def d508 : DesubTree := (DG 1 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 0).setP 0 1) d508 = true := rfl
private def d505_l1 : List DesubTree := d508 :: d505_l2
private theorem d505_l1_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 0) 0 F 1 d505_l1 = true := checkDesubChildren_cons_of d508_ok d505_l2_ok
private def d509 : DesubTree := (DG 1 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2252 ((A0.setS 1 0).setP 0 0) d509 = true := rfl
private def d505_l0 : List DesubTree := d509 :: d505_l1
private theorem d505_l0_ok : checkDesubChildren certSigmaS1Tbl st_2252 (A0.setS 1 0) 0 F 0 d505_l0 = true := checkDesubChildren_cons_of d509_ok d505_l1_ok
private def d505 : DesubTree := BP 0 d505_l0
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2252 (A0.setS 1 0) d505 = true := checkDesubTree_branchP_of rfl d505_l0_ok
private def d494_l0 : List DesubTree := d505 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl st_2252 A0 1 T 0 d494_l0 = true := checkDesubChildren_cons_of d505_ok d494_l1_ok
private def d494 : DesubTree := BS 1 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2252 A0 d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private theorem st_2252_ok : ∃ st mv, certSigmaS1Tbl.get 2252 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2252) (mv := MD d494) rfl (checkSigmaMove_desub_of rfl d494_ok)

private def st_2253 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d510_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d510_tl_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 7 d510_tl = true := rfl
private def d511 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 6) d511 = true := rfl
private def d510_l6 : List DesubTree := d511 :: d510_tl
private theorem d510_l6_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 6 d510_l6 = true := checkDesubChildren_cons_of d511_ok d510_tl_ok
private def d512 : DesubTree := (DL 3)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 5) d512 = true := rfl
private def d510_l5 : List DesubTree := d512 :: d510_l6
private theorem d510_l5_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 5 d510_l5 = true := checkDesubChildren_cons_of d512_ok d510_l6_ok
private def d513 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 4) d513 = true := rfl
private def d510_l4 : List DesubTree := d513 :: d510_l5
private theorem d510_l4_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 4 d510_l4 = true := checkDesubChildren_cons_of d513_ok d510_l5_ok
private def d514 : DesubTree := (DL 3)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 3) d514 = true := rfl
private def d510_l3 : List DesubTree := d514 :: d510_l4
private theorem d510_l3_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 3 d510_l3 = true := checkDesubChildren_cons_of d514_ok d510_l4_ok
private def d515 : DesubTree := (DL 3)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 2) d515 = true := rfl
private def d510_l2 : List DesubTree := d515 :: d510_l3
private theorem d510_l2_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 2 d510_l2 = true := checkDesubChildren_cons_of d515_ok d510_l3_ok
private def d516_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 1) 0 F 4 d516_tl = true := rfl
private def d517_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS1Tbl st_2253 ((A0.setS 1 1).setP 0 3) 2 T 0 d517_tl = true := rfl
private def d517 : DesubTree := BS 2 d517_tl
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 1).setP 0 3) d517 = true := checkDesubTree_branchS_of rfl d517_tl_ok
private def d516_l3 : List DesubTree := d517 :: d516_tl
private theorem d516_l3_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 1) 0 F 3 d516_l3 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (DG 1 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 1).setP 0 2) d518 = true := rfl
private def d516_l2 : List DesubTree := d518 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 1) 0 F 2 d516_l2 = true := checkDesubChildren_cons_of d518_ok d516_l3_ok
private def d519 : DesubTree := (DG 1 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 1).setP 0 1) d519 = true := rfl
private def d516_l1 : List DesubTree := d519 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 1) 0 F 1 d516_l1 = true := checkDesubChildren_cons_of d519_ok d516_l2_ok
private def d520 : DesubTree := (DG 1 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 1).setP 0 0) d520 = true := rfl
private def d516_l0 : List DesubTree := d520 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 1) 0 F 0 d516_l0 = true := checkDesubChildren_cons_of d520_ok d516_l1_ok
private def d516 : DesubTree := BP 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 1) d516 = true := checkDesubTree_branchP_of rfl d516_l0_ok
private def d510_l1 : List DesubTree := d516 :: d510_l2
private theorem d510_l1_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 1 d510_l1 = true := checkDesubChildren_cons_of d516_ok d510_l2_ok
private def d521_tl : List DesubTree := [(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d521_tl_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 0) 0 F 4 d521_tl = true := rfl
private def d522 : DesubTree := (DG 1 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 0).setP 0 3) d522 = true := rfl
private def d521_l3 : List DesubTree := d522 :: d521_tl
private theorem d521_l3_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 0) 0 F 3 d521_l3 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DG 1 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 0).setP 0 2) d523 = true := rfl
private def d521_l2 : List DesubTree := d523 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 0) 0 F 2 d521_l2 = true := checkDesubChildren_cons_of d523_ok d521_l3_ok
private def d524 : DesubTree := (DG 1 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 0).setP 0 1) d524 = true := rfl
private def d521_l1 : List DesubTree := d524 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 0) 0 F 1 d521_l1 = true := checkDesubChildren_cons_of d524_ok d521_l2_ok
private def d525 : DesubTree := (DG 1 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2253 ((A0.setS 1 0).setP 0 0) d525 = true := rfl
private def d521_l0 : List DesubTree := d525 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS1Tbl st_2253 (A0.setS 1 0) 0 F 0 d521_l0 = true := checkDesubChildren_cons_of d525_ok d521_l1_ok
private def d521 : DesubTree := BP 0 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2253 (A0.setS 1 0) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d510_l0 : List DesubTree := d521 :: d510_l1
private theorem d510_l0_ok : checkDesubChildren certSigmaS1Tbl st_2253 A0 1 T 0 d510_l0 = true := checkDesubChildren_cons_of d521_ok d510_l1_ok
private def d510 : DesubTree := BS 1 d510_l0
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2253 A0 d510 = true := checkDesubTree_branchS_of rfl d510_l0_ok
private theorem st_2253_ok : ∃ st mv, certSigmaS1Tbl.get 2253 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2253) (mv := MD d510) rfl (checkSigmaMove_desub_of rfl d510_ok)

private def st_2254 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d526_tl : List DesubTree := [(DL 0)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 10 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS1Tbl st_2254 (A0.setS 0 9) 1 F 4 d527_tl = true := rfl
private def d528_tl : List DesubTree := [(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 2679 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d528_tl_ok : checkDesubChildren certSigmaS1Tbl st_2254 ((A0.setS 0 9).setP 1 3) 2 T 0 d528_tl = true := rfl
private def d528 : DesubTree := BS 2 d528_tl
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2254 ((A0.setS 0 9).setP 1 3) d528 = true := checkDesubTree_branchS_of rfl d528_tl_ok
private def d527_l3 : List DesubTree := d528 :: d527_tl
private theorem d527_l3_ok : checkDesubChildren certSigmaS1Tbl st_2254 (A0.setS 0 9) 1 F 3 d527_l3 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DR 1)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2254 ((A0.setS 0 9).setP 1 2) d529 = true := rfl
private def d527_l2 : List DesubTree := d529 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS1Tbl st_2254 (A0.setS 0 9) 1 F 2 d527_l2 = true := checkDesubChildren_cons_of d529_ok d527_l3_ok
private def d530 : DesubTree := (DR 1)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2254 ((A0.setS 0 9).setP 1 1) d530 = true := rfl
private def d527_l1 : List DesubTree := d530 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS1Tbl st_2254 (A0.setS 0 9) 1 F 1 d527_l1 = true := checkDesubChildren_cons_of d530_ok d527_l2_ok
private def d531 : DesubTree := (DR 1)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2254 ((A0.setS 0 9).setP 1 0) d531 = true := rfl
private def d527_l0 : List DesubTree := d531 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS1Tbl st_2254 (A0.setS 0 9) 1 F 0 d527_l0 = true := checkDesubChildren_cons_of d531_ok d527_l1_ok
private def d527 : DesubTree := BP 1 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 9) d527 = true := checkDesubTree_branchP_of rfl d527_l0_ok
private def d526_l9 : List DesubTree := d527 :: d526_tl
private theorem d526_l9_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 9 d526_l9 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d532 : DesubTree := (DL 0)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 8) d532 = true := rfl
private def d526_l8 : List DesubTree := d532 :: d526_l9
private theorem d526_l8_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 8 d526_l8 = true := checkDesubChildren_cons_of d532_ok d526_l9_ok
private def d533 : DesubTree := (DL 0)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 7) d533 = true := rfl
private def d526_l7 : List DesubTree := d533 :: d526_l8
private theorem d526_l7_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 7 d526_l7 = true := checkDesubChildren_cons_of d533_ok d526_l8_ok
private def d534 : DesubTree := (DL 0)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 6) d534 = true := rfl
private def d526_l6 : List DesubTree := d534 :: d526_l7
private theorem d526_l6_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 6 d526_l6 = true := checkDesubChildren_cons_of d534_ok d526_l7_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 5) d535 = true := rfl
private def d526_l5 : List DesubTree := d535 :: d526_l6
private theorem d526_l5_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 5 d526_l5 = true := checkDesubChildren_cons_of d535_ok d526_l6_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 4) d536 = true := rfl
private def d526_l4 : List DesubTree := d536 :: d526_l5
private theorem d526_l4_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 4 d526_l4 = true := checkDesubChildren_cons_of d536_ok d526_l5_ok
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 3) d537 = true := rfl
private def d526_l3 : List DesubTree := d537 :: d526_l4
private theorem d526_l3_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 3 d526_l3 = true := checkDesubChildren_cons_of d537_ok d526_l4_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 2) d538 = true := rfl
private def d526_l2 : List DesubTree := d538 :: d526_l3
private theorem d526_l2_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 2 d526_l2 = true := checkDesubChildren_cons_of d538_ok d526_l3_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 1) d539 = true := rfl
private def d526_l1 : List DesubTree := d539 :: d526_l2
private theorem d526_l1_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 1 d526_l1 = true := checkDesubChildren_cons_of d539_ok d526_l2_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2254 (A0.setS 0 0) d540 = true := rfl
private def d526_l0 : List DesubTree := d540 :: d526_l1
private theorem d526_l0_ok : checkDesubChildren certSigmaS1Tbl st_2254 A0 0 T 0 d526_l0 = true := checkDesubChildren_cons_of d540_ok d526_l1_ok
private def d526 : DesubTree := BS 0 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2254 A0 d526 = true := checkDesubTree_branchS_of rfl d526_l0_ok
private theorem st_2254_ok : ∃ st mv, certSigmaS1Tbl.get 2254 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2254) (mv := MD d526) rfl (checkSigmaMove_desub_of rfl d526_ok)

private def st_2255 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d541_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d541_tl_ok : checkDesubChildren certSigmaS1Tbl st_2255 A0 0 T 0 d541_tl = true := rfl
private def d541 : DesubTree := BS 0 d541_tl
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2255 A0 d541 = true := checkDesubTree_branchS_of rfl d541_tl_ok
private theorem st_2255_ok : ∃ st mv, certSigmaS1Tbl.get 2255 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2255) (mv := MD d541) rfl (checkSigmaMove_desub_of rfl d541_ok)

private def st_2256 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d542_tl : List DesubTree := [(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS1Tbl st_2256 A0 1 T 2 d542_tl = true := rfl
private def d543_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d543_tl_ok : checkDesubChildren certSigmaS1Tbl st_2256 (A0.setS 1 1) 2 F 4 d543_tl = true := rfl
private def d544_tl : List DesubTree := [(DL 5),(BP 1 [(DR 1),(DG 3 0),(DR 1),(BP 0 [(DR 0),(DG 2 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DN (SW 647 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 1),(DR 1),(DR 1),(DR 1),(DR 1)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS1Tbl st_2256 ((A0.setS 1 1).setP 2 3) 2 T 0 d544_tl = true := rfl
private def d544 : DesubTree := BS 2 d544_tl
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2256 ((A0.setS 1 1).setP 2 3) d544 = true := checkDesubTree_branchS_of rfl d544_tl_ok
private def d543_l3 : List DesubTree := d544 :: d543_tl
private theorem d543_l3_ok : checkDesubChildren certSigmaS1Tbl st_2256 (A0.setS 1 1) 2 F 3 d543_l3 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d545 : DesubTree := (DG 4 1)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2256 ((A0.setS 1 1).setP 2 2) d545 = true := rfl
private def d543_l2 : List DesubTree := d545 :: d543_l3
private theorem d543_l2_ok : checkDesubChildren certSigmaS1Tbl st_2256 (A0.setS 1 1) 2 F 2 d543_l2 = true := checkDesubChildren_cons_of d545_ok d543_l3_ok
private def d546 : DesubTree := (DG 4 1)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2256 ((A0.setS 1 1).setP 2 1) d546 = true := rfl
private def d543_l1 : List DesubTree := d546 :: d543_l2
private theorem d543_l1_ok : checkDesubChildren certSigmaS1Tbl st_2256 (A0.setS 1 1) 2 F 1 d543_l1 = true := checkDesubChildren_cons_of d546_ok d543_l2_ok
private def d547 : DesubTree := (DG 4 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2256 ((A0.setS 1 1).setP 2 0) d547 = true := rfl
private def d543_l0 : List DesubTree := d547 :: d543_l1
private theorem d543_l0_ok : checkDesubChildren certSigmaS1Tbl st_2256 (A0.setS 1 1) 2 F 0 d543_l0 = true := checkDesubChildren_cons_of d547_ok d543_l1_ok
private def d543 : DesubTree := BP 2 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2256 (A0.setS 1 1) d543 = true := checkDesubTree_branchP_of rfl d543_l0_ok
private def d542_l1 : List DesubTree := d543 :: d542_tl
private theorem d542_l1_ok : checkDesubChildren certSigmaS1Tbl st_2256 A0 1 T 1 d542_l1 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d548 : DesubTree := (DL 1)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2256 (A0.setS 1 0) d548 = true := rfl
private def d542_l0 : List DesubTree := d548 :: d542_l1
private theorem d542_l0_ok : checkDesubChildren certSigmaS1Tbl st_2256 A0 1 T 0 d542_l0 = true := checkDesubChildren_cons_of d548_ok d542_l1_ok
private def d542 : DesubTree := BS 1 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2256 A0 d542 = true := checkDesubTree_branchS_of rfl d542_l0_ok
private theorem st_2256_ok : ∃ st mv, certSigmaS1Tbl.get 2256 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2256) (mv := MD d542) rfl (checkSigmaMove_desub_of rfl d542_ok)

private def st_2257 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d549_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d549_tl_ok : checkDesubChildren certSigmaS1Tbl st_2257 A0 0 T 0 d549_tl = true := rfl
private def d549 : DesubTree := BS 0 d549_tl
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2257 A0 d549 = true := checkDesubTree_branchS_of rfl d549_tl_ok
private theorem st_2257_ok : ∃ st mv, certSigmaS1Tbl.get 2257 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2257) (mv := MD d549) rfl (checkSigmaMove_desub_of rfl d549_ok)

private def st_2258 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d550_tl : List DesubTree := [(DL 0)]
private theorem d550_tl_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 10 d550_tl = true := rfl
private def d551_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS1Tbl st_2258 (A0.setS 0 9) 2 F 4 d551_tl = true := rfl
private def d552_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 661 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d552_tl_ok : checkDesubChildren certSigmaS1Tbl st_2258 ((A0.setS 0 9).setP 2 3) 1 T 0 d552_tl = true := rfl
private def d552 : DesubTree := BS 1 d552_tl
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2258 ((A0.setS 0 9).setP 2 3) d552 = true := checkDesubTree_branchS_of rfl d552_tl_ok
private def d551_l3 : List DesubTree := d552 :: d551_tl
private theorem d551_l3_ok : checkDesubChildren certSigmaS1Tbl st_2258 (A0.setS 0 9) 2 F 3 d551_l3 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (DG 3 1)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2258 ((A0.setS 0 9).setP 2 2) d553 = true := rfl
private def d551_l2 : List DesubTree := d553 :: d551_l3
private theorem d551_l2_ok : checkDesubChildren certSigmaS1Tbl st_2258 (A0.setS 0 9) 2 F 2 d551_l2 = true := checkDesubChildren_cons_of d553_ok d551_l3_ok
private def d554 : DesubTree := (DG 3 1)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2258 ((A0.setS 0 9).setP 2 1) d554 = true := rfl
private def d551_l1 : List DesubTree := d554 :: d551_l2
private theorem d551_l1_ok : checkDesubChildren certSigmaS1Tbl st_2258 (A0.setS 0 9) 2 F 1 d551_l1 = true := checkDesubChildren_cons_of d554_ok d551_l2_ok
private def d555 : DesubTree := (DG 3 1)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2258 ((A0.setS 0 9).setP 2 0) d555 = true := rfl
private def d551_l0 : List DesubTree := d555 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS1Tbl st_2258 (A0.setS 0 9) 2 F 0 d551_l0 = true := checkDesubChildren_cons_of d555_ok d551_l1_ok
private def d551 : DesubTree := BP 2 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 9) d551 = true := checkDesubTree_branchP_of rfl d551_l0_ok
private def d550_l9 : List DesubTree := d551 :: d550_tl
private theorem d550_l9_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 9 d550_l9 = true := checkDesubChildren_cons_of d551_ok d550_tl_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 8) d556 = true := rfl
private def d550_l8 : List DesubTree := d556 :: d550_l9
private theorem d550_l8_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 8 d550_l8 = true := checkDesubChildren_cons_of d556_ok d550_l9_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 7) d557 = true := rfl
private def d550_l7 : List DesubTree := d557 :: d550_l8
private theorem d550_l7_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 7 d550_l7 = true := checkDesubChildren_cons_of d557_ok d550_l8_ok
private def d558 : DesubTree := (DL 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 6) d558 = true := rfl
private def d550_l6 : List DesubTree := d558 :: d550_l7
private theorem d550_l6_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 6 d550_l6 = true := checkDesubChildren_cons_of d558_ok d550_l7_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 5) d559 = true := rfl
private def d550_l5 : List DesubTree := d559 :: d550_l6
private theorem d550_l5_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 5 d550_l5 = true := checkDesubChildren_cons_of d559_ok d550_l6_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 4) d560 = true := rfl
private def d550_l4 : List DesubTree := d560 :: d550_l5
private theorem d550_l4_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 4 d550_l4 = true := checkDesubChildren_cons_of d560_ok d550_l5_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 3) d561 = true := rfl
private def d550_l3 : List DesubTree := d561 :: d550_l4
private theorem d550_l3_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 3 d550_l3 = true := checkDesubChildren_cons_of d561_ok d550_l4_ok
private def d562 : DesubTree := (DL 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 2) d562 = true := rfl
private def d550_l2 : List DesubTree := d562 :: d550_l3
private theorem d550_l2_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 2 d550_l2 = true := checkDesubChildren_cons_of d562_ok d550_l3_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 1) d563 = true := rfl
private def d550_l1 : List DesubTree := d563 :: d550_l2
private theorem d550_l1_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 1 d550_l1 = true := checkDesubChildren_cons_of d563_ok d550_l2_ok
private def d564 : DesubTree := (DL 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2258 (A0.setS 0 0) d564 = true := rfl
private def d550_l0 : List DesubTree := d564 :: d550_l1
private theorem d550_l0_ok : checkDesubChildren certSigmaS1Tbl st_2258 A0 0 T 0 d550_l0 = true := checkDesubChildren_cons_of d564_ok d550_l1_ok
private def d550 : DesubTree := BS 0 d550_l0
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2258 A0 d550 = true := checkDesubTree_branchS_of rfl d550_l0_ok
private theorem st_2258_ok : ∃ st mv, certSigmaS1Tbl.get 2258 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2258) (mv := MD d550) rfl (checkSigmaMove_desub_of rfl d550_ok)

private def st_2259 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d565_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS1Tbl st_2259 A0 0 T 0 d565_tl = true := rfl
private def d565 : DesubTree := BS 0 d565_tl
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2259 A0 d565 = true := checkDesubTree_branchS_of rfl d565_tl_ok
private theorem st_2259_ok : ∃ st mv, certSigmaS1Tbl.get 2259 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2259) (mv := MD d565) rfl (checkSigmaMove_desub_of rfl d565_ok)

private def st_2260 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d566_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS1Tbl st_2260 A0 0 T 0 d566_tl = true := rfl
private def d566 : DesubTree := BS 0 d566_tl
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2260 A0 d566 = true := checkDesubTree_branchS_of rfl d566_tl_ok
private theorem st_2260_ok : ∃ st mv, certSigmaS1Tbl.get 2260 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2260) (mv := MD d566) rfl (checkSigmaMove_desub_of rfl d566_ok)

private def st_2261 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d567_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 3),(DR 2),(BS 1 [(DL 2),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 654 0 1 0 0 [0,1,2,3,4,5,6])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS1Tbl st_2261 A0 0 T 0 d567_tl = true := rfl
private def d567 : DesubTree := BS 0 d567_tl
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2261 A0 d567 = true := checkDesubTree_branchS_of rfl d567_tl_ok
private theorem st_2261_ok : ∃ st mv, certSigmaS1Tbl.get 2261 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2261) (mv := MD d567) rfl (checkSigmaMove_desub_of rfl d567_ok)

private def sl9 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 2262 sl9 = true := rfl

private def st_2263 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d568_tl : List DesubTree := [(DL 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 10 d568_tl = true := rfl
private def d569_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS1Tbl st_2263 (A0.setS 0 9) 2 F 4 d569_tl = true := rfl
private def d570_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 781 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d570_tl_ok : checkDesubChildren certSigmaS1Tbl st_2263 ((A0.setS 0 9).setP 2 3) 1 T 0 d570_tl = true := rfl
private def d570 : DesubTree := BS 1 d570_tl
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2263 ((A0.setS 0 9).setP 2 3) d570 = true := checkDesubTree_branchS_of rfl d570_tl_ok
private def d569_l3 : List DesubTree := d570 :: d569_tl
private theorem d569_l3_ok : checkDesubChildren certSigmaS1Tbl st_2263 (A0.setS 0 9) 2 F 3 d569_l3 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DG 3 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2263 ((A0.setS 0 9).setP 2 2) d571 = true := rfl
private def d569_l2 : List DesubTree := d571 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS1Tbl st_2263 (A0.setS 0 9) 2 F 2 d569_l2 = true := checkDesubChildren_cons_of d571_ok d569_l3_ok
private def d572 : DesubTree := (DG 3 1)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2263 ((A0.setS 0 9).setP 2 1) d572 = true := rfl
private def d569_l1 : List DesubTree := d572 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS1Tbl st_2263 (A0.setS 0 9) 2 F 1 d569_l1 = true := checkDesubChildren_cons_of d572_ok d569_l2_ok
private def d573 : DesubTree := (DG 3 1)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2263 ((A0.setS 0 9).setP 2 0) d573 = true := rfl
private def d569_l0 : List DesubTree := d573 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS1Tbl st_2263 (A0.setS 0 9) 2 F 0 d569_l0 = true := checkDesubChildren_cons_of d573_ok d569_l1_ok
private def d569 : DesubTree := BP 2 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 9) d569 = true := checkDesubTree_branchP_of rfl d569_l0_ok
private def d568_l9 : List DesubTree := d569 :: d568_tl
private theorem d568_l9_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 9 d568_l9 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 8) d574 = true := rfl
private def d568_l8 : List DesubTree := d574 :: d568_l9
private theorem d568_l8_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 8 d568_l8 = true := checkDesubChildren_cons_of d574_ok d568_l9_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 7) d575 = true := rfl
private def d568_l7 : List DesubTree := d575 :: d568_l8
private theorem d568_l7_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 7 d568_l7 = true := checkDesubChildren_cons_of d575_ok d568_l8_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 6) d576 = true := rfl
private def d568_l6 : List DesubTree := d576 :: d568_l7
private theorem d568_l6_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 6 d568_l6 = true := checkDesubChildren_cons_of d576_ok d568_l7_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 5) d577 = true := rfl
private def d568_l5 : List DesubTree := d577 :: d568_l6
private theorem d568_l5_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 5 d568_l5 = true := checkDesubChildren_cons_of d577_ok d568_l6_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 4) d578 = true := rfl
private def d568_l4 : List DesubTree := d578 :: d568_l5
private theorem d568_l4_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 4 d568_l4 = true := checkDesubChildren_cons_of d578_ok d568_l5_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 3) d579 = true := rfl
private def d568_l3 : List DesubTree := d579 :: d568_l4
private theorem d568_l3_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 3 d568_l3 = true := checkDesubChildren_cons_of d579_ok d568_l4_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 2) d580 = true := rfl
private def d568_l2 : List DesubTree := d580 :: d568_l3
private theorem d568_l2_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 2 d568_l2 = true := checkDesubChildren_cons_of d580_ok d568_l3_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 1) d581 = true := rfl
private def d568_l1 : List DesubTree := d581 :: d568_l2
private theorem d568_l1_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 1 d568_l1 = true := checkDesubChildren_cons_of d581_ok d568_l2_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2263 (A0.setS 0 0) d582 = true := rfl
private def d568_l0 : List DesubTree := d582 :: d568_l1
private theorem d568_l0_ok : checkDesubChildren certSigmaS1Tbl st_2263 A0 0 T 0 d568_l0 = true := checkDesubChildren_cons_of d582_ok d568_l1_ok
private def d568 : DesubTree := BS 0 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2263 A0 d568 = true := checkDesubTree_branchS_of rfl d568_l0_ok
private theorem st_2263_ok : ∃ st mv, certSigmaS1Tbl.get 2263 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2263) (mv := MD d568) rfl (checkSigmaMove_desub_of rfl d568_ok)

private def st_2264 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d583_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl st_2264 A0 0 T 0 d583_tl = true := rfl
private def d583 : DesubTree := BS 0 d583_tl
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2264 A0 d583 = true := checkDesubTree_branchS_of rfl d583_tl_ok
private theorem st_2264_ok : ∃ st mv, certSigmaS1Tbl.get 2264 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2264) (mv := MD d583) rfl (checkSigmaMove_desub_of rfl d583_ok)

private def st_2265 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d584_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS1Tbl st_2265 A0 0 T 0 d584_tl = true := rfl
private def d584 : DesubTree := BS 0 d584_tl
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2265 A0 d584 = true := checkDesubTree_branchS_of rfl d584_tl_ok
private theorem st_2265_ok : ∃ st mv, certSigmaS1Tbl.get 2265 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2265) (mv := MD d584) rfl (checkSigmaMove_desub_of rfl d584_ok)

private def st_2266 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d585_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 3),(DR 2),(BS 1 [(DL 2),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1225 0 1 0 0 [0,1,2,3,4,5,6])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS1Tbl st_2266 A0 0 T 0 d585_tl = true := rfl
private def d585 : DesubTree := BS 0 d585_tl
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2266 A0 d585 = true := checkDesubTree_branchS_of rfl d585_tl_ok
private theorem st_2266_ok : ∃ st mv, certSigmaS1Tbl.get 2266 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2266) (mv := MD d585) rfl (checkSigmaMove_desub_of rfl d585_ok)

private def sl10 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 2267 sl10 = true := rfl

private def st_2268 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d586_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 2),(DR 2),(BS 1 [(DL 2),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 2689 0 1 0 0 [0,1,2,3,4,5,6])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS1Tbl st_2268 A0 0 T 0 d586_tl = true := rfl
private def d586 : DesubTree := BS 0 d586_tl
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2268 A0 d586 = true := checkDesubTree_branchS_of rfl d586_tl_ok
private theorem st_2268_ok : ∃ st mv, certSigmaS1Tbl.get 2268 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2268) (mv := MD d586) rfl (checkSigmaMove_desub_of rfl d586_ok)

private def sl11 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 2269 sl11 = true := rfl

private def st_2270 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 15)
private def d587_tl : List DesubTree := []
private theorem d587_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 11 d587_tl = true := rfl
private def d588_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 10) 1 F 2 d588_tl = true := rfl
private def d589_tl : List DesubTree := []
private theorem d589_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 11 d589_tl = true := rfl
private def d590_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d590_tl = true := rfl
private def d591_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d591_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 9 d591_tl = true := rfl
private def d592 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 8) d592 = true := rfl
private def d591_l8 : List DesubTree := d592 :: d591_tl
private theorem d591_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 8 d591_l8 = true := checkDesubChildren_cons_of d592_ok d591_tl_ok
private def d593 : DesubTree := (DG 0 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 7) d593 = true := rfl
private def d591_l7 : List DesubTree := d593 :: d591_l8
private theorem d591_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 7 d591_l7 = true := checkDesubChildren_cons_of d593_ok d591_l8_ok
private def d594 : DesubTree := (DG 0 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 6) d594 = true := rfl
private def d591_l6 : List DesubTree := d594 :: d591_l7
private theorem d591_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 6 d591_l6 = true := checkDesubChildren_cons_of d594_ok d591_l7_ok
private def d595 : DesubTree := (DG 0 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 5) d595 = true := rfl
private def d591_l5 : List DesubTree := d595 :: d591_l6
private theorem d591_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 5 d591_l5 = true := checkDesubChildren_cons_of d595_ok d591_l6_ok
private def d596 : DesubTree := (DG 0 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 4) d596 = true := rfl
private def d591_l4 : List DesubTree := d596 :: d591_l5
private theorem d591_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 4 d591_l4 = true := checkDesubChildren_cons_of d596_ok d591_l5_ok
private def d597 : DesubTree := (DG 0 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 3) d597 = true := rfl
private def d591_l3 : List DesubTree := d597 :: d591_l4
private theorem d591_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 3 d591_l3 = true := checkDesubChildren_cons_of d597_ok d591_l4_ok
private def d598 : DesubTree := (DG 0 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 2) d598 = true := rfl
private def d591_l2 : List DesubTree := d598 :: d591_l3
private theorem d591_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 2 d591_l2 = true := checkDesubChildren_cons_of d598_ok d591_l3_ok
private def d599 : DesubTree := (DG 0 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 1) d599 = true := rfl
private def d591_l1 : List DesubTree := d599 :: d591_l2
private theorem d591_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 1 d591_l1 = true := checkDesubChildren_cons_of d599_ok d591_l2_ok
private def d600 : DesubTree := (DG 0 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1).setS 1 0) d600 = true := rfl
private def d591_l0 : List DesubTree := d600 :: d591_l1
private theorem d591_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) 1 T 0 d591_l0 = true := checkDesubChildren_cons_of d600_ok d591_l1_ok
private def d591 : DesubTree := BS 1 d591_l0
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d591 = true := checkDesubTree_branchS_of rfl d591_l0_ok
private def d590_l1 : List DesubTree := d591 :: d590_tl
private theorem d590_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d590_l1 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d601 : DesubTree := (DG 1 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d601 = true := rfl
private def d590_l0 : List DesubTree := d601 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d590_l0 = true := checkDesubChildren_cons_of d601_ok d590_l1_ok
private def d590 : DesubTree := BP 0 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 10) d590 = true := checkDesubTree_branchP_of rfl d590_l0_ok
private def d589_l10 : List DesubTree := d590 :: d589_tl
private theorem d589_l10_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 10 d589_l10 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d602 : DesubTree := (DG 4 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 9) d602 = true := rfl
private def d589_l9 : List DesubTree := d602 :: d589_l10
private theorem d589_l9_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 9 d589_l9 = true := checkDesubChildren_cons_of d602_ok d589_l10_ok
private def d603_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d603_tl = true := rfl
private def d604_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d604_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 9 d604_tl = true := rfl
private def d605 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 8) d605 = true := rfl
private def d604_l8 : List DesubTree := d605 :: d604_tl
private theorem d604_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 8 d604_l8 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d606 : DesubTree := (DG 0 0)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 7) d606 = true := rfl
private def d604_l7 : List DesubTree := d606 :: d604_l8
private theorem d604_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 7 d604_l7 = true := checkDesubChildren_cons_of d606_ok d604_l8_ok
private def d607 : DesubTree := (DG 0 0)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 6) d607 = true := rfl
private def d604_l6 : List DesubTree := d607 :: d604_l7
private theorem d604_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 6 d604_l6 = true := checkDesubChildren_cons_of d607_ok d604_l7_ok
private def d608 : DesubTree := (DG 0 0)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 5) d608 = true := rfl
private def d604_l5 : List DesubTree := d608 :: d604_l6
private theorem d604_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 5 d604_l5 = true := checkDesubChildren_cons_of d608_ok d604_l6_ok
private def d609 : DesubTree := (DG 0 0)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 4) d609 = true := rfl
private def d604_l4 : List DesubTree := d609 :: d604_l5
private theorem d604_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 4 d604_l4 = true := checkDesubChildren_cons_of d609_ok d604_l5_ok
private def d610 : DesubTree := (DG 0 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 3) d610 = true := rfl
private def d604_l3 : List DesubTree := d610 :: d604_l4
private theorem d604_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 3 d604_l3 = true := checkDesubChildren_cons_of d610_ok d604_l4_ok
private def d611 : DesubTree := (DG 0 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 2) d611 = true := rfl
private def d604_l2 : List DesubTree := d611 :: d604_l3
private theorem d604_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 2 d604_l2 = true := checkDesubChildren_cons_of d611_ok d604_l3_ok
private def d612 : DesubTree := (DG 0 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 1) d612 = true := rfl
private def d604_l1 : List DesubTree := d612 :: d604_l2
private theorem d604_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 1 d604_l1 = true := checkDesubChildren_cons_of d612_ok d604_l2_ok
private def d613 : DesubTree := (DG 0 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1).setS 1 0) d613 = true := rfl
private def d604_l0 : List DesubTree := d613 :: d604_l1
private theorem d604_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) 1 T 0 d604_l0 = true := checkDesubChildren_cons_of d613_ok d604_l1_ok
private def d604 : DesubTree := BS 1 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d604 = true := checkDesubTree_branchS_of rfl d604_l0_ok
private def d603_l1 : List DesubTree := d604 :: d603_tl
private theorem d603_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d603_l1 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d614 : DesubTree := (DG 1 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d614 = true := rfl
private def d603_l0 : List DesubTree := d614 :: d603_l1
private theorem d603_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d603_l0 = true := checkDesubChildren_cons_of d614_ok d603_l1_ok
private def d603 : DesubTree := BP 0 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 8) d603 = true := checkDesubTree_branchP_of rfl d603_l0_ok
private def d589_l8 : List DesubTree := d603 :: d589_l9
private theorem d589_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 8 d589_l8 = true := checkDesubChildren_cons_of d603_ok d589_l9_ok
private def d615 : DesubTree := (DG 4 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 7) d615 = true := rfl
private def d589_l7 : List DesubTree := d615 :: d589_l8
private theorem d589_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 7 d589_l7 = true := checkDesubChildren_cons_of d615_ok d589_l8_ok
private def d616 : DesubTree := (DG 4 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 6) d616 = true := rfl
private def d589_l6 : List DesubTree := d616 :: d589_l7
private theorem d589_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 6 d589_l6 = true := checkDesubChildren_cons_of d616_ok d589_l7_ok
private def d617 : DesubTree := (DG 4 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 5) d617 = true := rfl
private def d589_l5 : List DesubTree := d617 :: d589_l6
private theorem d589_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 5 d589_l5 = true := checkDesubChildren_cons_of d617_ok d589_l6_ok
private def d618 : DesubTree := (DG 4 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 4) d618 = true := rfl
private def d589_l4 : List DesubTree := d618 :: d589_l5
private theorem d589_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 4 d589_l4 = true := checkDesubChildren_cons_of d618_ok d589_l5_ok
private def d619 : DesubTree := (DG 4 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 3) d619 = true := rfl
private def d589_l3 : List DesubTree := d619 :: d589_l4
private theorem d589_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 3 d589_l3 = true := checkDesubChildren_cons_of d619_ok d589_l4_ok
private def d620 : DesubTree := (DG 4 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 2) d620 = true := rfl
private def d589_l2 : List DesubTree := d620 :: d589_l3
private theorem d589_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 2 d589_l2 = true := checkDesubChildren_cons_of d620_ok d589_l3_ok
private def d621 : DesubTree := (DG 4 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 1) d621 = true := rfl
private def d589_l1 : List DesubTree := d621 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 1 d589_l1 = true := checkDesubChildren_cons_of d621_ok d589_l2_ok
private def d622 : DesubTree := (DG 4 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 10).setP 1 1).setS 2 0) d622 = true := rfl
private def d589_l0 : List DesubTree := d622 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) 2 T 0 d589_l0 = true := checkDesubChildren_cons_of d622_ok d589_l1_ok
private def d589 : DesubTree := BS 2 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 1) d589 = true := checkDesubTree_branchS_of rfl d589_l0_ok
private def d588_l1 : List DesubTree := d589 :: d588_tl
private theorem d588_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 10) 1 F 1 d588_l1 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d623 : DesubTree := (DG 0 1)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 10).setP 1 0) d623 = true := rfl
private def d588_l0 : List DesubTree := d623 :: d588_l1
private theorem d588_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 10) 1 F 0 d588_l0 = true := checkDesubChildren_cons_of d623_ok d588_l1_ok
private def d588 : DesubTree := BP 1 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 10) d588 = true := checkDesubTree_branchP_of rfl d588_l0_ok
private def d587_l10 : List DesubTree := d588 :: d587_tl
private theorem d587_l10_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 10 d587_l10 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d624_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d624_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 9) 1 F 4 d624_tl = true := rfl
private def d625_tl : List DesubTree := [(DG 4 0)]
private theorem d625_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 10 d625_tl = true := rfl
private def d626_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d626_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 4 d626_tl = true := rfl
private def d627_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]
private theorem d627_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 3) 1 T 0 d627_tl = true := rfl
private def d627 : DesubTree := BS 1 d627_tl
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 3) d627 = true := checkDesubTree_branchS_of rfl d627_tl_ok
private def d626_l3 : List DesubTree := d627 :: d626_tl
private theorem d626_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 3 d626_l3 = true := checkDesubChildren_cons_of d627_ok d626_tl_ok
private def d628 : DesubTree := (DG 1 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 2) d628 = true := rfl
private def d626_l2 : List DesubTree := d628 :: d626_l3
private theorem d626_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 2 d626_l2 = true := checkDesubChildren_cons_of d628_ok d626_l3_ok
private def d629 : DesubTree := (DG 1 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 1) d629 = true := rfl
private def d626_l1 : List DesubTree := d629 :: d626_l2
private theorem d626_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 1 d626_l1 = true := checkDesubChildren_cons_of d629_ok d626_l2_ok
private def d630 : DesubTree := (DG 1 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 9).setP 1 3).setS 2 9).setP 0 0) d630 = true := rfl
private def d626_l0 : List DesubTree := d630 :: d626_l1
private theorem d626_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) 0 F 0 d626_l0 = true := checkDesubChildren_cons_of d630_ok d626_l1_ok
private def d626 : DesubTree := BP 0 d626_l0
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 9) d626 = true := checkDesubTree_branchP_of rfl d626_l0_ok
private def d625_l9 : List DesubTree := d626 :: d625_tl
private theorem d625_l9_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 9 d625_l9 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d631 : DesubTree := (DG 4 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 8) d631 = true := rfl
private def d625_l8 : List DesubTree := d631 :: d625_l9
private theorem d625_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 8 d625_l8 = true := checkDesubChildren_cons_of d631_ok d625_l9_ok
private def d632 : DesubTree := (DG 4 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 7) d632 = true := rfl
private def d625_l7 : List DesubTree := d632 :: d625_l8
private theorem d625_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 7 d625_l7 = true := checkDesubChildren_cons_of d632_ok d625_l8_ok
private def d633 : DesubTree := (DG 4 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 6) d633 = true := rfl
private def d625_l6 : List DesubTree := d633 :: d625_l7
private theorem d625_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 6 d625_l6 = true := checkDesubChildren_cons_of d633_ok d625_l7_ok
private def d634 : DesubTree := (DG 4 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 5) d634 = true := rfl
private def d625_l5 : List DesubTree := d634 :: d625_l6
private theorem d625_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 5 d625_l5 = true := checkDesubChildren_cons_of d634_ok d625_l6_ok
private def d635 : DesubTree := (DG 4 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 4) d635 = true := rfl
private def d625_l4 : List DesubTree := d635 :: d625_l5
private theorem d625_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 4 d625_l4 = true := checkDesubChildren_cons_of d635_ok d625_l5_ok
private def d636 : DesubTree := (DG 4 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 3) d636 = true := rfl
private def d625_l3 : List DesubTree := d636 :: d625_l4
private theorem d625_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 3 d625_l3 = true := checkDesubChildren_cons_of d636_ok d625_l4_ok
private def d637 : DesubTree := (DG 4 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 2) d637 = true := rfl
private def d625_l2 : List DesubTree := d637 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 2 d625_l2 = true := checkDesubChildren_cons_of d637_ok d625_l3_ok
private def d638 : DesubTree := (DG 4 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 1) d638 = true := rfl
private def d625_l1 : List DesubTree := d638 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 1 d625_l1 = true := checkDesubChildren_cons_of d638_ok d625_l2_ok
private def d639 : DesubTree := (DG 4 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 9).setP 1 3).setS 2 0) d639 = true := rfl
private def d625_l0 : List DesubTree := d639 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) 2 T 0 d625_l0 = true := checkDesubChildren_cons_of d639_ok d625_l1_ok
private def d625 : DesubTree := BS 2 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 3) d625 = true := checkDesubTree_branchS_of rfl d625_l0_ok
private def d624_l3 : List DesubTree := d625 :: d624_tl
private theorem d624_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 9) 1 F 3 d624_l3 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d640 : DesubTree := (DG 0 1)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 2) d640 = true := rfl
private def d624_l2 : List DesubTree := d640 :: d624_l3
private theorem d624_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 9) 1 F 2 d624_l2 = true := checkDesubChildren_cons_of d640_ok d624_l3_ok
private def d641 : DesubTree := (DG 0 1)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 1) d641 = true := rfl
private def d624_l1 : List DesubTree := d641 :: d624_l2
private theorem d624_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 9) 1 F 1 d624_l1 = true := checkDesubChildren_cons_of d641_ok d624_l2_ok
private def d642 : DesubTree := (DG 0 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 9).setP 1 0) d642 = true := rfl
private def d624_l0 : List DesubTree := d642 :: d624_l1
private theorem d624_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 9) 1 F 0 d624_l0 = true := checkDesubChildren_cons_of d642_ok d624_l1_ok
private def d624 : DesubTree := BP 1 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 9) d624 = true := checkDesubTree_branchP_of rfl d624_l0_ok
private def d587_l9 : List DesubTree := d624 :: d587_l10
private theorem d587_l9_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 9 d587_l9 = true := checkDesubChildren_cons_of d624_ok d587_l10_ok
private def d643_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 8) 1 F 2 d643_tl = true := rfl
private def d644_tl : List DesubTree := []
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 11 d644_tl = true := rfl
private def d645_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d645_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d645_tl = true := rfl
private def d646_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d646_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 9 d646_tl = true := rfl
private def d647 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 8) d647 = true := rfl
private def d646_l8 : List DesubTree := d647 :: d646_tl
private theorem d646_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 8 d646_l8 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d648 : DesubTree := (DG 0 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 7) d648 = true := rfl
private def d646_l7 : List DesubTree := d648 :: d646_l8
private theorem d646_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 7 d646_l7 = true := checkDesubChildren_cons_of d648_ok d646_l8_ok
private def d649 : DesubTree := (DG 0 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 6) d649 = true := rfl
private def d646_l6 : List DesubTree := d649 :: d646_l7
private theorem d646_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 6 d646_l6 = true := checkDesubChildren_cons_of d649_ok d646_l7_ok
private def d650 : DesubTree := (DG 0 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 5) d650 = true := rfl
private def d646_l5 : List DesubTree := d650 :: d646_l6
private theorem d646_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 5 d646_l5 = true := checkDesubChildren_cons_of d650_ok d646_l6_ok
private def d651 : DesubTree := (DG 0 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 4) d651 = true := rfl
private def d646_l4 : List DesubTree := d651 :: d646_l5
private theorem d646_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 4 d646_l4 = true := checkDesubChildren_cons_of d651_ok d646_l5_ok
private def d652 : DesubTree := (DG 0 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 3) d652 = true := rfl
private def d646_l3 : List DesubTree := d652 :: d646_l4
private theorem d646_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 3 d646_l3 = true := checkDesubChildren_cons_of d652_ok d646_l4_ok
private def d653 : DesubTree := (DG 0 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 2) d653 = true := rfl
private def d646_l2 : List DesubTree := d653 :: d646_l3
private theorem d646_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 2 d646_l2 = true := checkDesubChildren_cons_of d653_ok d646_l3_ok
private def d654 : DesubTree := (DG 0 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 1) d654 = true := rfl
private def d646_l1 : List DesubTree := d654 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 1 d646_l1 = true := checkDesubChildren_cons_of d654_ok d646_l2_ok
private def d655 : DesubTree := (DG 0 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1).setS 1 0) d655 = true := rfl
private def d646_l0 : List DesubTree := d655 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) 1 T 0 d646_l0 = true := checkDesubChildren_cons_of d655_ok d646_l1_ok
private def d646 : DesubTree := BS 1 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d646 = true := checkDesubTree_branchS_of rfl d646_l0_ok
private def d645_l1 : List DesubTree := d646 :: d645_tl
private theorem d645_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d645_l1 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d656 : DesubTree := (DG 1 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d656 = true := rfl
private def d645_l0 : List DesubTree := d656 :: d645_l1
private theorem d645_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d645_l0 = true := checkDesubChildren_cons_of d656_ok d645_l1_ok
private def d645 : DesubTree := BP 0 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 10) d645 = true := checkDesubTree_branchP_of rfl d645_l0_ok
private def d644_l10 : List DesubTree := d645 :: d644_tl
private theorem d644_l10_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 10 d644_l10 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d657 : DesubTree := (DG 4 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 9) d657 = true := rfl
private def d644_l9 : List DesubTree := d657 :: d644_l10
private theorem d644_l9_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 9 d644_l9 = true := checkDesubChildren_cons_of d657_ok d644_l10_ok
private def d658_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d658_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d658_tl = true := rfl
private def d659_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d659_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 9 d659_tl = true := rfl
private def d660 : DesubTree := (BP 2 [(DG 1 1),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 8) d660 = true := rfl
private def d659_l8 : List DesubTree := d660 :: d659_tl
private theorem d659_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 8 d659_l8 = true := checkDesubChildren_cons_of d660_ok d659_tl_ok
private def d661 : DesubTree := (DG 0 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 7) d661 = true := rfl
private def d659_l7 : List DesubTree := d661 :: d659_l8
private theorem d659_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 7 d659_l7 = true := checkDesubChildren_cons_of d661_ok d659_l8_ok
private def d662 : DesubTree := (DG 0 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 6) d662 = true := rfl
private def d659_l6 : List DesubTree := d662 :: d659_l7
private theorem d659_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 6 d659_l6 = true := checkDesubChildren_cons_of d662_ok d659_l7_ok
private def d663 : DesubTree := (DG 0 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 5) d663 = true := rfl
private def d659_l5 : List DesubTree := d663 :: d659_l6
private theorem d659_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 5 d659_l5 = true := checkDesubChildren_cons_of d663_ok d659_l6_ok
private def d664 : DesubTree := (DG 0 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 4) d664 = true := rfl
private def d659_l4 : List DesubTree := d664 :: d659_l5
private theorem d659_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 4 d659_l4 = true := checkDesubChildren_cons_of d664_ok d659_l5_ok
private def d665 : DesubTree := (DG 0 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 3) d665 = true := rfl
private def d659_l3 : List DesubTree := d665 :: d659_l4
private theorem d659_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 3 d659_l3 = true := checkDesubChildren_cons_of d665_ok d659_l4_ok
private def d666 : DesubTree := (DG 0 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 2) d666 = true := rfl
private def d659_l2 : List DesubTree := d666 :: d659_l3
private theorem d659_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 2 d659_l2 = true := checkDesubChildren_cons_of d666_ok d659_l3_ok
private def d667 : DesubTree := (DG 0 0)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 1) d667 = true := rfl
private def d659_l1 : List DesubTree := d667 :: d659_l2
private theorem d659_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 1 d659_l1 = true := checkDesubChildren_cons_of d667_ok d659_l2_ok
private def d668 : DesubTree := (DG 0 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1).setS 1 0) d668 = true := rfl
private def d659_l0 : List DesubTree := d668 :: d659_l1
private theorem d659_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) 1 T 0 d659_l0 = true := checkDesubChildren_cons_of d668_ok d659_l1_ok
private def d659 : DesubTree := BS 1 d659_l0
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d659 = true := checkDesubTree_branchS_of rfl d659_l0_ok
private def d658_l1 : List DesubTree := d659 :: d658_tl
private theorem d658_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d658_l1 = true := checkDesubChildren_cons_of d659_ok d658_tl_ok
private def d669 : DesubTree := (DG 1 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d669 = true := rfl
private def d658_l0 : List DesubTree := d669 :: d658_l1
private theorem d658_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d658_l0 = true := checkDesubChildren_cons_of d669_ok d658_l1_ok
private def d658 : DesubTree := BP 0 d658_l0
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 8) d658 = true := checkDesubTree_branchP_of rfl d658_l0_ok
private def d644_l8 : List DesubTree := d658 :: d644_l9
private theorem d644_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 8 d644_l8 = true := checkDesubChildren_cons_of d658_ok d644_l9_ok
private def d670 : DesubTree := (DG 4 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 7) d670 = true := rfl
private def d644_l7 : List DesubTree := d670 :: d644_l8
private theorem d644_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 7 d644_l7 = true := checkDesubChildren_cons_of d670_ok d644_l8_ok
private def d671 : DesubTree := (DG 4 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 6) d671 = true := rfl
private def d644_l6 : List DesubTree := d671 :: d644_l7
private theorem d644_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 6 d644_l6 = true := checkDesubChildren_cons_of d671_ok d644_l7_ok
private def d672 : DesubTree := (DG 4 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 5) d672 = true := rfl
private def d644_l5 : List DesubTree := d672 :: d644_l6
private theorem d644_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 5 d644_l5 = true := checkDesubChildren_cons_of d672_ok d644_l6_ok
private def d673 : DesubTree := (DG 4 0)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 4) d673 = true := rfl
private def d644_l4 : List DesubTree := d673 :: d644_l5
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 4 d644_l4 = true := checkDesubChildren_cons_of d673_ok d644_l5_ok
private def d674 : DesubTree := (DG 4 0)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 3) d674 = true := rfl
private def d644_l3 : List DesubTree := d674 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 3 d644_l3 = true := checkDesubChildren_cons_of d674_ok d644_l4_ok
private def d675 : DesubTree := (DG 4 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 2) d675 = true := rfl
private def d644_l2 : List DesubTree := d675 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 2 d644_l2 = true := checkDesubChildren_cons_of d675_ok d644_l3_ok
private def d676 : DesubTree := (DG 4 0)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 1) d676 = true := rfl
private def d644_l1 : List DesubTree := d676 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 1 d644_l1 = true := checkDesubChildren_cons_of d676_ok d644_l2_ok
private def d677 : DesubTree := (DG 4 0)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 8).setP 1 1).setS 2 0) d677 = true := rfl
private def d644_l0 : List DesubTree := d677 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) 2 T 0 d644_l0 = true := checkDesubChildren_cons_of d677_ok d644_l1_ok
private def d644 : DesubTree := BS 2 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 1) d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private def d643_l1 : List DesubTree := d644 :: d643_tl
private theorem d643_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 8) 1 F 1 d643_l1 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d678 : DesubTree := (DG 0 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 8).setP 1 0) d678 = true := rfl
private def d643_l0 : List DesubTree := d678 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 8) 1 F 0 d643_l0 = true := checkDesubChildren_cons_of d678_ok d643_l1_ok
private def d643 : DesubTree := BP 1 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 8) d643 = true := checkDesubTree_branchP_of rfl d643_l0_ok
private def d587_l8 : List DesubTree := d643 :: d587_l9
private theorem d587_l8_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 8 d587_l8 = true := checkDesubChildren_cons_of d643_ok d587_l9_ok
private def d679 : DesubTree := (DL 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 7) d679 = true := rfl
private def d587_l7 : List DesubTree := d679 :: d587_l8
private theorem d587_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 7 d587_l7 = true := checkDesubChildren_cons_of d679_ok d587_l8_ok
private def d680_tl : List DesubTree := [(DG 0 1)]
private theorem d680_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 8 d680_tl = true := rfl
private def d681_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 7 d681_tl = true := rfl
private def d682_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 4 d682_tl = true := rfl
private def d683 : DesubTree := (DG 1 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 3) d683 = true := rfl
private def d682_l3 : List DesubTree := d683 :: d682_tl
private theorem d682_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 3 d682_l3 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DG 1 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 2) d684 = true := rfl
private def d682_l2 : List DesubTree := d684 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 2 d682_l2 = true := checkDesubChildren_cons_of d684_ok d682_l3_ok
private def d685 : DesubTree := (DG 1 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 1) d685 = true := rfl
private def d682_l1 : List DesubTree := d685 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 1 d682_l1 = true := checkDesubChildren_cons_of d685_ok d682_l2_ok
private def d686 : DesubTree := (DG 1 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 6).setP 1 7).setS 2 6).setP 0 0) d686 = true := rfl
private def d682_l0 : List DesubTree := d686 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) 0 F 0 d682_l0 = true := checkDesubChildren_cons_of d686_ok d682_l1_ok
private def d682 : DesubTree := BP 0 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 6) d682 = true := checkDesubTree_branchP_of rfl d682_l0_ok
private def d681_l6 : List DesubTree := d682 :: d681_tl
private theorem d681_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 6 d681_l6 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d687 : DesubTree := (DG 4 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 5) d687 = true := rfl
private def d681_l5 : List DesubTree := d687 :: d681_l6
private theorem d681_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 5 d681_l5 = true := checkDesubChildren_cons_of d687_ok d681_l6_ok
private def d688 : DesubTree := (DG 4 0)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 4) d688 = true := rfl
private def d681_l4 : List DesubTree := d688 :: d681_l5
private theorem d681_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 4 d681_l4 = true := checkDesubChildren_cons_of d688_ok d681_l5_ok
private def d689 : DesubTree := (DG 4 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 3) d689 = true := rfl
private def d681_l3 : List DesubTree := d689 :: d681_l4
private theorem d681_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 3 d681_l3 = true := checkDesubChildren_cons_of d689_ok d681_l4_ok
private def d690 : DesubTree := (DG 4 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 2) d690 = true := rfl
private def d681_l2 : List DesubTree := d690 :: d681_l3
private theorem d681_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 2 d681_l2 = true := checkDesubChildren_cons_of d690_ok d681_l3_ok
private def d691 : DesubTree := (DG 4 0)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 1) d691 = true := rfl
private def d681_l1 : List DesubTree := d691 :: d681_l2
private theorem d681_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 1 d681_l1 = true := checkDesubChildren_cons_of d691_ok d681_l2_ok
private def d692 : DesubTree := (DG 4 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 6).setP 1 7).setS 2 0) d692 = true := rfl
private def d681_l0 : List DesubTree := d692 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) 2 T 0 d681_l0 = true := checkDesubChildren_cons_of d692_ok d681_l1_ok
private def d681 : DesubTree := BS 2 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 7) d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private def d680_l7 : List DesubTree := d681 :: d680_tl
private theorem d680_l7_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 7 d680_l7 = true := checkDesubChildren_cons_of d681_ok d680_tl_ok
private def d693 : DesubTree := (DG 0 1)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 6) d693 = true := rfl
private def d680_l6 : List DesubTree := d693 :: d680_l7
private theorem d680_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 6 d680_l6 = true := checkDesubChildren_cons_of d693_ok d680_l7_ok
private def d694 : DesubTree := (DG 0 1)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 5) d694 = true := rfl
private def d680_l5 : List DesubTree := d694 :: d680_l6
private theorem d680_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 5 d680_l5 = true := checkDesubChildren_cons_of d694_ok d680_l6_ok
private def d695 : DesubTree := (DG 0 1)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 4) d695 = true := rfl
private def d680_l4 : List DesubTree := d695 :: d680_l5
private theorem d680_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 4 d680_l4 = true := checkDesubChildren_cons_of d695_ok d680_l5_ok
private def d696 : DesubTree := (DG 0 1)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 3) d696 = true := rfl
private def d680_l3 : List DesubTree := d696 :: d680_l4
private theorem d680_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 3 d680_l3 = true := checkDesubChildren_cons_of d696_ok d680_l4_ok
private def d697 : DesubTree := (DG 0 1)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 2) d697 = true := rfl
private def d680_l2 : List DesubTree := d697 :: d680_l3
private theorem d680_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 2 d680_l2 = true := checkDesubChildren_cons_of d697_ok d680_l3_ok
private def d698 : DesubTree := (DG 0 1)
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 1) d698 = true := rfl
private def d680_l1 : List DesubTree := d698 :: d680_l2
private theorem d680_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 1 d680_l1 = true := checkDesubChildren_cons_of d698_ok d680_l2_ok
private def d699 : DesubTree := (DG 0 1)
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 6).setP 1 0) d699 = true := rfl
private def d680_l0 : List DesubTree := d699 :: d680_l1
private theorem d680_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 6) 1 F 0 d680_l0 = true := checkDesubChildren_cons_of d699_ok d680_l1_ok
private def d680 : DesubTree := BP 1 d680_l0
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 6) d680 = true := checkDesubTree_branchP_of rfl d680_l0_ok
private def d587_l6 : List DesubTree := d680 :: d587_l7
private theorem d587_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 6 d587_l6 = true := checkDesubChildren_cons_of d680_ok d587_l7_ok
private def d700_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d700_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 5) 1 F 1 d700_tl = true := rfl
private def d701_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d701_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 6 d701_tl = true := rfl
private def d702_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 1 d702_tl = true := rfl
private def d703_tl : List DesubTree := [(DG 0 0),(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d703_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 4 d703_tl = true := rfl
private def d704 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 3) d704 = true := rfl
private def d703_l3 : List DesubTree := d704 :: d703_tl
private theorem d703_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 3 d703_l3 = true := checkDesubChildren_cons_of d704_ok d703_tl_ok
private def d705 : DesubTree := (DG 0 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 2) d705 = true := rfl
private def d703_l2 : List DesubTree := d705 :: d703_l3
private theorem d703_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 2 d703_l2 = true := checkDesubChildren_cons_of d705_ok d703_l3_ok
private def d706 : DesubTree := (DG 0 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 1) d706 = true := rfl
private def d703_l1 : List DesubTree := d706 :: d703_l2
private theorem d703_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 1 d703_l1 = true := checkDesubChildren_cons_of d706_ok d703_l2_ok
private def d707 : DesubTree := (DG 0 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0).setS 1 0) d707 = true := rfl
private def d703_l0 : List DesubTree := d707 :: d703_l1
private theorem d703_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) 1 T 0 d703_l0 = true := checkDesubChildren_cons_of d707_ok d703_l1_ok
private def d703 : DesubTree := BS 1 d703_l0
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 5).setP 0 0) d703 = true := checkDesubTree_branchS_of rfl d703_l0_ok
private def d702_l0 : List DesubTree := d703 :: d702_tl
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 5) 0 F 0 d702_l0 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d702 : DesubTree := BP 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 5) d702 = true := checkDesubTree_branchP_of rfl d702_l0_ok
private def d701_l5 : List DesubTree := d702 :: d701_tl
private theorem d701_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 5 d701_l5 = true := checkDesubChildren_cons_of d702_ok d701_tl_ok
private def d708 : DesubTree := (DG 4 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 4) d708 = true := rfl
private def d701_l4 : List DesubTree := d708 :: d701_l5
private theorem d701_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 4 d701_l4 = true := checkDesubChildren_cons_of d708_ok d701_l5_ok
private def d709_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 1 d709_tl = true := rfl
private def d710_tl : List DesubTree := [(DG 0 0),(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 4 d710_tl = true := rfl
private def d711 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 3) d711 = true := rfl
private def d710_l3 : List DesubTree := d711 :: d710_tl
private theorem d710_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 3 d710_l3 = true := checkDesubChildren_cons_of d711_ok d710_tl_ok
private def d712 : DesubTree := (DG 0 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 2) d712 = true := rfl
private def d710_l2 : List DesubTree := d712 :: d710_l3
private theorem d710_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 2 d710_l2 = true := checkDesubChildren_cons_of d712_ok d710_l3_ok
private def d713 : DesubTree := (DG 0 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 1) d713 = true := rfl
private def d710_l1 : List DesubTree := d713 :: d710_l2
private theorem d710_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 1 d710_l1 = true := checkDesubChildren_cons_of d713_ok d710_l2_ok
private def d714 : DesubTree := (DG 0 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0).setS 1 0) d714 = true := rfl
private def d710_l0 : List DesubTree := d714 :: d710_l1
private theorem d710_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) 1 T 0 d710_l0 = true := checkDesubChildren_cons_of d714_ok d710_l1_ok
private def d710 : DesubTree := BS 1 d710_l0
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 5).setP 1 0).setS 2 3).setP 0 0) d710 = true := checkDesubTree_branchS_of rfl d710_l0_ok
private def d709_l0 : List DesubTree := d710 :: d709_tl
private theorem d709_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 3) 0 F 0 d709_l0 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d709 : DesubTree := BP 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 3) d709 = true := checkDesubTree_branchP_of rfl d709_l0_ok
private def d701_l3 : List DesubTree := d709 :: d701_l4
private theorem d701_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 3 d701_l3 = true := checkDesubChildren_cons_of d709_ok d701_l4_ok
private def d715 : DesubTree := (DG 4 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 2) d715 = true := rfl
private def d701_l2 : List DesubTree := d715 :: d701_l3
private theorem d701_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 2 d701_l2 = true := checkDesubChildren_cons_of d715_ok d701_l3_ok
private def d716 : DesubTree := (DG 4 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 1) d716 = true := rfl
private def d701_l1 : List DesubTree := d716 :: d701_l2
private theorem d701_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 1 d701_l1 = true := checkDesubChildren_cons_of d716_ok d701_l2_ok
private def d717 : DesubTree := (DG 4 0)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 5).setP 1 0).setS 2 0) d717 = true := rfl
private def d701_l0 : List DesubTree := d717 :: d701_l1
private theorem d701_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) 2 T 0 d701_l0 = true := checkDesubChildren_cons_of d717_ok d701_l1_ok
private def d701 : DesubTree := BS 2 d701_l0
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 5).setP 1 0) d701 = true := checkDesubTree_branchS_of rfl d701_l0_ok
private def d700_l0 : List DesubTree := d701 :: d700_tl
private theorem d700_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 5) 1 F 0 d700_l0 = true := checkDesubChildren_cons_of d701_ok d700_tl_ok
private def d700 : DesubTree := BP 1 d700_l0
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 5) d700 = true := checkDesubTree_branchP_of rfl d700_l0_ok
private def d587_l5 : List DesubTree := d700 :: d587_l6
private theorem d587_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 5 d587_l5 = true := checkDesubChildren_cons_of d700_ok d587_l6_ok
private def d718 : DesubTree := (DL 0)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 4) d718 = true := rfl
private def d587_l4 : List DesubTree := d718 :: d587_l5
private theorem d587_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 4 d587_l4 = true := checkDesubChildren_cons_of d718_ok d587_l5_ok
private def d719_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d719_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 3) 1 F 1 d719_tl = true := rfl
private def d720_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d720_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 6 d720_tl = true := rfl
private def d721_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d721_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 1 d721_tl = true := rfl
private def d722_tl : List DesubTree := [(DG 0 0),(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d722_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 4 d722_tl = true := rfl
private def d723 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 3) d723 = true := rfl
private def d722_l3 : List DesubTree := d723 :: d722_tl
private theorem d722_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 3 d722_l3 = true := checkDesubChildren_cons_of d723_ok d722_tl_ok
private def d724 : DesubTree := (DG 0 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 2) d724 = true := rfl
private def d722_l2 : List DesubTree := d724 :: d722_l3
private theorem d722_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 2 d722_l2 = true := checkDesubChildren_cons_of d724_ok d722_l3_ok
private def d725 : DesubTree := (DG 0 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 1) d725 = true := rfl
private def d722_l1 : List DesubTree := d725 :: d722_l2
private theorem d722_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 1 d722_l1 = true := checkDesubChildren_cons_of d725_ok d722_l2_ok
private def d726 : DesubTree := (DG 0 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0).setS 1 0) d726 = true := rfl
private def d722_l0 : List DesubTree := d726 :: d722_l1
private theorem d722_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) 1 T 0 d722_l0 = true := checkDesubChildren_cons_of d726_ok d722_l1_ok
private def d722 : DesubTree := BS 1 d722_l0
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 5).setP 0 0) d722 = true := checkDesubTree_branchS_of rfl d722_l0_ok
private def d721_l0 : List DesubTree := d722 :: d721_tl
private theorem d721_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 5) 0 F 0 d721_l0 = true := checkDesubChildren_cons_of d722_ok d721_tl_ok
private def d721 : DesubTree := BP 0 d721_l0
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 5) d721 = true := checkDesubTree_branchP_of rfl d721_l0_ok
private def d720_l5 : List DesubTree := d721 :: d720_tl
private theorem d720_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 5 d720_l5 = true := checkDesubChildren_cons_of d721_ok d720_tl_ok
private def d727 : DesubTree := (DG 4 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 4) d727 = true := rfl
private def d720_l4 : List DesubTree := d727 :: d720_l5
private theorem d720_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 4 d720_l4 = true := checkDesubChildren_cons_of d727_ok d720_l5_ok
private def d728_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 1 d728_tl = true := rfl
private def d729_tl : List DesubTree := [(DG 0 0),(BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 4 d729_tl = true := rfl
private def d730 : DesubTree := (BP 2 [(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 3) d730 = true := rfl
private def d729_l3 : List DesubTree := d730 :: d729_tl
private theorem d729_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 3 d729_l3 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 2) d731 = true := rfl
private def d729_l2 : List DesubTree := d731 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 2 d729_l2 = true := checkDesubChildren_cons_of d731_ok d729_l3_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 1) d732 = true := rfl
private def d729_l1 : List DesubTree := d732 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 1 d729_l1 = true := checkDesubChildren_cons_of d732_ok d729_l2_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2270 (((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0).setS 1 0) d733 = true := rfl
private def d729_l0 : List DesubTree := d733 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) 1 T 0 d729_l0 = true := checkDesubChildren_cons_of d733_ok d729_l1_ok
private def d729 : DesubTree := BS 1 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 3).setP 1 0).setS 2 3).setP 0 0) d729 = true := checkDesubTree_branchS_of rfl d729_l0_ok
private def d728_l0 : List DesubTree := d729 :: d728_tl
private theorem d728_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 3) 0 F 0 d728_l0 = true := checkDesubChildren_cons_of d729_ok d728_tl_ok
private def d728 : DesubTree := BP 0 d728_l0
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 3) d728 = true := checkDesubTree_branchP_of rfl d728_l0_ok
private def d720_l3 : List DesubTree := d728 :: d720_l4
private theorem d720_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 3 d720_l3 = true := checkDesubChildren_cons_of d728_ok d720_l4_ok
private def d734 : DesubTree := (DG 4 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 2) d734 = true := rfl
private def d720_l2 : List DesubTree := d734 :: d720_l3
private theorem d720_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 2 d720_l2 = true := checkDesubChildren_cons_of d734_ok d720_l3_ok
private def d735 : DesubTree := (DG 4 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 1) d735 = true := rfl
private def d720_l1 : List DesubTree := d735 :: d720_l2
private theorem d720_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 1 d720_l1 = true := checkDesubChildren_cons_of d735_ok d720_l2_ok
private def d736 : DesubTree := (DG 4 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 3).setP 1 0).setS 2 0) d736 = true := rfl
private def d720_l0 : List DesubTree := d736 :: d720_l1
private theorem d720_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) 2 T 0 d720_l0 = true := checkDesubChildren_cons_of d736_ok d720_l1_ok
private def d720 : DesubTree := BS 2 d720_l0
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 3).setP 1 0) d720 = true := checkDesubTree_branchS_of rfl d720_l0_ok
private def d719_l0 : List DesubTree := d720 :: d719_tl
private theorem d719_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 3) 1 F 0 d719_l0 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d719 : DesubTree := BP 1 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 3) d719 = true := checkDesubTree_branchP_of rfl d719_l0_ok
private def d587_l3 : List DesubTree := d719 :: d587_l4
private theorem d587_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 3 d587_l3 = true := checkDesubChildren_cons_of d719_ok d587_l4_ok
private def d737_tl : List DesubTree := [(DG 0 1),(DG 0 1)]
private theorem d737_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 7 d737_tl = true := rfl
private def d738_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d738_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 6) 2 T 3 d738_tl = true := rfl
private def d739_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]
private theorem d739_tl_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 4 d739_tl = true := rfl
private def d740 : DesubTree := (DG 1 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 3) d740 = true := rfl
private def d739_l3 : List DesubTree := d740 :: d739_tl
private theorem d739_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 3 d739_l3 = true := checkDesubChildren_cons_of d740_ok d739_tl_ok
private def d741 : DesubTree := (DG 1 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 2) d741 = true := rfl
private def d739_l2 : List DesubTree := d741 :: d739_l3
private theorem d739_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 2 d739_l2 = true := checkDesubChildren_cons_of d741_ok d739_l3_ok
private def d742 : DesubTree := (DG 1 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 1) d742 = true := rfl
private def d739_l1 : List DesubTree := d742 :: d739_l2
private theorem d739_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 1 d739_l1 = true := checkDesubChildren_cons_of d742_ok d739_l2_ok
private def d743 : DesubTree := (DG 1 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2270 ((((A0.setS 0 2).setP 1 6).setS 2 2).setP 0 0) d743 = true := rfl
private def d739_l0 : List DesubTree := d743 :: d739_l1
private theorem d739_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) 0 F 0 d739_l0 = true := checkDesubChildren_cons_of d743_ok d739_l1_ok
private def d739 : DesubTree := BP 0 d739_l0
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 2) d739 = true := checkDesubTree_branchP_of rfl d739_l0_ok
private def d738_l2 : List DesubTree := d739 :: d738_tl
private theorem d738_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 6) 2 T 2 d738_l2 = true := checkDesubChildren_cons_of d739_ok d738_tl_ok
private def d744 : DesubTree := (DG 4 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 1) d744 = true := rfl
private def d738_l1 : List DesubTree := d744 :: d738_l2
private theorem d738_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 6) 2 T 1 d738_l1 = true := checkDesubChildren_cons_of d744_ok d738_l2_ok
private def d745 : DesubTree := (DG 4 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2270 (((A0.setS 0 2).setP 1 6).setS 2 0) d745 = true := rfl
private def d738_l0 : List DesubTree := d745 :: d738_l1
private theorem d738_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 6) 2 T 0 d738_l0 = true := checkDesubChildren_cons_of d745_ok d738_l1_ok
private def d738 : DesubTree := BS 2 d738_l0
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 6) d738 = true := checkDesubTree_branchS_of rfl d738_l0_ok
private def d737_l6 : List DesubTree := d738 :: d737_tl
private theorem d737_l6_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 6 d737_l6 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d746 : DesubTree := (DG 0 1)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 5) d746 = true := rfl
private def d737_l5 : List DesubTree := d746 :: d737_l6
private theorem d737_l5_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 5 d737_l5 = true := checkDesubChildren_cons_of d746_ok d737_l6_ok
private def d747 : DesubTree := (DG 0 1)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 4) d747 = true := rfl
private def d737_l4 : List DesubTree := d747 :: d737_l5
private theorem d737_l4_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 4 d737_l4 = true := checkDesubChildren_cons_of d747_ok d737_l5_ok
private def d748 : DesubTree := (DG 0 1)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 3) d748 = true := rfl
private def d737_l3 : List DesubTree := d748 :: d737_l4
private theorem d737_l3_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 3 d737_l3 = true := checkDesubChildren_cons_of d748_ok d737_l4_ok
private def d749 : DesubTree := (DG 0 1)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 2) d749 = true := rfl
private def d737_l2 : List DesubTree := d749 :: d737_l3
private theorem d737_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 2 d737_l2 = true := checkDesubChildren_cons_of d749_ok d737_l3_ok
private def d750 : DesubTree := (DG 0 1)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 1) d750 = true := rfl
private def d737_l1 : List DesubTree := d750 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 1 d737_l1 = true := checkDesubChildren_cons_of d750_ok d737_l2_ok
private def d751 : DesubTree := (DG 0 1)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2270 ((A0.setS 0 2).setP 1 0) d751 = true := rfl
private def d737_l0 : List DesubTree := d751 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 (A0.setS 0 2) 1 F 0 d737_l0 = true := checkDesubChildren_cons_of d751_ok d737_l1_ok
private def d737 : DesubTree := BP 1 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 2) d737 = true := checkDesubTree_branchP_of rfl d737_l0_ok
private def d587_l2 : List DesubTree := d737 :: d587_l3
private theorem d587_l2_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 2 d587_l2 = true := checkDesubChildren_cons_of d737_ok d587_l3_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 1) d752 = true := rfl
private def d587_l1 : List DesubTree := d752 :: d587_l2
private theorem d587_l1_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 1 d587_l1 = true := checkDesubChildren_cons_of d752_ok d587_l2_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2270 (A0.setS 0 0) d753 = true := rfl
private def d587_l0 : List DesubTree := d753 :: d587_l1
private theorem d587_l0_ok : checkDesubChildren certSigmaS1Tbl st_2270 A0 0 T 0 d587_l0 = true := checkDesubChildren_cons_of d753_ok d587_l1_ok
private def d587 : DesubTree := BS 0 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2270 A0 d587 = true := checkDesubTree_branchS_of rfl d587_l0_ok
private theorem st_2270_ok : ∃ st mv, certSigmaS1Tbl.get 2270 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2270) (mv := MD d587) rfl (checkSigmaMove_desub_of rfl d587_ok)

private def st_2271 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d754_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d754_tl_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 10 d754_tl = true := rfl
private def d755_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d755_tl_ok : checkDesubChildren certSigmaS1Tbl st_2271 (A0.setS 0 9) 1 F 4 d755_tl = true := rfl
private def d756_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]
private theorem d756_tl_ok : checkDesubChildren certSigmaS1Tbl st_2271 ((A0.setS 0 9).setP 1 3) 2 T 0 d756_tl = true := rfl
private def d756 : DesubTree := BS 2 d756_tl
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2271 ((A0.setS 0 9).setP 1 3) d756 = true := checkDesubTree_branchS_of rfl d756_tl_ok
private def d755_l3 : List DesubTree := d756 :: d755_tl
private theorem d755_l3_ok : checkDesubChildren certSigmaS1Tbl st_2271 (A0.setS 0 9) 1 F 3 d755_l3 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d757 : DesubTree := (DG 1 1)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2271 ((A0.setS 0 9).setP 1 2) d757 = true := rfl
private def d755_l2 : List DesubTree := d757 :: d755_l3
private theorem d755_l2_ok : checkDesubChildren certSigmaS1Tbl st_2271 (A0.setS 0 9) 1 F 2 d755_l2 = true := checkDesubChildren_cons_of d757_ok d755_l3_ok
private def d758 : DesubTree := (DG 1 1)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2271 ((A0.setS 0 9).setP 1 1) d758 = true := rfl
private def d755_l1 : List DesubTree := d758 :: d755_l2
private theorem d755_l1_ok : checkDesubChildren certSigmaS1Tbl st_2271 (A0.setS 0 9) 1 F 1 d755_l1 = true := checkDesubChildren_cons_of d758_ok d755_l2_ok
private def d759 : DesubTree := (DG 1 1)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2271 ((A0.setS 0 9).setP 1 0) d759 = true := rfl
private def d755_l0 : List DesubTree := d759 :: d755_l1
private theorem d755_l0_ok : checkDesubChildren certSigmaS1Tbl st_2271 (A0.setS 0 9) 1 F 0 d755_l0 = true := checkDesubChildren_cons_of d759_ok d755_l1_ok
private def d755 : DesubTree := BP 1 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 9) d755 = true := checkDesubTree_branchP_of rfl d755_l0_ok
private def d754_l9 : List DesubTree := d755 :: d754_tl
private theorem d754_l9_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 9 d754_l9 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d760 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 8) d760 = true := rfl
private def d754_l8 : List DesubTree := d760 :: d754_l9
private theorem d754_l8_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 8 d754_l8 = true := checkDesubChildren_cons_of d760_ok d754_l9_ok
private def d761 : DesubTree := (DL 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 7) d761 = true := rfl
private def d754_l7 : List DesubTree := d761 :: d754_l8
private theorem d754_l7_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 7 d754_l7 = true := checkDesubChildren_cons_of d761_ok d754_l8_ok
private def d762 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 6) d762 = true := rfl
private def d754_l6 : List DesubTree := d762 :: d754_l7
private theorem d754_l6_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 6 d754_l6 = true := checkDesubChildren_cons_of d762_ok d754_l7_ok
private def d763 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 5) d763 = true := rfl
private def d754_l5 : List DesubTree := d763 :: d754_l6
private theorem d754_l5_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 5 d754_l5 = true := checkDesubChildren_cons_of d763_ok d754_l6_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 4) d764 = true := rfl
private def d754_l4 : List DesubTree := d764 :: d754_l5
private theorem d754_l4_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 4 d754_l4 = true := checkDesubChildren_cons_of d764_ok d754_l5_ok
private def d765 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 3) d765 = true := rfl
private def d754_l3 : List DesubTree := d765 :: d754_l4
private theorem d754_l3_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 3 d754_l3 = true := checkDesubChildren_cons_of d765_ok d754_l4_ok
private def d766 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 2) d766 = true := rfl
private def d754_l2 : List DesubTree := d766 :: d754_l3
private theorem d754_l2_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 2 d754_l2 = true := checkDesubChildren_cons_of d766_ok d754_l3_ok
private def d767 : DesubTree := (DL 0)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 1) d767 = true := rfl
private def d754_l1 : List DesubTree := d767 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 1 d754_l1 = true := checkDesubChildren_cons_of d767_ok d754_l2_ok
private def d768 : DesubTree := (DL 0)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2271 (A0.setS 0 0) d768 = true := rfl
private def d754_l0 : List DesubTree := d768 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS1Tbl st_2271 A0 0 T 0 d754_l0 = true := checkDesubChildren_cons_of d768_ok d754_l1_ok
private def d754 : DesubTree := BS 0 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2271 A0 d754 = true := checkDesubTree_branchS_of rfl d754_l0_ok
private theorem st_2271_ok : ∃ st mv, certSigmaS1Tbl.get 2271 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2271) (mv := MD d754) rfl (checkSigmaMove_desub_of rfl d754_ok)

private def st_2272 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d769_tl : List DesubTree := [(BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d769_tl_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 10 d769_tl = true := rfl
private def d770_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d770_tl_ok : checkDesubChildren certSigmaS1Tbl st_2272 (A0.setS 0 9) 1 F 4 d770_tl = true := rfl
private def d771_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0)]
private theorem d771_tl_ok : checkDesubChildren certSigmaS1Tbl st_2272 ((A0.setS 0 9).setP 1 3) 2 T 0 d771_tl = true := rfl
private def d771 : DesubTree := BS 2 d771_tl
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2272 ((A0.setS 0 9).setP 1 3) d771 = true := checkDesubTree_branchS_of rfl d771_tl_ok
private def d770_l3 : List DesubTree := d771 :: d770_tl
private theorem d770_l3_ok : checkDesubChildren certSigmaS1Tbl st_2272 (A0.setS 0 9) 1 F 3 d770_l3 = true := checkDesubChildren_cons_of d771_ok d770_tl_ok
private def d772 : DesubTree := (DG 1 1)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2272 ((A0.setS 0 9).setP 1 2) d772 = true := rfl
private def d770_l2 : List DesubTree := d772 :: d770_l3
private theorem d770_l2_ok : checkDesubChildren certSigmaS1Tbl st_2272 (A0.setS 0 9) 1 F 2 d770_l2 = true := checkDesubChildren_cons_of d772_ok d770_l3_ok
private def d773 : DesubTree := (DG 1 1)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2272 ((A0.setS 0 9).setP 1 1) d773 = true := rfl
private def d770_l1 : List DesubTree := d773 :: d770_l2
private theorem d770_l1_ok : checkDesubChildren certSigmaS1Tbl st_2272 (A0.setS 0 9) 1 F 1 d770_l1 = true := checkDesubChildren_cons_of d773_ok d770_l2_ok
private def d774 : DesubTree := (DG 1 1)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2272 ((A0.setS 0 9).setP 1 0) d774 = true := rfl
private def d770_l0 : List DesubTree := d774 :: d770_l1
private theorem d770_l0_ok : checkDesubChildren certSigmaS1Tbl st_2272 (A0.setS 0 9) 1 F 0 d770_l0 = true := checkDesubChildren_cons_of d774_ok d770_l1_ok
private def d770 : DesubTree := BP 1 d770_l0
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 9) d770 = true := checkDesubTree_branchP_of rfl d770_l0_ok
private def d769_l9 : List DesubTree := d770 :: d769_tl
private theorem d769_l9_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 9 d769_l9 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d775 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 8) d775 = true := rfl
private def d769_l8 : List DesubTree := d775 :: d769_l9
private theorem d769_l8_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 8 d769_l8 = true := checkDesubChildren_cons_of d775_ok d769_l9_ok
private def d776 : DesubTree := (DL 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 7) d776 = true := rfl
private def d769_l7 : List DesubTree := d776 :: d769_l8
private theorem d769_l7_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 7 d769_l7 = true := checkDesubChildren_cons_of d776_ok d769_l8_ok
private def d777 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1)])
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 6) d777 = true := rfl
private def d769_l6 : List DesubTree := d777 :: d769_l7
private theorem d769_l6_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 6 d769_l6 = true := checkDesubChildren_cons_of d777_ok d769_l7_ok
private def d778 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 5) d778 = true := rfl
private def d769_l5 : List DesubTree := d778 :: d769_l6
private theorem d769_l5_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 5 d769_l5 = true := checkDesubChildren_cons_of d778_ok d769_l6_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 4) d779 = true := rfl
private def d769_l4 : List DesubTree := d779 :: d769_l5
private theorem d769_l4_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 4 d769_l4 = true := checkDesubChildren_cons_of d779_ok d769_l5_ok
private def d780 : DesubTree := (BP 1 [(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 3) d780 = true := rfl
private def d769_l3 : List DesubTree := d780 :: d769_l4
private theorem d769_l3_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 3 d769_l3 = true := checkDesubChildren_cons_of d780_ok d769_l4_ok
private def d781 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1)])
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 2) d781 = true := rfl
private def d769_l2 : List DesubTree := d781 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 2 d769_l2 = true := checkDesubChildren_cons_of d781_ok d769_l3_ok
private def d782 : DesubTree := (DL 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 1) d782 = true := rfl
private def d769_l1 : List DesubTree := d782 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 1 d769_l1 = true := checkDesubChildren_cons_of d782_ok d769_l2_ok
private def d783 : DesubTree := (DL 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2272 (A0.setS 0 0) d783 = true := rfl
private def d769_l0 : List DesubTree := d783 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS1Tbl st_2272 A0 0 T 0 d769_l0 = true := checkDesubChildren_cons_of d783_ok d769_l1_ok
private def d769 : DesubTree := BS 0 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2272 A0 d769 = true := checkDesubTree_branchS_of rfl d769_l0_ok
private theorem st_2272_ok : ∃ st mv, certSigmaS1Tbl.get 2272 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2272) (mv := MD d769) rfl (checkSigmaMove_desub_of rfl d769_ok)

private def st_2273 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d784_tl : List DesubTree := [(DL 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 10 d784_tl = true := rfl
private def d785_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS1Tbl st_2273 (A0.setS 0 9) 1 F 4 d785_tl = true := rfl
private def d786_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS1Tbl st_2273 ((A0.setS 0 9).setP 1 3) 1 T 0 d786_tl = true := rfl
private def d786 : DesubTree := BS 1 d786_tl
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2273 ((A0.setS 0 9).setP 1 3) d786 = true := checkDesubTree_branchS_of rfl d786_tl_ok
private def d785_l3 : List DesubTree := d786 :: d785_tl
private theorem d785_l3_ok : checkDesubChildren certSigmaS1Tbl st_2273 (A0.setS 0 9) 1 F 3 d785_l3 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d787 : DesubTree := (DG 2 1)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2273 ((A0.setS 0 9).setP 1 2) d787 = true := rfl
private def d785_l2 : List DesubTree := d787 :: d785_l3
private theorem d785_l2_ok : checkDesubChildren certSigmaS1Tbl st_2273 (A0.setS 0 9) 1 F 2 d785_l2 = true := checkDesubChildren_cons_of d787_ok d785_l3_ok
private def d788 : DesubTree := (DG 2 1)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2273 ((A0.setS 0 9).setP 1 1) d788 = true := rfl
private def d785_l1 : List DesubTree := d788 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS1Tbl st_2273 (A0.setS 0 9) 1 F 1 d785_l1 = true := checkDesubChildren_cons_of d788_ok d785_l2_ok
private def d789 : DesubTree := (DG 2 1)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2273 ((A0.setS 0 9).setP 1 0) d789 = true := rfl
private def d785_l0 : List DesubTree := d789 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS1Tbl st_2273 (A0.setS 0 9) 1 F 0 d785_l0 = true := checkDesubChildren_cons_of d789_ok d785_l1_ok
private def d785 : DesubTree := BP 1 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 9) d785 = true := checkDesubTree_branchP_of rfl d785_l0_ok
private def d784_l9 : List DesubTree := d785 :: d784_tl
private theorem d784_l9_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 9 d784_l9 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 8) d790 = true := rfl
private def d784_l8 : List DesubTree := d790 :: d784_l9
private theorem d784_l8_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 8 d784_l8 = true := checkDesubChildren_cons_of d790_ok d784_l9_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 7) d791 = true := rfl
private def d784_l7 : List DesubTree := d791 :: d784_l8
private theorem d784_l7_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 7 d784_l7 = true := checkDesubChildren_cons_of d791_ok d784_l8_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 6) d792 = true := rfl
private def d784_l6 : List DesubTree := d792 :: d784_l7
private theorem d784_l6_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 6 d784_l6 = true := checkDesubChildren_cons_of d792_ok d784_l7_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 5) d793 = true := rfl
private def d784_l5 : List DesubTree := d793 :: d784_l6
private theorem d784_l5_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 5 d784_l5 = true := checkDesubChildren_cons_of d793_ok d784_l6_ok
private def d794 : DesubTree := (DL 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 4) d794 = true := rfl
private def d784_l4 : List DesubTree := d794 :: d784_l5
private theorem d784_l4_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 4 d784_l4 = true := checkDesubChildren_cons_of d794_ok d784_l5_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 3) d795 = true := rfl
private def d784_l3 : List DesubTree := d795 :: d784_l4
private theorem d784_l3_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 3 d784_l3 = true := checkDesubChildren_cons_of d795_ok d784_l4_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 2) d796 = true := rfl
private def d784_l2 : List DesubTree := d796 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 2 d784_l2 = true := checkDesubChildren_cons_of d796_ok d784_l3_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 1) d797 = true := rfl
private def d784_l1 : List DesubTree := d797 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 1 d784_l1 = true := checkDesubChildren_cons_of d797_ok d784_l2_ok
private def d798 : DesubTree := (DL 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2273 (A0.setS 0 0) d798 = true := rfl
private def d784_l0 : List DesubTree := d798 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS1Tbl st_2273 A0 0 T 0 d784_l0 = true := checkDesubChildren_cons_of d798_ok d784_l1_ok
private def d784 : DesubTree := BS 0 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2273 A0 d784 = true := checkDesubTree_branchS_of rfl d784_l0_ok
private theorem st_2273_ok : ∃ st mv, certSigmaS1Tbl.get 2273 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2273) (mv := MD d784) rfl (checkSigmaMove_desub_of rfl d784_ok)

private def st_2274 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d799_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS1Tbl st_2274 A0 0 T 0 d799_tl = true := rfl
private def d799 : DesubTree := BS 0 d799_tl
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2274 A0 d799 = true := checkDesubTree_branchS_of rfl d799_tl_ok
private theorem st_2274_ok : ∃ st mv, certSigmaS1Tbl.get 2274 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2274) (mv := MD d799) rfl (checkSigmaMove_desub_of rfl d799_ok)

private def st_2275 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def d800_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d800_tl_ok : checkDesubChildren certSigmaS1Tbl st_2275 A0 0 T 0 d800_tl = true := rfl
private def d800 : DesubTree := BS 0 d800_tl
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2275 A0 d800 = true := checkDesubTree_branchS_of rfl d800_tl_ok
private theorem st_2275_ok : ∃ st mv, certSigmaS1Tbl.get 2275 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2275) (mv := MD d800) rfl (checkSigmaMove_desub_of rfl d800_ok)

private def sl12 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 2276 sl12 = true := rfl

private def st_2277 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 7)
private def d801_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d801_tl_ok : checkDesubChildren certSigmaS1Tbl st_2277 A0 2 T 2 d801_tl = true := rfl
private def d802_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d802_tl_ok : checkDesubChildren certSigmaS1Tbl st_2277 (A0.setS 2 1) 0 F 4 d802_tl = true := rfl
private def d803_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0)]
private theorem d803_tl_ok : checkDesubChildren certSigmaS1Tbl st_2277 ((A0.setS 2 1).setP 0 3) 1 T 0 d803_tl = true := rfl
private def d803 : DesubTree := BS 1 d803_tl
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2277 ((A0.setS 2 1).setP 0 3) d803 = true := checkDesubTree_branchS_of rfl d803_tl_ok
private def d802_l3 : List DesubTree := d803 :: d802_tl
private theorem d802_l3_ok : checkDesubChildren certSigmaS1Tbl st_2277 (A0.setS 2 1) 0 F 3 d802_l3 = true := checkDesubChildren_cons_of d803_ok d802_tl_ok
private def d804 : DesubTree := (DR 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2277 ((A0.setS 2 1).setP 0 2) d804 = true := rfl
private def d802_l2 : List DesubTree := d804 :: d802_l3
private theorem d802_l2_ok : checkDesubChildren certSigmaS1Tbl st_2277 (A0.setS 2 1) 0 F 2 d802_l2 = true := checkDesubChildren_cons_of d804_ok d802_l3_ok
private def d805 : DesubTree := (DG 3 0)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2277 ((A0.setS 2 1).setP 0 1) d805 = true := rfl
private def d802_l1 : List DesubTree := d805 :: d802_l2
private theorem d802_l1_ok : checkDesubChildren certSigmaS1Tbl st_2277 (A0.setS 2 1) 0 F 1 d802_l1 = true := checkDesubChildren_cons_of d805_ok d802_l2_ok
private def d806 : DesubTree := (DR 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2277 ((A0.setS 2 1).setP 0 0) d806 = true := rfl
private def d802_l0 : List DesubTree := d806 :: d802_l1
private theorem d802_l0_ok : checkDesubChildren certSigmaS1Tbl st_2277 (A0.setS 2 1) 0 F 0 d802_l0 = true := checkDesubChildren_cons_of d806_ok d802_l1_ok
private def d802 : DesubTree := BP 0 d802_l0
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2277 (A0.setS 2 1) d802 = true := checkDesubTree_branchP_of rfl d802_l0_ok
private def d801_l1 : List DesubTree := d802 :: d801_tl
private theorem d801_l1_ok : checkDesubChildren certSigmaS1Tbl st_2277 A0 2 T 1 d801_l1 = true := checkDesubChildren_cons_of d802_ok d801_tl_ok
private def d807 : DesubTree := (DL 8)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2277 (A0.setS 2 0) d807 = true := rfl
private def d801_l0 : List DesubTree := d807 :: d801_l1
private theorem d801_l0_ok : checkDesubChildren certSigmaS1Tbl st_2277 A0 2 T 0 d801_l0 = true := checkDesubChildren_cons_of d807_ok d801_l1_ok
private def d801 : DesubTree := BS 2 d801_l0
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2277 A0 d801 = true := checkDesubTree_branchS_of rfl d801_l0_ok
private theorem st_2277_ok : ∃ st mv, certSigmaS1Tbl.get 2277 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2277) (mv := MD d801) rfl (checkSigmaMove_desub_of rfl d801_ok)

private def st_2278 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d808_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d808_tl_ok : checkDesubChildren certSigmaS1Tbl st_2278 A0 0 F 2 d808_tl = true := rfl
private def d809 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2278 (A0.setP 0 1) d809 = true := rfl
private def d808_l1 : List DesubTree := d809 :: d808_tl
private theorem d808_l1_ok : checkDesubChildren certSigmaS1Tbl st_2278 A0 0 F 1 d808_l1 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d810 : DesubTree := (DR 0)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2278 (A0.setP 0 0) d810 = true := rfl
private def d808_l0 : List DesubTree := d810 :: d808_l1
private theorem d808_l0_ok : checkDesubChildren certSigmaS1Tbl st_2278 A0 0 F 0 d808_l0 = true := checkDesubChildren_cons_of d810_ok d808_l1_ok
private def d808 : DesubTree := BP 0 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2278 A0 d808 = true := checkDesubTree_branchP_of rfl d808_l0_ok
private theorem st_2278_ok : ∃ st mv, certSigmaS1Tbl.get 2278 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2278) (mv := MD d808) rfl (checkSigmaMove_desub_of rfl d808_ok)

private def st_2279 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d811_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d811_tl_ok : checkDesubChildren certSigmaS1Tbl st_2279 A0 0 F 2 d811_tl = true := rfl
private def d812 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2279 (A0.setP 0 1) d812 = true := rfl
private def d811_l1 : List DesubTree := d812 :: d811_tl
private theorem d811_l1_ok : checkDesubChildren certSigmaS1Tbl st_2279 A0 0 F 1 d811_l1 = true := checkDesubChildren_cons_of d812_ok d811_tl_ok
private def d813 : DesubTree := (DR 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2279 (A0.setP 0 0) d813 = true := rfl
private def d811_l0 : List DesubTree := d813 :: d811_l1
private theorem d811_l0_ok : checkDesubChildren certSigmaS1Tbl st_2279 A0 0 F 0 d811_l0 = true := checkDesubChildren_cons_of d813_ok d811_l1_ok
private def d811 : DesubTree := BP 0 d811_l0
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2279 A0 d811 = true := checkDesubTree_branchP_of rfl d811_l0_ok
private theorem st_2279_ok : ∃ st mv, certSigmaS1Tbl.get 2279 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2279) (mv := MD d811) rfl (checkSigmaMove_desub_of rfl d811_ok)

private def st_2280 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 15)
private def d814_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 6 d814_tl = true := rfl
private def d815 : DesubTree := (DL 6)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 5) d815 = true := rfl
private def d814_l5 : List DesubTree := d815 :: d814_tl
private theorem d814_l5_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 5 d814_l5 = true := checkDesubChildren_cons_of d815_ok d814_tl_ok
private def d816 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 4) d816 = true := rfl
private def d814_l4 : List DesubTree := d816 :: d814_l5
private theorem d814_l4_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 4 d814_l4 = true := checkDesubChildren_cons_of d816_ok d814_l5_ok
private def d817 : DesubTree := (DL 6)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 3) d817 = true := rfl
private def d814_l3 : List DesubTree := d817 :: d814_l4
private theorem d814_l3_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 3 d814_l3 = true := checkDesubChildren_cons_of d817_ok d814_l4_ok
private def d818 : DesubTree := (DL 6)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 2) d818 = true := rfl
private def d814_l2 : List DesubTree := d818 :: d814_l3
private theorem d814_l2_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 2 d814_l2 = true := checkDesubChildren_cons_of d818_ok d814_l3_ok
private def d819_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS1Tbl st_2280 (A0.setS 2 1) 0 F 4 d819_tl = true := rfl
private def d820_tl : List DesubTree := [(DG 0 0)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 10 d820_tl = true := rfl
private def d821_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d821_tl_ok : checkDesubChildren certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) 1 F 4 d821_tl = true := rfl
private def d822_tl : List DesubTree := [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]
private theorem d822_tl_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 1 3) 0 T 0 d822_tl = true := rfl
private def d822 : DesubTree := BS 0 d822_tl
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2280 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 1 3) d822 = true := checkDesubTree_branchS_of rfl d822_tl_ok
private def d821_l3 : List DesubTree := d822 :: d821_tl
private theorem d821_l3_ok : checkDesubChildren certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) 1 F 3 d821_l3 = true := checkDesubChildren_cons_of d822_ok d821_tl_ok
private def d823 : DesubTree := (DG 4 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2280 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 1 2) d823 = true := rfl
private def d821_l2 : List DesubTree := d823 :: d821_l3
private theorem d821_l2_ok : checkDesubChildren certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) 1 F 2 d821_l2 = true := checkDesubChildren_cons_of d823_ok d821_l3_ok
private def d824 : DesubTree := (DG 4 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2280 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 1 1) d824 = true := rfl
private def d821_l1 : List DesubTree := d824 :: d821_l2
private theorem d821_l1_ok : checkDesubChildren certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) 1 F 1 d821_l1 = true := checkDesubChildren_cons_of d824_ok d821_l2_ok
private def d825 : DesubTree := (DG 4 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2280 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 1 0) d825 = true := rfl
private def d821_l0 : List DesubTree := d825 :: d821_l1
private theorem d821_l0_ok : checkDesubChildren certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) 1 F 0 d821_l0 = true := checkDesubChildren_cons_of d825_ok d821_l1_ok
private def d821 : DesubTree := BP 1 d821_l0
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 9) d821 = true := checkDesubTree_branchP_of rfl d821_l0_ok
private def d820_l9 : List DesubTree := d821 :: d820_tl
private theorem d820_l9_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 9 d820_l9 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d826 : DesubTree := (DG 0 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 8) d826 = true := rfl
private def d820_l8 : List DesubTree := d826 :: d820_l9
private theorem d820_l8_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 8 d820_l8 = true := checkDesubChildren_cons_of d826_ok d820_l9_ok
private def d827 : DesubTree := (DG 0 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 7) d827 = true := rfl
private def d820_l7 : List DesubTree := d827 :: d820_l8
private theorem d820_l7_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 7 d820_l7 = true := checkDesubChildren_cons_of d827_ok d820_l8_ok
private def d828 : DesubTree := (DG 0 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 6) d828 = true := rfl
private def d820_l6 : List DesubTree := d828 :: d820_l7
private theorem d820_l6_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 6 d820_l6 = true := checkDesubChildren_cons_of d828_ok d820_l7_ok
private def d829 : DesubTree := (DG 0 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 5) d829 = true := rfl
private def d820_l5 : List DesubTree := d829 :: d820_l6
private theorem d820_l5_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 5 d820_l5 = true := checkDesubChildren_cons_of d829_ok d820_l6_ok
private def d830 : DesubTree := (DG 0 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 4) d830 = true := rfl
private def d820_l4 : List DesubTree := d830 :: d820_l5
private theorem d820_l4_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 4 d820_l4 = true := checkDesubChildren_cons_of d830_ok d820_l5_ok
private def d831 : DesubTree := (DG 0 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 3) d831 = true := rfl
private def d820_l3 : List DesubTree := d831 :: d820_l4
private theorem d820_l3_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 3 d820_l3 = true := checkDesubChildren_cons_of d831_ok d820_l4_ok
private def d832 : DesubTree := (DG 0 0)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 2) d832 = true := rfl
private def d820_l2 : List DesubTree := d832 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 2 d820_l2 = true := checkDesubChildren_cons_of d832_ok d820_l3_ok
private def d833 : DesubTree := (DG 0 0)
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 1) d833 = true := rfl
private def d820_l1 : List DesubTree := d833 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 1 d820_l1 = true := checkDesubChildren_cons_of d833_ok d820_l2_ok
private def d834 : DesubTree := (DG 0 0)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2280 (((A0.setS 2 1).setP 0 3).setS 1 0) d834 = true := rfl
private def d820_l0 : List DesubTree := d834 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) 1 T 0 d820_l0 = true := checkDesubChildren_cons_of d834_ok d820_l1_ok
private def d820 : DesubTree := BS 1 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 3) d820 = true := checkDesubTree_branchS_of rfl d820_l0_ok
private def d819_l3 : List DesubTree := d820 :: d819_tl
private theorem d819_l3_ok : checkDesubChildren certSigmaS1Tbl st_2280 (A0.setS 2 1) 0 F 3 d819_l3 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d835 : DesubTree := (DG 1 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 2) d835 = true := rfl
private def d819_l2 : List DesubTree := d835 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS1Tbl st_2280 (A0.setS 2 1) 0 F 2 d819_l2 = true := checkDesubChildren_cons_of d835_ok d819_l3_ok
private def d836 : DesubTree := (DG 1 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 1) d836 = true := rfl
private def d819_l1 : List DesubTree := d836 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS1Tbl st_2280 (A0.setS 2 1) 0 F 1 d819_l1 = true := checkDesubChildren_cons_of d836_ok d819_l2_ok
private def d837 : DesubTree := (DG 1 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2280 ((A0.setS 2 1).setP 0 0) d837 = true := rfl
private def d819_l0 : List DesubTree := d837 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS1Tbl st_2280 (A0.setS 2 1) 0 F 0 d819_l0 = true := checkDesubChildren_cons_of d837_ok d819_l1_ok
private def d819 : DesubTree := BP 0 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 1) d819 = true := checkDesubTree_branchP_of rfl d819_l0_ok
private def d814_l1 : List DesubTree := d819 :: d814_l2
private theorem d814_l1_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 1 d814_l1 = true := checkDesubChildren_cons_of d819_ok d814_l2_ok
private def d838 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2280 (A0.setS 2 0) d838 = true := rfl
private def d814_l0 : List DesubTree := d838 :: d814_l1
private theorem d814_l0_ok : checkDesubChildren certSigmaS1Tbl st_2280 A0 2 T 0 d814_l0 = true := checkDesubChildren_cons_of d838_ok d814_l1_ok
private def d814 : DesubTree := BS 2 d814_l0
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2280 A0 d814 = true := checkDesubTree_branchS_of rfl d814_l0_ok
private theorem st_2280_ok : ∃ st mv, certSigmaS1Tbl.get 2280 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2280) (mv := MD d814) rfl (checkSigmaMove_desub_of rfl d814_ok)

private def st_2281 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d839_tl : List DesubTree := [(DL 0)]
private theorem d839_tl_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 10 d839_tl = true := rfl
private def d840_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d840_tl_ok : checkDesubChildren certSigmaS1Tbl st_2281 (A0.setS 0 9) 1 F 4 d840_tl = true := rfl
private def d841_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d841_tl_ok : checkDesubChildren certSigmaS1Tbl st_2281 ((A0.setS 0 9).setP 1 3) 1 T 0 d841_tl = true := rfl
private def d841 : DesubTree := BS 1 d841_tl
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2281 ((A0.setS 0 9).setP 1 3) d841 = true := checkDesubTree_branchS_of rfl d841_tl_ok
private def d840_l3 : List DesubTree := d841 :: d840_tl
private theorem d840_l3_ok : checkDesubChildren certSigmaS1Tbl st_2281 (A0.setS 0 9) 1 F 3 d840_l3 = true := checkDesubChildren_cons_of d841_ok d840_tl_ok
private def d842 : DesubTree := (DG 2 1)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2281 ((A0.setS 0 9).setP 1 2) d842 = true := rfl
private def d840_l2 : List DesubTree := d842 :: d840_l3
private theorem d840_l2_ok : checkDesubChildren certSigmaS1Tbl st_2281 (A0.setS 0 9) 1 F 2 d840_l2 = true := checkDesubChildren_cons_of d842_ok d840_l3_ok
private def d843 : DesubTree := (DG 2 1)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2281 ((A0.setS 0 9).setP 1 1) d843 = true := rfl
private def d840_l1 : List DesubTree := d843 :: d840_l2
private theorem d840_l1_ok : checkDesubChildren certSigmaS1Tbl st_2281 (A0.setS 0 9) 1 F 1 d840_l1 = true := checkDesubChildren_cons_of d843_ok d840_l2_ok
private def d844 : DesubTree := (DG 2 1)
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2281 ((A0.setS 0 9).setP 1 0) d844 = true := rfl
private def d840_l0 : List DesubTree := d844 :: d840_l1
private theorem d840_l0_ok : checkDesubChildren certSigmaS1Tbl st_2281 (A0.setS 0 9) 1 F 0 d840_l0 = true := checkDesubChildren_cons_of d844_ok d840_l1_ok
private def d840 : DesubTree := BP 1 d840_l0
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 9) d840 = true := checkDesubTree_branchP_of rfl d840_l0_ok
private def d839_l9 : List DesubTree := d840 :: d839_tl
private theorem d839_l9_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 9 d839_l9 = true := checkDesubChildren_cons_of d840_ok d839_tl_ok
private def d845 : DesubTree := (DL 0)
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 8) d845 = true := rfl
private def d839_l8 : List DesubTree := d845 :: d839_l9
private theorem d839_l8_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 8 d839_l8 = true := checkDesubChildren_cons_of d845_ok d839_l9_ok
private def d846 : DesubTree := (DL 0)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 7) d846 = true := rfl
private def d839_l7 : List DesubTree := d846 :: d839_l8
private theorem d839_l7_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 7 d839_l7 = true := checkDesubChildren_cons_of d846_ok d839_l8_ok
private def d847 : DesubTree := (DL 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 6) d847 = true := rfl
private def d839_l6 : List DesubTree := d847 :: d839_l7
private theorem d839_l6_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 6 d839_l6 = true := checkDesubChildren_cons_of d847_ok d839_l7_ok
private def d848 : DesubTree := (DL 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 5) d848 = true := rfl
private def d839_l5 : List DesubTree := d848 :: d839_l6
private theorem d839_l5_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 5 d839_l5 = true := checkDesubChildren_cons_of d848_ok d839_l6_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 4) d849 = true := rfl
private def d839_l4 : List DesubTree := d849 :: d839_l5
private theorem d839_l4_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 4 d839_l4 = true := checkDesubChildren_cons_of d849_ok d839_l5_ok
private def d850 : DesubTree := (DL 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 3) d850 = true := rfl
private def d839_l3 : List DesubTree := d850 :: d839_l4
private theorem d839_l3_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 3 d839_l3 = true := checkDesubChildren_cons_of d850_ok d839_l4_ok
private def d851 : DesubTree := (DL 0)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 2) d851 = true := rfl
private def d839_l2 : List DesubTree := d851 :: d839_l3
private theorem d839_l2_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 2 d839_l2 = true := checkDesubChildren_cons_of d851_ok d839_l3_ok
private def d852 : DesubTree := (DL 0)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 1) d852 = true := rfl
private def d839_l1 : List DesubTree := d852 :: d839_l2
private theorem d839_l1_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 1 d839_l1 = true := checkDesubChildren_cons_of d852_ok d839_l2_ok
private def d853 : DesubTree := (DL 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2281 (A0.setS 0 0) d853 = true := rfl
private def d839_l0 : List DesubTree := d853 :: d839_l1
private theorem d839_l0_ok : checkDesubChildren certSigmaS1Tbl st_2281 A0 0 T 0 d839_l0 = true := checkDesubChildren_cons_of d853_ok d839_l1_ok
private def d839 : DesubTree := BS 0 d839_l0
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2281 A0 d839 = true := checkDesubTree_branchS_of rfl d839_l0_ok
private theorem st_2281_ok : ∃ st mv, certSigmaS1Tbl.get 2281 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2281) (mv := MD d839) rfl (checkSigmaMove_desub_of rfl d839_ok)

private def st_2282 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def d854_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS1Tbl st_2282 A0 0 T 0 d854_tl = true := rfl
private def d854 : DesubTree := BS 0 d854_tl
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2282 A0 d854 = true := checkDesubTree_branchS_of rfl d854_tl_ok
private theorem st_2282_ok : ∃ st mv, certSigmaS1Tbl.get 2282 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2282) (mv := MD d854) rfl (checkSigmaMove_desub_of rfl d854_ok)

private def st_2283 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 7)
private def d855_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d855_tl_ok : checkDesubChildren certSigmaS1Tbl st_2283 A0 1 T 2 d855_tl = true := rfl
private def d856_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d856_tl_ok : checkDesubChildren certSigmaS1Tbl st_2283 (A0.setS 1 1) 0 F 4 d856_tl = true := rfl
private def d857_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d857_tl_ok : checkDesubChildren certSigmaS1Tbl st_2283 ((A0.setS 1 1).setP 0 3) 2 T 0 d857_tl = true := rfl
private def d857 : DesubTree := BS 2 d857_tl
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2283 ((A0.setS 1 1).setP 0 3) d857 = true := checkDesubTree_branchS_of rfl d857_tl_ok
private def d856_l3 : List DesubTree := d857 :: d856_tl
private theorem d856_l3_ok : checkDesubChildren certSigmaS1Tbl st_2283 (A0.setS 1 1) 0 F 3 d856_l3 = true := checkDesubChildren_cons_of d857_ok d856_tl_ok
private def d858 : DesubTree := (DR 0)
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2283 ((A0.setS 1 1).setP 0 2) d858 = true := rfl
private def d856_l2 : List DesubTree := d858 :: d856_l3
private theorem d856_l2_ok : checkDesubChildren certSigmaS1Tbl st_2283 (A0.setS 1 1) 0 F 2 d856_l2 = true := checkDesubChildren_cons_of d858_ok d856_l3_ok
private def d859 : DesubTree := (DG 2 0)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2283 ((A0.setS 1 1).setP 0 1) d859 = true := rfl
private def d856_l1 : List DesubTree := d859 :: d856_l2
private theorem d856_l1_ok : checkDesubChildren certSigmaS1Tbl st_2283 (A0.setS 1 1) 0 F 1 d856_l1 = true := checkDesubChildren_cons_of d859_ok d856_l2_ok
private def d860 : DesubTree := (DR 0)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2283 ((A0.setS 1 1).setP 0 0) d860 = true := rfl
private def d856_l0 : List DesubTree := d860 :: d856_l1
private theorem d856_l0_ok : checkDesubChildren certSigmaS1Tbl st_2283 (A0.setS 1 1) 0 F 0 d856_l0 = true := checkDesubChildren_cons_of d860_ok d856_l1_ok
private def d856 : DesubTree := BP 0 d856_l0
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2283 (A0.setS 1 1) d856 = true := checkDesubTree_branchP_of rfl d856_l0_ok
private def d855_l1 : List DesubTree := d856 :: d855_tl
private theorem d855_l1_ok : checkDesubChildren certSigmaS1Tbl st_2283 A0 1 T 1 d855_l1 = true := checkDesubChildren_cons_of d856_ok d855_tl_ok
private def d861 : DesubTree := (DL 4)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2283 (A0.setS 1 0) d861 = true := rfl
private def d855_l0 : List DesubTree := d861 :: d855_l1
private theorem d855_l0_ok : checkDesubChildren certSigmaS1Tbl st_2283 A0 1 T 0 d855_l0 = true := checkDesubChildren_cons_of d861_ok d855_l1_ok
private def d855 : DesubTree := BS 1 d855_l0
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2283 A0 d855 = true := checkDesubTree_branchS_of rfl d855_l0_ok
private theorem st_2283_ok : ∃ st mv, certSigmaS1Tbl.get 2283 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2283) (mv := MD d855) rfl (checkSigmaMove_desub_of rfl d855_ok)

private def st_2284 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d862_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d862_tl_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 6 d862_tl = true := rfl
private def d863 : DesubTree := (DL 6)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 5) d863 = true := rfl
private def d862_l5 : List DesubTree := d863 :: d862_tl
private theorem d862_l5_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 5 d862_l5 = true := checkDesubChildren_cons_of d863_ok d862_tl_ok
private def d864 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 4) d864 = true := rfl
private def d862_l4 : List DesubTree := d864 :: d862_l5
private theorem d862_l4_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 4 d862_l4 = true := checkDesubChildren_cons_of d864_ok d862_l5_ok
private def d865 : DesubTree := (DL 6)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 3) d865 = true := rfl
private def d862_l3 : List DesubTree := d865 :: d862_l4
private theorem d862_l3_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 3 d862_l3 = true := checkDesubChildren_cons_of d865_ok d862_l4_ok
private def d866 : DesubTree := (DL 6)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 2) d866 = true := rfl
private def d862_l2 : List DesubTree := d866 :: d862_l3
private theorem d862_l2_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 2 d862_l2 = true := checkDesubChildren_cons_of d866_ok d862_l3_ok
private def d867_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d867_tl_ok : checkDesubChildren certSigmaS1Tbl st_2284 (A0.setS 2 1) 0 F 4 d867_tl = true := rfl
private def d868_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]
private theorem d868_tl_ok : checkDesubChildren certSigmaS1Tbl st_2284 ((A0.setS 2 1).setP 0 3) 1 T 0 d868_tl = true := rfl
private def d868 : DesubTree := BS 1 d868_tl
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2284 ((A0.setS 2 1).setP 0 3) d868 = true := checkDesubTree_branchS_of rfl d868_tl_ok
private def d867_l3 : List DesubTree := d868 :: d867_tl
private theorem d867_l3_ok : checkDesubChildren certSigmaS1Tbl st_2284 (A0.setS 2 1) 0 F 3 d867_l3 = true := checkDesubChildren_cons_of d868_ok d867_tl_ok
private def d869 : DesubTree := (DG 2 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2284 ((A0.setS 2 1).setP 0 2) d869 = true := rfl
private def d867_l2 : List DesubTree := d869 :: d867_l3
private theorem d867_l2_ok : checkDesubChildren certSigmaS1Tbl st_2284 (A0.setS 2 1) 0 F 2 d867_l2 = true := checkDesubChildren_cons_of d869_ok d867_l3_ok
private def d870 : DesubTree := (DG 2 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2284 ((A0.setS 2 1).setP 0 1) d870 = true := rfl
private def d867_l1 : List DesubTree := d870 :: d867_l2
private theorem d867_l1_ok : checkDesubChildren certSigmaS1Tbl st_2284 (A0.setS 2 1) 0 F 1 d867_l1 = true := checkDesubChildren_cons_of d870_ok d867_l2_ok
private def d871 : DesubTree := (DG 2 0)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2284 ((A0.setS 2 1).setP 0 0) d871 = true := rfl
private def d867_l0 : List DesubTree := d871 :: d867_l1
private theorem d867_l0_ok : checkDesubChildren certSigmaS1Tbl st_2284 (A0.setS 2 1) 0 F 0 d867_l0 = true := checkDesubChildren_cons_of d871_ok d867_l1_ok
private def d867 : DesubTree := BP 0 d867_l0
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 1) d867 = true := checkDesubTree_branchP_of rfl d867_l0_ok
private def d862_l1 : List DesubTree := d867 :: d862_l2
private theorem d862_l1_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 1 d862_l1 = true := checkDesubChildren_cons_of d867_ok d862_l2_ok
private def d872 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])])
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2284 (A0.setS 2 0) d872 = true := rfl
private def d862_l0 : List DesubTree := d872 :: d862_l1
private theorem d862_l0_ok : checkDesubChildren certSigmaS1Tbl st_2284 A0 2 T 0 d862_l0 = true := checkDesubChildren_cons_of d872_ok d862_l1_ok
private def d862 : DesubTree := BS 2 d862_l0
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2284 A0 d862 = true := checkDesubTree_branchS_of rfl d862_l0_ok
private theorem st_2284_ok : ∃ st mv, certSigmaS1Tbl.get 2284 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2284) (mv := MD d862) rfl (checkSigmaMove_desub_of rfl d862_ok)

private def st_2285 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d873_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d873_tl_ok : checkDesubChildren certSigmaS1Tbl st_2285 A0 1 T 0 d873_tl = true := rfl
private def d873 : DesubTree := BS 1 d873_tl
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2285 A0 d873 = true := checkDesubTree_branchS_of rfl d873_tl_ok
private theorem st_2285_ok : ∃ st mv, certSigmaS1Tbl.get 2285 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2285) (mv := MD d873) rfl (checkSigmaMove_desub_of rfl d873_ok)

private def st_2286 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d874_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d874_tl_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 6 d874_tl = true := rfl
private def d875 : DesubTree := (DL 6)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 5) d875 = true := rfl
private def d874_l5 : List DesubTree := d875 :: d874_tl
private theorem d874_l5_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 5 d874_l5 = true := checkDesubChildren_cons_of d875_ok d874_tl_ok
private def d876 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 4) d876 = true := rfl
private def d874_l4 : List DesubTree := d876 :: d874_l5
private theorem d874_l4_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 4 d874_l4 = true := checkDesubChildren_cons_of d876_ok d874_l5_ok
private def d877 : DesubTree := (DL 6)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 3) d877 = true := rfl
private def d874_l3 : List DesubTree := d877 :: d874_l4
private theorem d874_l3_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 3 d874_l3 = true := checkDesubChildren_cons_of d877_ok d874_l4_ok
private def d878 : DesubTree := (DL 6)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 2) d878 = true := rfl
private def d874_l2 : List DesubTree := d878 :: d874_l3
private theorem d874_l2_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 2 d874_l2 = true := checkDesubChildren_cons_of d878_ok d874_l3_ok
private def d879_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS1Tbl st_2286 (A0.setS 2 1) 0 F 4 d879_tl = true := rfl
private def d880_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]
private theorem d880_tl_ok : checkDesubChildren certSigmaS1Tbl st_2286 ((A0.setS 2 1).setP 0 3) 1 T 0 d880_tl = true := rfl
private def d880 : DesubTree := BS 1 d880_tl
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2286 ((A0.setS 2 1).setP 0 3) d880 = true := checkDesubTree_branchS_of rfl d880_tl_ok
private def d879_l3 : List DesubTree := d880 :: d879_tl
private theorem d879_l3_ok : checkDesubChildren certSigmaS1Tbl st_2286 (A0.setS 2 1) 0 F 3 d879_l3 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 2 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2286 ((A0.setS 2 1).setP 0 2) d881 = true := rfl
private def d879_l2 : List DesubTree := d881 :: d879_l3
private theorem d879_l2_ok : checkDesubChildren certSigmaS1Tbl st_2286 (A0.setS 2 1) 0 F 2 d879_l2 = true := checkDesubChildren_cons_of d881_ok d879_l3_ok
private def d882 : DesubTree := (DG 2 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2286 ((A0.setS 2 1).setP 0 1) d882 = true := rfl
private def d879_l1 : List DesubTree := d882 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS1Tbl st_2286 (A0.setS 2 1) 0 F 1 d879_l1 = true := checkDesubChildren_cons_of d882_ok d879_l2_ok
private def d883 : DesubTree := (DG 2 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2286 ((A0.setS 2 1).setP 0 0) d883 = true := rfl
private def d879_l0 : List DesubTree := d883 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS1Tbl st_2286 (A0.setS 2 1) 0 F 0 d879_l0 = true := checkDesubChildren_cons_of d883_ok d879_l1_ok
private def d879 : DesubTree := BP 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 1) d879 = true := checkDesubTree_branchP_of rfl d879_l0_ok
private def d874_l1 : List DesubTree := d879 :: d874_l2
private theorem d874_l1_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 1 d874_l1 = true := checkDesubChildren_cons_of d879_ok d874_l2_ok
private def d884 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])])
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2286 (A0.setS 2 0) d884 = true := rfl
private def d874_l0 : List DesubTree := d884 :: d874_l1
private theorem d874_l0_ok : checkDesubChildren certSigmaS1Tbl st_2286 A0 2 T 0 d874_l0 = true := checkDesubChildren_cons_of d884_ok d874_l1_ok
private def d874 : DesubTree := BS 2 d874_l0
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2286 A0 d874 = true := checkDesubTree_branchS_of rfl d874_l0_ok
private theorem st_2286_ok : ∃ st mv, certSigmaS1Tbl.get 2286 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2286) (mv := MD d874) rfl (checkSigmaMove_desub_of rfl d874_ok)

theorem sigmaS1P32_ok :
    ∀ i, 2186 ≤ i → i < 2287 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2238
  · 
    by_cases h1 : i < 2211
    · 
      by_cases h2 : i < 2199
      · 
        by_cases h3 : i < 2193
        · 
          by_cases h4 : i < 2190
          · 
            by_cases h5 : i < 2187
            · exact (by omega : 2186 = i) ▸ st_2186_ok
            · 
              by_cases h6 : i < 2189
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2189; omega)
              · exact (by omega : 2189 = i) ▸ st_2189_ok
          · 
            by_cases h7 : i < 2191
            · exact (by omega : 2190 = i) ▸ st_2190_ok
            · 
              by_cases h8 : i < 2192
              · exact (by omega : 2191 = i) ▸ st_2191_ok
              · exact (by omega : 2192 = i) ▸ st_2192_ok
        · 
          by_cases h9 : i < 2196
          · 
            by_cases h10 : i < 2194
            · exact (by omega : 2193 = i) ▸ st_2193_ok
            · 
              by_cases h11 : i < 2195
              · exact (by omega : 2194 = i) ▸ st_2194_ok
              · exact (by omega : 2195 = i) ▸ st_2195_ok
          · 
            by_cases h12 : i < 2197
            · exact (by omega : 2196 = i) ▸ st_2196_ok
            · 
              by_cases h13 : i < 2198
              · exact (by omega : 2197 = i) ▸ st_2197_ok
              · exact (by omega : 2198 = i) ▸ st_2198_ok
      · 
        by_cases h14 : i < 2205
        · 
          by_cases h15 : i < 2202
          · 
            by_cases h16 : i < 2200
            · exact (by omega : 2199 = i) ▸ st_2199_ok
            · 
              by_cases h17 : i < 2201
              · exact (by omega : 2200 = i) ▸ st_2200_ok
              · exact (by omega : 2201 = i) ▸ st_2201_ok
          · 
            by_cases h18 : i < 2203
            · exact (by omega : 2202 = i) ▸ st_2202_ok
            · 
              by_cases h19 : i < 2204
              · exact (by omega : 2203 = i) ▸ st_2203_ok
              · exact (by omega : 2204 = i) ▸ st_2204_ok
        · 
          by_cases h20 : i < 2208
          · 
            by_cases h21 : i < 2206
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2206; omega)
            · 
              by_cases h22 : i < 2207
              · exact (by omega : 2206 = i) ▸ st_2206_ok
              · exact (by omega : 2207 = i) ▸ st_2207_ok
          · 
            by_cases h23 : i < 2209
            · exact (by omega : 2208 = i) ▸ st_2208_ok
            · 
              by_cases h24 : i < 2210
              · exact (by omega : 2209 = i) ▸ st_2209_ok
              · exact (by omega : 2210 = i) ▸ st_2210_ok
    · 
      by_cases h25 : i < 2225
      · 
        by_cases h26 : i < 2218
        · 
          by_cases h27 : i < 2215
          · 
            by_cases h28 : i < 2213
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2213; omega)
            · 
              by_cases h29 : i < 2214
              · exact (by omega : 2213 = i) ▸ st_2213_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2215; omega)
          · 
            by_cases h30 : i < 2216
            · exact (by omega : 2215 = i) ▸ st_2215_ok
            · 
              by_cases h31 : i < 2217
              · exact (by omega : 2216 = i) ▸ st_2216_ok
              · exact (by omega : 2217 = i) ▸ st_2217_ok
        · 
          by_cases h32 : i < 2221
          · 
            by_cases h33 : i < 2219
            · exact (by omega : 2218 = i) ▸ st_2218_ok
            · 
              by_cases h34 : i < 2220
              · exact (by omega : 2219 = i) ▸ st_2219_ok
              · exact (by omega : 2220 = i) ▸ st_2220_ok
          · 
            by_cases h35 : i < 2222
            · exact (by omega : 2221 = i) ▸ st_2221_ok
            · 
              by_cases h36 : i < 2224
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2224; omega)
              · exact (by omega : 2224 = i) ▸ st_2224_ok
      · 
        by_cases h37 : i < 2231
        · 
          by_cases h38 : i < 2228
          · 
            by_cases h39 : i < 2226
            · exact (by omega : 2225 = i) ▸ st_2225_ok
            · 
              by_cases h40 : i < 2227
              · exact (by omega : 2226 = i) ▸ st_2226_ok
              · exact (by omega : 2227 = i) ▸ st_2227_ok
          · 
            by_cases h41 : i < 2229
            · exact (by omega : 2228 = i) ▸ st_2228_ok
            · 
              by_cases h42 : i < 2230
              · exact (by omega : 2229 = i) ▸ st_2229_ok
              · exact (by omega : 2230 = i) ▸ st_2230_ok
        · 
          by_cases h43 : i < 2234
          · 
            by_cases h44 : i < 2232
            · exact (by omega : 2231 = i) ▸ st_2231_ok
            · 
              by_cases h45 : i < 2233
              · exact (by omega : 2232 = i) ▸ st_2232_ok
              · exact (by omega : 2233 = i) ▸ st_2233_ok
          · 
            by_cases h46 : i < 2236
            · 
              by_cases h47 : i < 2235
              · exact (by omega : 2234 = i) ▸ st_2234_ok
              · exact (by omega : 2235 = i) ▸ st_2235_ok
            · 
              by_cases h48 : i < 2237
              · exact (by omega : 2236 = i) ▸ st_2236_ok
              · exact (by omega : 2237 = i) ▸ st_2237_ok
  · 
    by_cases h49 : i < 2262
    · 
      by_cases h50 : i < 2250
      · 
        by_cases h51 : i < 2244
        · 
          by_cases h52 : i < 2241
          · 
            by_cases h53 : i < 2239
            · exact (by omega : 2238 = i) ▸ st_2238_ok
            · 
              by_cases h54 : i < 2240
              · exact (by omega : 2239 = i) ▸ st_2239_ok
              · exact (by omega : 2240 = i) ▸ st_2240_ok
          · 
            by_cases h55 : i < 2242
            · exact (by omega : 2241 = i) ▸ st_2241_ok
            · 
              by_cases h56 : i < 2243
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2243; omega)
              · exact (by omega : 2243 = i) ▸ st_2243_ok
        · 
          by_cases h57 : i < 2247
          · 
            by_cases h58 : i < 2245
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2245; omega)
            · 
              by_cases h59 : i < 2246
              · exact (by omega : 2245 = i) ▸ st_2245_ok
              · exact (by omega : 2246 = i) ▸ st_2246_ok
          · 
            by_cases h60 : i < 2248
            · exact (by omega : 2247 = i) ▸ st_2247_ok
            · 
              by_cases h61 : i < 2249
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2249; omega)
              · exact (by omega : 2249 = i) ▸ st_2249_ok
      · 
        by_cases h62 : i < 2256
        · 
          by_cases h63 : i < 2253
          · 
            by_cases h64 : i < 2251
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2251; omega)
            · 
              by_cases h65 : i < 2252
              · exact (by omega : 2251 = i) ▸ st_2251_ok
              · exact (by omega : 2252 = i) ▸ st_2252_ok
          · 
            by_cases h66 : i < 2254
            · exact (by omega : 2253 = i) ▸ st_2253_ok
            · 
              by_cases h67 : i < 2255
              · exact (by omega : 2254 = i) ▸ st_2254_ok
              · exact (by omega : 2255 = i) ▸ st_2255_ok
        · 
          by_cases h68 : i < 2259
          · 
            by_cases h69 : i < 2257
            · exact (by omega : 2256 = i) ▸ st_2256_ok
            · 
              by_cases h70 : i < 2258
              · exact (by omega : 2257 = i) ▸ st_2257_ok
              · exact (by omega : 2258 = i) ▸ st_2258_ok
          · 
            by_cases h71 : i < 2260
            · exact (by omega : 2259 = i) ▸ st_2259_ok
            · 
              by_cases h72 : i < 2261
              · exact (by omega : 2260 = i) ▸ st_2260_ok
              · exact (by omega : 2261 = i) ▸ st_2261_ok
    · 
      by_cases h73 : i < 2274
      · 
        by_cases h74 : i < 2268
        · 
          by_cases h75 : i < 2265
          · 
            by_cases h76 : i < 2263
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2263; omega)
            · 
              by_cases h77 : i < 2264
              · exact (by omega : 2263 = i) ▸ st_2263_ok
              · exact (by omega : 2264 = i) ▸ st_2264_ok
          · 
            by_cases h78 : i < 2266
            · exact (by omega : 2265 = i) ▸ st_2265_ok
            · 
              by_cases h79 : i < 2267
              · exact (by omega : 2266 = i) ▸ st_2266_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2268; omega)
        · 
          by_cases h80 : i < 2271
          · 
            by_cases h81 : i < 2269
            · exact (by omega : 2268 = i) ▸ st_2268_ok
            · 
              by_cases h82 : i < 2270
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2270; omega)
              · exact (by omega : 2270 = i) ▸ st_2270_ok
          · 
            by_cases h83 : i < 2272
            · exact (by omega : 2271 = i) ▸ st_2271_ok
            · 
              by_cases h84 : i < 2273
              · exact (by omega : 2272 = i) ▸ st_2272_ok
              · exact (by omega : 2273 = i) ▸ st_2273_ok
      · 
        by_cases h85 : i < 2280
        · 
          by_cases h86 : i < 2277
          · 
            by_cases h87 : i < 2275
            · exact (by omega : 2274 = i) ▸ st_2274_ok
            · 
              by_cases h88 : i < 2276
              · exact (by omega : 2275 = i) ▸ st_2275_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2277; omega)
          · 
            by_cases h89 : i < 2278
            · exact (by omega : 2277 = i) ▸ st_2277_ok
            · 
              by_cases h90 : i < 2279
              · exact (by omega : 2278 = i) ▸ st_2278_ok
              · exact (by omega : 2279 = i) ▸ st_2279_ok
        · 
          by_cases h91 : i < 2283
          · 
            by_cases h92 : i < 2281
            · exact (by omega : 2280 = i) ▸ st_2280_ok
            · 
              by_cases h93 : i < 2282
              · exact (by omega : 2281 = i) ▸ st_2281_ok
              · exact (by omega : 2282 = i) ▸ st_2282_ok
          · 
            by_cases h94 : i < 2285
            · 
              by_cases h95 : i < 2284
              · exact (by omega : 2283 = i) ▸ st_2283_ok
              · exact (by omega : 2284 = i) ▸ st_2284_ok
            · 
              by_cases h96 : i < 2286
              · exact (by omega : 2285 = i) ▸ st_2285_ok
              · exact (by omega : 2286 = i) ▸ st_2286_ok

end SigmaS1P32

end XYXAvoid
