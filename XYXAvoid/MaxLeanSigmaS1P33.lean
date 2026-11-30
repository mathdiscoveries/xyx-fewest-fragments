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
# Pure-Kernel `W_sigma` Verification Part 33 for `S1` (states 2287..2340)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P33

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

private def st_2287 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d0_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2287 A0 1 T 0 d0_tl = true := rfl
private def d0 : DesubTree := BS 1 d0_tl
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2287 A0 d0 = true := checkDesubTree_branchS_of rfl d0_tl_ok
private theorem st_2287_ok : ∃ st mv, certSigmaS1Tbl.get 2287 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2287) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2288 sl0 = true := rfl

private def st_2289 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d1_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl st_2289 A0 0 T 0 d1_tl = true := rfl
private def d1 : DesubTree := BS 0 d1_tl
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2289 A0 d1 = true := checkDesubTree_branchS_of rfl d1_tl_ok
private theorem st_2289_ok : ∃ st mv, certSigmaS1Tbl.get 2289 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2289) (mv := MD d1) rfl (checkSigmaMove_desub_of rfl d1_ok)

private def st_2290 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 7)
private def d2_tl : List DesubTree := [(DL 0)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 10 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d3_tl_ok : checkDesubChildren certSigmaS1Tbl st_2290 (A0.setS 0 9) 1 F 4 d3_tl = true := rfl
private def d4_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d4_tl_ok : checkDesubChildren certSigmaS1Tbl st_2290 ((A0.setS 0 9).setP 1 3) 1 T 0 d4_tl = true := rfl
private def d4 : DesubTree := BS 1 d4_tl
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2290 ((A0.setS 0 9).setP 1 3) d4 = true := checkDesubTree_branchS_of rfl d4_tl_ok
private def d3_l3 : List DesubTree := d4 :: d3_tl
private theorem d3_l3_ok : checkDesubChildren certSigmaS1Tbl st_2290 (A0.setS 0 9) 1 F 3 d3_l3 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d5 : DesubTree := (DG 2 1)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2290 ((A0.setS 0 9).setP 1 2) d5 = true := rfl
private def d3_l2 : List DesubTree := d5 :: d3_l3
private theorem d3_l2_ok : checkDesubChildren certSigmaS1Tbl st_2290 (A0.setS 0 9) 1 F 2 d3_l2 = true := checkDesubChildren_cons_of d5_ok d3_l3_ok
private def d6 : DesubTree := (DG 2 1)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2290 ((A0.setS 0 9).setP 1 1) d6 = true := rfl
private def d3_l1 : List DesubTree := d6 :: d3_l2
private theorem d3_l1_ok : checkDesubChildren certSigmaS1Tbl st_2290 (A0.setS 0 9) 1 F 1 d3_l1 = true := checkDesubChildren_cons_of d6_ok d3_l2_ok
private def d7 : DesubTree := (DG 2 1)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2290 ((A0.setS 0 9).setP 1 0) d7 = true := rfl
private def d3_l0 : List DesubTree := d7 :: d3_l1
private theorem d3_l0_ok : checkDesubChildren certSigmaS1Tbl st_2290 (A0.setS 0 9) 1 F 0 d3_l0 = true := checkDesubChildren_cons_of d7_ok d3_l1_ok
private def d3 : DesubTree := BP 1 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 9) d3 = true := checkDesubTree_branchP_of rfl d3_l0_ok
private def d2_l9 : List DesubTree := d3 :: d2_tl
private theorem d2_l9_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 9 d2_l9 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d8 : DesubTree := (DL 0)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 8) d8 = true := rfl
private def d2_l8 : List DesubTree := d8 :: d2_l9
private theorem d2_l8_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 8 d2_l8 = true := checkDesubChildren_cons_of d8_ok d2_l9_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 7) d9 = true := rfl
private def d2_l7 : List DesubTree := d9 :: d2_l8
private theorem d2_l7_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 7 d2_l7 = true := checkDesubChildren_cons_of d9_ok d2_l8_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 6) d10 = true := rfl
private def d2_l6 : List DesubTree := d10 :: d2_l7
private theorem d2_l6_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 6 d2_l6 = true := checkDesubChildren_cons_of d10_ok d2_l7_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 5) d11 = true := rfl
private def d2_l5 : List DesubTree := d11 :: d2_l6
private theorem d2_l5_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 5 d2_l5 = true := checkDesubChildren_cons_of d11_ok d2_l6_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 4) d12 = true := rfl
private def d2_l4 : List DesubTree := d12 :: d2_l5
private theorem d2_l4_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 4 d2_l4 = true := checkDesubChildren_cons_of d12_ok d2_l5_ok
private def d13 : DesubTree := (DL 0)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 3) d13 = true := rfl
private def d2_l3 : List DesubTree := d13 :: d2_l4
private theorem d2_l3_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 3 d2_l3 = true := checkDesubChildren_cons_of d13_ok d2_l4_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 2) d14 = true := rfl
private def d2_l2 : List DesubTree := d14 :: d2_l3
private theorem d2_l2_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 2 d2_l2 = true := checkDesubChildren_cons_of d14_ok d2_l3_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 1) d15 = true := rfl
private def d2_l1 : List DesubTree := d15 :: d2_l2
private theorem d2_l1_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 1 d2_l1 = true := checkDesubChildren_cons_of d15_ok d2_l2_ok
private def d16 : DesubTree := (DL 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2290 (A0.setS 0 0) d16 = true := rfl
private def d2_l0 : List DesubTree := d16 :: d2_l1
private theorem d2_l0_ok : checkDesubChildren certSigmaS1Tbl st_2290 A0 0 T 0 d2_l0 = true := checkDesubChildren_cons_of d16_ok d2_l1_ok
private def d2 : DesubTree := BS 0 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2290 A0 d2 = true := checkDesubTree_branchS_of rfl d2_l0_ok
private theorem st_2290_ok : ∃ st mv, certSigmaS1Tbl.get 2290 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2290) (mv := MD d2) rfl (checkSigmaMove_desub_of rfl d2_ok)

private def st_2291 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 3)
private def d17_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d17_tl_ok : checkDesubChildren certSigmaS1Tbl st_2291 A0 0 T 0 d17_tl = true := rfl
private def d17 : DesubTree := BS 0 d17_tl
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2291 A0 d17 = true := checkDesubTree_branchS_of rfl d17_tl_ok
private theorem st_2291_ok : ∃ st mv, certSigmaS1Tbl.get 2291 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2291) (mv := MD d17) rfl (checkSigmaMove_desub_of rfl d17_ok)

private def st_2292 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 7)
private def d18_tl : List DesubTree := [(DL 0)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 10 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl st_2292 (A0.setS 0 9) 1 F 4 d19_tl = true := rfl
private def d20_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d20_tl_ok : checkDesubChildren certSigmaS1Tbl st_2292 ((A0.setS 0 9).setP 1 3) 1 T 0 d20_tl = true := rfl
private def d20 : DesubTree := BS 1 d20_tl
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2292 ((A0.setS 0 9).setP 1 3) d20 = true := checkDesubTree_branchS_of rfl d20_tl_ok
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS1Tbl st_2292 (A0.setS 0 9) 1 F 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2292 ((A0.setS 0 9).setP 1 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS1Tbl st_2292 (A0.setS 0 9) 1 F 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2292 ((A0.setS 0 9).setP 1 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS1Tbl st_2292 (A0.setS 0 9) 1 F 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DG 2 1)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2292 ((A0.setS 0 9).setP 1 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS1Tbl st_2292 (A0.setS 0 9) 1 F 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BP 1 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 9) d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def d18_l9 : List DesubTree := d19 :: d18_tl
private theorem d18_l9_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 9 d18_l9 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 8) d24 = true := rfl
private def d18_l8 : List DesubTree := d24 :: d18_l9
private theorem d18_l8_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 8 d18_l8 = true := checkDesubChildren_cons_of d24_ok d18_l9_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 7) d25 = true := rfl
private def d18_l7 : List DesubTree := d25 :: d18_l8
private theorem d18_l7_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 7 d18_l7 = true := checkDesubChildren_cons_of d25_ok d18_l8_ok
private def d26 : DesubTree := (DL 0)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 6) d26 = true := rfl
private def d18_l6 : List DesubTree := d26 :: d18_l7
private theorem d18_l6_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 6 d18_l6 = true := checkDesubChildren_cons_of d26_ok d18_l7_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 5) d27 = true := rfl
private def d18_l5 : List DesubTree := d27 :: d18_l6
private theorem d18_l5_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 5 d18_l5 = true := checkDesubChildren_cons_of d27_ok d18_l6_ok
private def d28 : DesubTree := (DL 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 4) d28 = true := rfl
private def d18_l4 : List DesubTree := d28 :: d18_l5
private theorem d18_l4_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 4 d18_l4 = true := checkDesubChildren_cons_of d28_ok d18_l5_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 3) d29 = true := rfl
private def d18_l3 : List DesubTree := d29 :: d18_l4
private theorem d18_l3_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 3 d18_l3 = true := checkDesubChildren_cons_of d29_ok d18_l4_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 2) d30 = true := rfl
private def d18_l2 : List DesubTree := d30 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 2 d18_l2 = true := checkDesubChildren_cons_of d30_ok d18_l3_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 1) d31 = true := rfl
private def d18_l1 : List DesubTree := d31 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 1 d18_l1 = true := checkDesubChildren_cons_of d31_ok d18_l2_ok
private def d32 : DesubTree := (DL 0)
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2292 (A0.setS 0 0) d32 = true := rfl
private def d18_l0 : List DesubTree := d32 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS1Tbl st_2292 A0 0 T 0 d18_l0 = true := checkDesubChildren_cons_of d32_ok d18_l1_ok
private def d18 : DesubTree := BS 0 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2292 A0 d18 = true := checkDesubTree_branchS_of rfl d18_l0_ok
private theorem st_2292_ok : ∃ st mv, certSigmaS1Tbl.get 2292 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2292) (mv := MD d18) rfl (checkSigmaMove_desub_of rfl d18_ok)

private def st_2293 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d33_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS1Tbl st_2293 A0 0 T 0 d33_tl = true := rfl
private def d33 : DesubTree := BS 0 d33_tl
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2293 A0 d33 = true := checkDesubTree_branchS_of rfl d33_tl_ok
private theorem st_2293_ok : ∃ st mv, certSigmaS1Tbl.get 2293 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2293) (mv := MD d33) rfl (checkSigmaMove_desub_of rfl d33_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1924 0 0 0 0 [0,1,2])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2294 sl1 = true := rfl

private def st_2295 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d34_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl st_2295 A0 0 T 0 d34_tl = true := rfl
private def d34 : DesubTree := BS 0 d34_tl
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2295 A0 d34 = true := checkDesubTree_branchS_of rfl d34_tl_ok
private theorem st_2295_ok : ∃ st mv, certSigmaS1Tbl.get 2295 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2295) (mv := MD d34) rfl (checkSigmaMove_desub_of rfl d34_ok)

private def st_2296 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d35_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS1Tbl st_2296 A0 0 T 0 d35_tl = true := rfl
private def d35 : DesubTree := BS 0 d35_tl
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2296 A0 d35 = true := checkDesubTree_branchS_of rfl d35_tl_ok
private theorem st_2296_ok : ∃ st mv, certSigmaS1Tbl.get 2296 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2296) (mv := MD d35) rfl (checkSigmaMove_desub_of rfl d35_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2297 sl2 = true := rfl

private def st_2298 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 15)
private def d36_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 8 d36_tl = true := rfl
private def d37_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d37_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 7) 1 F 3 d37_tl = true := rfl
private def d38_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d38_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 5 d38_tl = true := rfl
private def d39 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 7).setP 1 2).setS 2 4) d39 = true := rfl
private def d38_l4 : List DesubTree := d39 :: d38_tl
private theorem d38_l4_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 4 d38_l4 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d40 : DesubTree := (DG 4 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 7).setP 1 2).setS 2 3) d40 = true := rfl
private def d38_l3 : List DesubTree := d40 :: d38_l4
private theorem d38_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 3 d38_l3 = true := checkDesubChildren_cons_of d40_ok d38_l4_ok
private def d41 : DesubTree := (DG 4 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 7).setP 1 2).setS 2 2) d41 = true := rfl
private def d38_l2 : List DesubTree := d41 :: d38_l3
private theorem d38_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 2 d38_l2 = true := checkDesubChildren_cons_of d41_ok d38_l3_ok
private def d42 : DesubTree := (DG 4 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 7).setP 1 2).setS 2 1) d42 = true := rfl
private def d38_l1 : List DesubTree := d42 :: d38_l2
private theorem d38_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 1 d38_l1 = true := checkDesubChildren_cons_of d42_ok d38_l2_ok
private def d43 : DesubTree := (DG 4 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 7).setP 1 2).setS 2 0) d43 = true := rfl
private def d38_l0 : List DesubTree := d43 :: d38_l1
private theorem d38_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) 2 T 0 d38_l0 = true := checkDesubChildren_cons_of d43_ok d38_l1_ok
private def d38 : DesubTree := BS 2 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 2) d38 = true := checkDesubTree_branchS_of rfl d38_l0_ok
private def d37_l2 : List DesubTree := d38 :: d37_tl
private theorem d37_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 7) 1 F 2 d37_l2 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d44 : DesubTree := (DG 0 1)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 1) d44 = true := rfl
private def d37_l1 : List DesubTree := d44 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 7) 1 F 1 d37_l1 = true := checkDesubChildren_cons_of d44_ok d37_l2_ok
private def d45 : DesubTree := (DG 0 1)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 7).setP 1 0) d45 = true := rfl
private def d37_l0 : List DesubTree := d45 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 7) 1 F 0 d37_l0 = true := checkDesubChildren_cons_of d45_ok d37_l1_ok
private def d37 : DesubTree := BP 1 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 7) d37 = true := checkDesubTree_branchP_of rfl d37_l0_ok
private def d36_l7 : List DesubTree := d37 :: d36_tl
private theorem d36_l7_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 7 d36_l7 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d46 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 6) d46 = true := rfl
private def d36_l6 : List DesubTree := d46 :: d36_l7
private theorem d36_l6_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 6 d36_l6 = true := checkDesubChildren_cons_of d46_ok d36_l7_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 5) d47 = true := rfl
private def d36_l5 : List DesubTree := d47 :: d36_l6
private theorem d36_l5_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 5 d36_l5 = true := checkDesubChildren_cons_of d47_ok d36_l6_ok
private def d48_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 4) 1 F 3 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d49_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 5 d49_tl = true := rfl
private def d50 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 4).setP 1 2).setS 2 4) d50 = true := rfl
private def d49_l4 : List DesubTree := d50 :: d49_tl
private theorem d49_l4_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 4 d49_l4 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 4 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 4).setP 1 2).setS 2 3) d51 = true := rfl
private def d49_l3 : List DesubTree := d51 :: d49_l4
private theorem d49_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 3 d49_l3 = true := checkDesubChildren_cons_of d51_ok d49_l4_ok
private def d52 : DesubTree := (DG 4 0)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 4).setP 1 2).setS 2 2) d52 = true := rfl
private def d49_l2 : List DesubTree := d52 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 2 d49_l2 = true := checkDesubChildren_cons_of d52_ok d49_l3_ok
private def d53 : DesubTree := (DG 4 0)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 4).setP 1 2).setS 2 1) d53 = true := rfl
private def d49_l1 : List DesubTree := d53 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 1 d49_l1 = true := checkDesubChildren_cons_of d53_ok d49_l2_ok
private def d54 : DesubTree := (DG 4 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 4).setP 1 2).setS 2 0) d54 = true := rfl
private def d49_l0 : List DesubTree := d54 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) 2 T 0 d49_l0 = true := checkDesubChildren_cons_of d54_ok d49_l1_ok
private def d49 : DesubTree := BS 2 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 2) d49 = true := checkDesubTree_branchS_of rfl d49_l0_ok
private def d48_l2 : List DesubTree := d49 :: d48_tl
private theorem d48_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 4) 1 F 2 d48_l2 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d55 : DesubTree := (DG 0 1)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 1) d55 = true := rfl
private def d48_l1 : List DesubTree := d55 :: d48_l2
private theorem d48_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 4) 1 F 1 d48_l1 = true := checkDesubChildren_cons_of d55_ok d48_l2_ok
private def d56 : DesubTree := (DG 0 1)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 4).setP 1 0) d56 = true := rfl
private def d48_l0 : List DesubTree := d56 :: d48_l1
private theorem d48_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 4) 1 F 0 d48_l0 = true := checkDesubChildren_cons_of d56_ok d48_l1_ok
private def d48 : DesubTree := BP 1 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 4) d48 = true := checkDesubTree_branchP_of rfl d48_l0_ok
private def d36_l4 : List DesubTree := d48 :: d36_l5
private theorem d36_l4_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 4 d36_l4 = true := checkDesubChildren_cons_of d48_ok d36_l5_ok
private def d57 : DesubTree := (DL 0)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 3) d57 = true := rfl
private def d36_l3 : List DesubTree := d57 :: d36_l4
private theorem d36_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 3 d36_l3 = true := checkDesubChildren_cons_of d57_ok d36_l4_ok
private def d58 : DesubTree := (DL 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 2) d58 = true := rfl
private def d36_l2 : List DesubTree := d58 :: d36_l3
private theorem d36_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 2 d36_l2 = true := checkDesubChildren_cons_of d58_ok d36_l3_ok
private def d59_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d59_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 1) 1 F 4 d59_tl = true := rfl
private def d60_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 3) 2 T 2 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 4 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 3) 1 T 0 d62_tl = true := rfl
private def d62 : DesubTree := BS 1 d62_tl
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2298 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 3) d62 = true := checkDesubTree_branchS_of rfl d62_tl_ok
private def d61_l3 : List DesubTree := d62 :: d61_tl
private theorem d61_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 3 d61_l3 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DG 1 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2298 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 2) d63 = true := rfl
private def d61_l2 : List DesubTree := d63 :: d61_l3
private theorem d61_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 2 d61_l2 = true := checkDesubChildren_cons_of d63_ok d61_l3_ok
private def d64 : DesubTree := (DG 1 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2298 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 1) d64 = true := rfl
private def d61_l1 : List DesubTree := d64 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 1 d61_l1 = true := checkDesubChildren_cons_of d64_ok d61_l2_ok
private def d65 : DesubTree := (DG 1 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2298 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 0) d65 = true := rfl
private def d61_l0 : List DesubTree := d65 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 0 d61_l0 = true := checkDesubChildren_cons_of d65_ok d61_l1_ok
private def d61 : DesubTree := BP 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 1) d61 = true := checkDesubTree_branchP_of rfl d61_l0_ok
private def d60_l1 : List DesubTree := d61 :: d60_tl
private theorem d60_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 3) 2 T 1 d60_l1 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d66 : DesubTree := (DG 4 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2298 (((A0.setS 0 1).setP 1 3).setS 2 0) d66 = true := rfl
private def d60_l0 : List DesubTree := d66 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 3) 2 T 0 d60_l0 = true := checkDesubChildren_cons_of d66_ok d60_l1_ok
private def d60 : DesubTree := BS 2 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 3) d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private def d59_l3 : List DesubTree := d60 :: d59_tl
private theorem d59_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 1) 1 F 3 d59_l3 = true := checkDesubChildren_cons_of d60_ok d59_tl_ok
private def d67 : DesubTree := (DG 0 1)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 2) d67 = true := rfl
private def d59_l2 : List DesubTree := d67 :: d59_l3
private theorem d59_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 1) 1 F 2 d59_l2 = true := checkDesubChildren_cons_of d67_ok d59_l3_ok
private def d68 : DesubTree := (DG 0 1)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 1) d68 = true := rfl
private def d59_l1 : List DesubTree := d68 :: d59_l2
private theorem d59_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 1) 1 F 1 d59_l1 = true := checkDesubChildren_cons_of d68_ok d59_l2_ok
private def d69 : DesubTree := (DG 0 1)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 1).setP 1 0) d69 = true := rfl
private def d59_l0 : List DesubTree := d69 :: d59_l1
private theorem d59_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 1) 1 F 0 d59_l0 = true := checkDesubChildren_cons_of d69_ok d59_l1_ok
private def d59 : DesubTree := BP 1 d59_l0
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 1) d59 = true := checkDesubTree_branchP_of rfl d59_l0_ok
private def d36_l1 : List DesubTree := d59 :: d36_l2
private theorem d36_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 1 d36_l1 = true := checkDesubChildren_cons_of d59_ok d36_l2_ok
private def d70_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d70_tl_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 6 d70_tl = true := rfl
private def d71 : DesubTree := (BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 5) d71 = true := rfl
private def d70_l5 : List DesubTree := d71 :: d70_tl
private theorem d70_l5_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 5 d70_l5 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d72 : DesubTree := (DG 0 1)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 4) d72 = true := rfl
private def d70_l4 : List DesubTree := d72 :: d70_l5
private theorem d70_l4_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 4 d70_l4 = true := checkDesubChildren_cons_of d72_ok d70_l5_ok
private def d73 : DesubTree := (DG 0 1)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 3) d73 = true := rfl
private def d70_l3 : List DesubTree := d73 :: d70_l4
private theorem d70_l3_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 3 d70_l3 = true := checkDesubChildren_cons_of d73_ok d70_l4_ok
private def d74 : DesubTree := (DG 0 1)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 2) d74 = true := rfl
private def d70_l2 : List DesubTree := d74 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 2 d70_l2 = true := checkDesubChildren_cons_of d74_ok d70_l3_ok
private def d75 : DesubTree := (DG 0 1)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 1) d75 = true := rfl
private def d70_l1 : List DesubTree := d75 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 1 d70_l1 = true := checkDesubChildren_cons_of d75_ok d70_l2_ok
private def d76 : DesubTree := (DG 0 1)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2298 ((A0.setS 0 0).setP 1 0) d76 = true := rfl
private def d70_l0 : List DesubTree := d76 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 (A0.setS 0 0) 1 F 0 d70_l0 = true := checkDesubChildren_cons_of d76_ok d70_l1_ok
private def d70 : DesubTree := BP 1 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2298 (A0.setS 0 0) d70 = true := checkDesubTree_branchP_of rfl d70_l0_ok
private def d36_l0 : List DesubTree := d70 :: d36_l1
private theorem d36_l0_ok : checkDesubChildren certSigmaS1Tbl st_2298 A0 0 T 0 d36_l0 = true := checkDesubChildren_cons_of d70_ok d36_l1_ok
private def d36 : DesubTree := BS 0 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2298 A0 d36 = true := checkDesubTree_branchS_of rfl d36_l0_ok
private theorem st_2298_ok : ∃ st mv, certSigmaS1Tbl.get 2298 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2298) (mv := MD d36) rfl (checkSigmaMove_desub_of rfl d36_ok)

private def st_2299 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d77_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS1Tbl st_2299 A0 0 T 2 d77_tl = true := rfl
private def d78_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS1Tbl st_2299 (A0.setS 0 1) 1 F 4 d78_tl = true := rfl
private def d79_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d79_tl_ok : checkDesubChildren certSigmaS1Tbl st_2299 ((A0.setS 0 1).setP 1 3) 1 T 0 d79_tl = true := rfl
private def d79 : DesubTree := BS 1 d79_tl
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2299 ((A0.setS 0 1).setP 1 3) d79 = true := checkDesubTree_branchS_of rfl d79_tl_ok
private def d78_l3 : List DesubTree := d79 :: d78_tl
private theorem d78_l3_ok : checkDesubChildren certSigmaS1Tbl st_2299 (A0.setS 0 1) 1 F 3 d78_l3 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DG 2 1)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2299 ((A0.setS 0 1).setP 1 2) d80 = true := rfl
private def d78_l2 : List DesubTree := d80 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS1Tbl st_2299 (A0.setS 0 1) 1 F 2 d78_l2 = true := checkDesubChildren_cons_of d80_ok d78_l3_ok
private def d81 : DesubTree := (DG 2 1)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2299 ((A0.setS 0 1).setP 1 1) d81 = true := rfl
private def d78_l1 : List DesubTree := d81 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS1Tbl st_2299 (A0.setS 0 1) 1 F 1 d78_l1 = true := checkDesubChildren_cons_of d81_ok d78_l2_ok
private def d82 : DesubTree := (DG 2 1)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2299 ((A0.setS 0 1).setP 1 0) d82 = true := rfl
private def d78_l0 : List DesubTree := d82 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS1Tbl st_2299 (A0.setS 0 1) 1 F 0 d78_l0 = true := checkDesubChildren_cons_of d82_ok d78_l1_ok
private def d78 : DesubTree := BP 1 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2299 (A0.setS 0 1) d78 = true := checkDesubTree_branchP_of rfl d78_l0_ok
private def d77_l1 : List DesubTree := d78 :: d77_tl
private theorem d77_l1_ok : checkDesubChildren certSigmaS1Tbl st_2299 A0 0 T 1 d77_l1 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2299 (A0.setS 0 0) d83 = true := rfl
private def d77_l0 : List DesubTree := d83 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS1Tbl st_2299 A0 0 T 0 d77_l0 = true := checkDesubChildren_cons_of d83_ok d77_l1_ok
private def d77 : DesubTree := BS 0 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2299 A0 d77 = true := checkDesubTree_branchS_of rfl d77_l0_ok
private theorem st_2299_ok : ∃ st mv, certSigmaS1Tbl.get 2299 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2299) (mv := MD d77) rfl (checkSigmaMove_desub_of rfl d77_ok)

private def st_2300 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T])] 7)
private def d84_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d84_tl_ok : checkDesubChildren certSigmaS1Tbl st_2300 A0 0 T 2 d84_tl = true := rfl
private def d85_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d85_tl_ok : checkDesubChildren certSigmaS1Tbl st_2300 (A0.setS 0 1) 1 F 4 d85_tl = true := rfl
private def d86_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS1Tbl st_2300 ((A0.setS 0 1).setP 1 3) 1 T 0 d86_tl = true := rfl
private def d86 : DesubTree := BS 1 d86_tl
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2300 ((A0.setS 0 1).setP 1 3) d86 = true := checkDesubTree_branchS_of rfl d86_tl_ok
private def d85_l3 : List DesubTree := d86 :: d85_tl
private theorem d85_l3_ok : checkDesubChildren certSigmaS1Tbl st_2300 (A0.setS 0 1) 1 F 3 d85_l3 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d87 : DesubTree := (DG 2 1)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2300 ((A0.setS 0 1).setP 1 2) d87 = true := rfl
private def d85_l2 : List DesubTree := d87 :: d85_l3
private theorem d85_l2_ok : checkDesubChildren certSigmaS1Tbl st_2300 (A0.setS 0 1) 1 F 2 d85_l2 = true := checkDesubChildren_cons_of d87_ok d85_l3_ok
private def d88 : DesubTree := (DG 2 1)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2300 ((A0.setS 0 1).setP 1 1) d88 = true := rfl
private def d85_l1 : List DesubTree := d88 :: d85_l2
private theorem d85_l1_ok : checkDesubChildren certSigmaS1Tbl st_2300 (A0.setS 0 1) 1 F 1 d85_l1 = true := checkDesubChildren_cons_of d88_ok d85_l2_ok
private def d89 : DesubTree := (DG 2 1)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2300 ((A0.setS 0 1).setP 1 0) d89 = true := rfl
private def d85_l0 : List DesubTree := d89 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS1Tbl st_2300 (A0.setS 0 1) 1 F 0 d85_l0 = true := checkDesubChildren_cons_of d89_ok d85_l1_ok
private def d85 : DesubTree := BP 1 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2300 (A0.setS 0 1) d85 = true := checkDesubTree_branchP_of rfl d85_l0_ok
private def d84_l1 : List DesubTree := d85 :: d84_tl
private theorem d84_l1_ok : checkDesubChildren certSigmaS1Tbl st_2300 A0 0 T 1 d84_l1 = true := checkDesubChildren_cons_of d85_ok d84_tl_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2300 (A0.setS 0 0) d90 = true := rfl
private def d84_l0 : List DesubTree := d90 :: d84_l1
private theorem d84_l0_ok : checkDesubChildren certSigmaS1Tbl st_2300 A0 0 T 0 d84_l0 = true := checkDesubChildren_cons_of d90_ok d84_l1_ok
private def d84 : DesubTree := BS 0 d84_l0
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2300 A0 d84 = true := checkDesubTree_branchS_of rfl d84_l0_ok
private theorem st_2300_ok : ∃ st mv, certSigmaS1Tbl.get 2300 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2300) (mv := MD d84) rfl (checkSigmaMove_desub_of rfl d84_ok)

private def st_2301 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T])] 7)
private def d91_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d91_tl_ok : checkDesubChildren certSigmaS1Tbl st_2301 A0 0 T 2 d91_tl = true := rfl
private def d92_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d92_tl_ok : checkDesubChildren certSigmaS1Tbl st_2301 (A0.setS 0 1) 1 F 4 d92_tl = true := rfl
private def d93_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d93_tl_ok : checkDesubChildren certSigmaS1Tbl st_2301 ((A0.setS 0 1).setP 1 3) 1 T 0 d93_tl = true := rfl
private def d93 : DesubTree := BS 1 d93_tl
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2301 ((A0.setS 0 1).setP 1 3) d93 = true := checkDesubTree_branchS_of rfl d93_tl_ok
private def d92_l3 : List DesubTree := d93 :: d92_tl
private theorem d92_l3_ok : checkDesubChildren certSigmaS1Tbl st_2301 (A0.setS 0 1) 1 F 3 d92_l3 = true := checkDesubChildren_cons_of d93_ok d92_tl_ok
private def d94 : DesubTree := (DG 2 1)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2301 ((A0.setS 0 1).setP 1 2) d94 = true := rfl
private def d92_l2 : List DesubTree := d94 :: d92_l3
private theorem d92_l2_ok : checkDesubChildren certSigmaS1Tbl st_2301 (A0.setS 0 1) 1 F 2 d92_l2 = true := checkDesubChildren_cons_of d94_ok d92_l3_ok
private def d95 : DesubTree := (DG 2 1)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2301 ((A0.setS 0 1).setP 1 1) d95 = true := rfl
private def d92_l1 : List DesubTree := d95 :: d92_l2
private theorem d92_l1_ok : checkDesubChildren certSigmaS1Tbl st_2301 (A0.setS 0 1) 1 F 1 d92_l1 = true := checkDesubChildren_cons_of d95_ok d92_l2_ok
private def d96 : DesubTree := (DG 2 1)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2301 ((A0.setS 0 1).setP 1 0) d96 = true := rfl
private def d92_l0 : List DesubTree := d96 :: d92_l1
private theorem d92_l0_ok : checkDesubChildren certSigmaS1Tbl st_2301 (A0.setS 0 1) 1 F 0 d92_l0 = true := checkDesubChildren_cons_of d96_ok d92_l1_ok
private def d92 : DesubTree := BP 1 d92_l0
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2301 (A0.setS 0 1) d92 = true := checkDesubTree_branchP_of rfl d92_l0_ok
private def d91_l1 : List DesubTree := d92 :: d91_tl
private theorem d91_l1_ok : checkDesubChildren certSigmaS1Tbl st_2301 A0 0 T 1 d91_l1 = true := checkDesubChildren_cons_of d92_ok d91_tl_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2301 (A0.setS 0 0) d97 = true := rfl
private def d91_l0 : List DesubTree := d97 :: d91_l1
private theorem d91_l0_ok : checkDesubChildren certSigmaS1Tbl st_2301 A0 0 T 0 d91_l0 = true := checkDesubChildren_cons_of d97_ok d91_l1_ok
private def d91 : DesubTree := BS 0 d91_l0
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2301 A0 d91 = true := checkDesubTree_branchS_of rfl d91_l0_ok
private theorem st_2301_ok : ∃ st mv, certSigmaS1Tbl.get 2301 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2301) (mv := MD d91) rfl (checkSigmaMove_desub_of rfl d91_ok)

private def st_2302 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d98_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d98_tl_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 7 d98_tl = true := rfl
private def d99 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 6) d99 = true := rfl
private def d98_l6 : List DesubTree := d99 :: d98_tl
private theorem d98_l6_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 6 d98_l6 = true := checkDesubChildren_cons_of d99_ok d98_tl_ok
private def d100 : DesubTree := (DL 3)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 5) d100 = true := rfl
private def d98_l5 : List DesubTree := d100 :: d98_l6
private theorem d98_l5_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 5 d98_l5 = true := checkDesubChildren_cons_of d100_ok d98_l6_ok
private def d101 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 4) d101 = true := rfl
private def d98_l4 : List DesubTree := d101 :: d98_l5
private theorem d98_l4_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 4 d98_l4 = true := checkDesubChildren_cons_of d101_ok d98_l5_ok
private def d102 : DesubTree := (DL 3)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 3) d102 = true := rfl
private def d98_l3 : List DesubTree := d102 :: d98_l4
private theorem d98_l3_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 3 d98_l3 = true := checkDesubChildren_cons_of d102_ok d98_l4_ok
private def d103 : DesubTree := (DL 3)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 2) d103 = true := rfl
private def d98_l2 : List DesubTree := d103 :: d98_l3
private theorem d98_l2_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 2 d98_l2 = true := checkDesubChildren_cons_of d103_ok d98_l3_ok
private def d104_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 1) 0 F 4 d104_tl = true := rfl
private def d105_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d105_tl_ok : checkDesubChildren certSigmaS1Tbl st_2302 ((A0.setS 1 1).setP 0 3) 2 T 0 d105_tl = true := rfl
private def d105 : DesubTree := BS 2 d105_tl
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 1).setP 0 3) d105 = true := checkDesubTree_branchS_of rfl d105_tl_ok
private def d104_l3 : List DesubTree := d105 :: d104_tl
private theorem d104_l3_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 1) 0 F 3 d104_l3 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d106 : DesubTree := (DG 1 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 1).setP 0 2) d106 = true := rfl
private def d104_l2 : List DesubTree := d106 :: d104_l3
private theorem d104_l2_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 1) 0 F 2 d104_l2 = true := checkDesubChildren_cons_of d106_ok d104_l3_ok
private def d107 : DesubTree := (DG 1 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 1).setP 0 1) d107 = true := rfl
private def d104_l1 : List DesubTree := d107 :: d104_l2
private theorem d104_l1_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 1) 0 F 1 d104_l1 = true := checkDesubChildren_cons_of d107_ok d104_l2_ok
private def d108 : DesubTree := (DG 1 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 1).setP 0 0) d108 = true := rfl
private def d104_l0 : List DesubTree := d108 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 1) 0 F 0 d104_l0 = true := checkDesubChildren_cons_of d108_ok d104_l1_ok
private def d104 : DesubTree := BP 0 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 1) d104 = true := checkDesubTree_branchP_of rfl d104_l0_ok
private def d98_l1 : List DesubTree := d104 :: d98_l2
private theorem d98_l1_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 1 d98_l1 = true := checkDesubChildren_cons_of d104_ok d98_l2_ok
private def d109_tl : List DesubTree := [(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d109_tl_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 0) 0 F 4 d109_tl = true := rfl
private def d110 : DesubTree := (DG 1 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 0).setP 0 3) d110 = true := rfl
private def d109_l3 : List DesubTree := d110 :: d109_tl
private theorem d109_l3_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 0) 0 F 3 d109_l3 = true := checkDesubChildren_cons_of d110_ok d109_tl_ok
private def d111 : DesubTree := (DG 1 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 0).setP 0 2) d111 = true := rfl
private def d109_l2 : List DesubTree := d111 :: d109_l3
private theorem d109_l2_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 0) 0 F 2 d109_l2 = true := checkDesubChildren_cons_of d111_ok d109_l3_ok
private def d112 : DesubTree := (DG 1 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 0).setP 0 1) d112 = true := rfl
private def d109_l1 : List DesubTree := d112 :: d109_l2
private theorem d109_l1_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 0) 0 F 1 d109_l1 = true := checkDesubChildren_cons_of d112_ok d109_l2_ok
private def d113 : DesubTree := (DG 1 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2302 ((A0.setS 1 0).setP 0 0) d113 = true := rfl
private def d109_l0 : List DesubTree := d113 :: d109_l1
private theorem d109_l0_ok : checkDesubChildren certSigmaS1Tbl st_2302 (A0.setS 1 0) 0 F 0 d109_l0 = true := checkDesubChildren_cons_of d113_ok d109_l1_ok
private def d109 : DesubTree := BP 0 d109_l0
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2302 (A0.setS 1 0) d109 = true := checkDesubTree_branchP_of rfl d109_l0_ok
private def d98_l0 : List DesubTree := d109 :: d98_l1
private theorem d98_l0_ok : checkDesubChildren certSigmaS1Tbl st_2302 A0 1 T 0 d98_l0 = true := checkDesubChildren_cons_of d109_ok d98_l1_ok
private def d98 : DesubTree := BS 1 d98_l0
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2302 A0 d98 = true := checkDesubTree_branchS_of rfl d98_l0_ok
private theorem st_2302_ok : ∃ st mv, certSigmaS1Tbl.get 2302 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2302) (mv := MD d98) rfl (checkSigmaMove_desub_of rfl d98_ok)

private def st_2303 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d114_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS1Tbl st_2303 A0 0 T 0 d114_tl = true := rfl
private def d114 : DesubTree := BS 0 d114_tl
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2303 A0 d114 = true := checkDesubTree_branchS_of rfl d114_tl_ok
private theorem st_2303_ok : ∃ st mv, certSigmaS1Tbl.get 2303 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2303) (mv := MD d114) rfl (checkSigmaMove_desub_of rfl d114_ok)

private def st_2304 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d115_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d115_tl_ok : checkDesubChildren certSigmaS1Tbl st_2304 A0 0 T 0 d115_tl = true := rfl
private def d115 : DesubTree := BS 0 d115_tl
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2304 A0 d115 = true := checkDesubTree_branchS_of rfl d115_tl_ok
private theorem st_2304_ok : ∃ st mv, certSigmaS1Tbl.get 2304 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2304) (mv := MD d115) rfl (checkSigmaMove_desub_of rfl d115_ok)

private def st_2305 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d116_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 7 d116_tl = true := rfl
private def d117 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 6) d117 = true := rfl
private def d116_l6 : List DesubTree := d117 :: d116_tl
private theorem d116_l6_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 6 d116_l6 = true := checkDesubChildren_cons_of d117_ok d116_tl_ok
private def d118 : DesubTree := (DL 3)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 5) d118 = true := rfl
private def d116_l5 : List DesubTree := d118 :: d116_l6
private theorem d116_l5_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 5 d116_l5 = true := checkDesubChildren_cons_of d118_ok d116_l6_ok
private def d119 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 4) d119 = true := rfl
private def d116_l4 : List DesubTree := d119 :: d116_l5
private theorem d116_l4_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 4 d116_l4 = true := checkDesubChildren_cons_of d119_ok d116_l5_ok
private def d120 : DesubTree := (DL 3)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 3) d120 = true := rfl
private def d116_l3 : List DesubTree := d120 :: d116_l4
private theorem d116_l3_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 3 d116_l3 = true := checkDesubChildren_cons_of d120_ok d116_l4_ok
private def d121 : DesubTree := (DL 3)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 2) d121 = true := rfl
private def d116_l2 : List DesubTree := d121 :: d116_l3
private theorem d116_l2_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 2 d116_l2 = true := checkDesubChildren_cons_of d121_ok d116_l3_ok
private def d122_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 1) 0 F 4 d122_tl = true := rfl
private def d123_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS1Tbl st_2305 ((A0.setS 1 1).setP 0 3) 2 T 0 d123_tl = true := rfl
private def d123 : DesubTree := BS 2 d123_tl
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 1).setP 0 3) d123 = true := checkDesubTree_branchS_of rfl d123_tl_ok
private def d122_l3 : List DesubTree := d123 :: d122_tl
private theorem d122_l3_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 1) 0 F 3 d122_l3 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d124 : DesubTree := (DG 1 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 1).setP 0 2) d124 = true := rfl
private def d122_l2 : List DesubTree := d124 :: d122_l3
private theorem d122_l2_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 1) 0 F 2 d122_l2 = true := checkDesubChildren_cons_of d124_ok d122_l3_ok
private def d125 : DesubTree := (DG 1 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 1).setP 0 1) d125 = true := rfl
private def d122_l1 : List DesubTree := d125 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 1) 0 F 1 d122_l1 = true := checkDesubChildren_cons_of d125_ok d122_l2_ok
private def d126 : DesubTree := (DG 1 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 1).setP 0 0) d126 = true := rfl
private def d122_l0 : List DesubTree := d126 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 1) 0 F 0 d122_l0 = true := checkDesubChildren_cons_of d126_ok d122_l1_ok
private def d122 : DesubTree := BP 0 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 1) d122 = true := checkDesubTree_branchP_of rfl d122_l0_ok
private def d116_l1 : List DesubTree := d122 :: d116_l2
private theorem d116_l1_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 1 d116_l1 = true := checkDesubChildren_cons_of d122_ok d116_l2_ok
private def d127_tl : List DesubTree := [(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d127_tl_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 0) 0 F 4 d127_tl = true := rfl
private def d128 : DesubTree := (DG 1 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 0).setP 0 3) d128 = true := rfl
private def d127_l3 : List DesubTree := d128 :: d127_tl
private theorem d127_l3_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 0) 0 F 3 d127_l3 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d129 : DesubTree := (DG 1 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 0).setP 0 2) d129 = true := rfl
private def d127_l2 : List DesubTree := d129 :: d127_l3
private theorem d127_l2_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 0) 0 F 2 d127_l2 = true := checkDesubChildren_cons_of d129_ok d127_l3_ok
private def d130 : DesubTree := (DG 1 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 0).setP 0 1) d130 = true := rfl
private def d127_l1 : List DesubTree := d130 :: d127_l2
private theorem d127_l1_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 0) 0 F 1 d127_l1 = true := checkDesubChildren_cons_of d130_ok d127_l2_ok
private def d131 : DesubTree := (DG 1 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2305 ((A0.setS 1 0).setP 0 0) d131 = true := rfl
private def d127_l0 : List DesubTree := d131 :: d127_l1
private theorem d127_l0_ok : checkDesubChildren certSigmaS1Tbl st_2305 (A0.setS 1 0) 0 F 0 d127_l0 = true := checkDesubChildren_cons_of d131_ok d127_l1_ok
private def d127 : DesubTree := BP 0 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2305 (A0.setS 1 0) d127 = true := checkDesubTree_branchP_of rfl d127_l0_ok
private def d116_l0 : List DesubTree := d127 :: d116_l1
private theorem d116_l0_ok : checkDesubChildren certSigmaS1Tbl st_2305 A0 1 T 0 d116_l0 = true := checkDesubChildren_cons_of d127_ok d116_l1_ok
private def d116 : DesubTree := BS 1 d116_l0
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2305 A0 d116 = true := checkDesubTree_branchS_of rfl d116_l0_ok
private theorem st_2305_ok : ∃ st mv, certSigmaS1Tbl.get 2305 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2305) (mv := MD d116) rfl (checkSigmaMove_desub_of rfl d116_ok)

private def st_2306 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d132_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS1Tbl st_2306 A0 0 T 0 d132_tl = true := rfl
private def d132 : DesubTree := BS 0 d132_tl
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2306 A0 d132 = true := checkDesubTree_branchS_of rfl d132_tl_ok
private theorem st_2306_ok : ∃ st mv, certSigmaS1Tbl.get 2306 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2306) (mv := MD d132) rfl (checkSigmaMove_desub_of rfl d132_ok)

private def st_2307 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d133_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS1Tbl st_2307 A0 0 T 0 d133_tl = true := rfl
private def d133 : DesubTree := BS 0 d133_tl
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2307 A0 d133 = true := checkDesubTree_branchS_of rfl d133_tl_ok
private theorem st_2307_ok : ∃ st mv, certSigmaS1Tbl.get 2307 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2307) (mv := MD d133) rfl (checkSigmaMove_desub_of rfl d133_ok)

private def st_2308 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 7)
private def d134_tl : List DesubTree := [(DL 0)]
private theorem d134_tl_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 10 d134_tl = true := rfl
private def d135_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d135_tl_ok : checkDesubChildren certSigmaS1Tbl st_2308 (A0.setS 0 9) 1 F 4 d135_tl = true := rfl
private def d136_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d136_tl_ok : checkDesubChildren certSigmaS1Tbl st_2308 ((A0.setS 0 9).setP 1 3) 1 T 0 d136_tl = true := rfl
private def d136 : DesubTree := BS 1 d136_tl
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2308 ((A0.setS 0 9).setP 1 3) d136 = true := checkDesubTree_branchS_of rfl d136_tl_ok
private def d135_l3 : List DesubTree := d136 :: d135_tl
private theorem d135_l3_ok : checkDesubChildren certSigmaS1Tbl st_2308 (A0.setS 0 9) 1 F 3 d135_l3 = true := checkDesubChildren_cons_of d136_ok d135_tl_ok
private def d137 : DesubTree := (DG 2 1)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2308 ((A0.setS 0 9).setP 1 2) d137 = true := rfl
private def d135_l2 : List DesubTree := d137 :: d135_l3
private theorem d135_l2_ok : checkDesubChildren certSigmaS1Tbl st_2308 (A0.setS 0 9) 1 F 2 d135_l2 = true := checkDesubChildren_cons_of d137_ok d135_l3_ok
private def d138 : DesubTree := (DG 2 1)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2308 ((A0.setS 0 9).setP 1 1) d138 = true := rfl
private def d135_l1 : List DesubTree := d138 :: d135_l2
private theorem d135_l1_ok : checkDesubChildren certSigmaS1Tbl st_2308 (A0.setS 0 9) 1 F 1 d135_l1 = true := checkDesubChildren_cons_of d138_ok d135_l2_ok
private def d139 : DesubTree := (DG 2 1)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2308 ((A0.setS 0 9).setP 1 0) d139 = true := rfl
private def d135_l0 : List DesubTree := d139 :: d135_l1
private theorem d135_l0_ok : checkDesubChildren certSigmaS1Tbl st_2308 (A0.setS 0 9) 1 F 0 d135_l0 = true := checkDesubChildren_cons_of d139_ok d135_l1_ok
private def d135 : DesubTree := BP 1 d135_l0
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 9) d135 = true := checkDesubTree_branchP_of rfl d135_l0_ok
private def d134_l9 : List DesubTree := d135 :: d134_tl
private theorem d134_l9_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 9 d134_l9 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 8) d140 = true := rfl
private def d134_l8 : List DesubTree := d140 :: d134_l9
private theorem d134_l8_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 8 d134_l8 = true := checkDesubChildren_cons_of d140_ok d134_l9_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 7) d141 = true := rfl
private def d134_l7 : List DesubTree := d141 :: d134_l8
private theorem d134_l7_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 7 d134_l7 = true := checkDesubChildren_cons_of d141_ok d134_l8_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 6) d142 = true := rfl
private def d134_l6 : List DesubTree := d142 :: d134_l7
private theorem d134_l6_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 6 d134_l6 = true := checkDesubChildren_cons_of d142_ok d134_l7_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 5) d143 = true := rfl
private def d134_l5 : List DesubTree := d143 :: d134_l6
private theorem d134_l5_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 5 d134_l5 = true := checkDesubChildren_cons_of d143_ok d134_l6_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 4) d144 = true := rfl
private def d134_l4 : List DesubTree := d144 :: d134_l5
private theorem d134_l4_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 4 d134_l4 = true := checkDesubChildren_cons_of d144_ok d134_l5_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 3) d145 = true := rfl
private def d134_l3 : List DesubTree := d145 :: d134_l4
private theorem d134_l3_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 3 d134_l3 = true := checkDesubChildren_cons_of d145_ok d134_l4_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 2) d146 = true := rfl
private def d134_l2 : List DesubTree := d146 :: d134_l3
private theorem d134_l2_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 2 d134_l2 = true := checkDesubChildren_cons_of d146_ok d134_l3_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 1) d147 = true := rfl
private def d134_l1 : List DesubTree := d147 :: d134_l2
private theorem d134_l1_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 1 d134_l1 = true := checkDesubChildren_cons_of d147_ok d134_l2_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2308 (A0.setS 0 0) d148 = true := rfl
private def d134_l0 : List DesubTree := d148 :: d134_l1
private theorem d134_l0_ok : checkDesubChildren certSigmaS1Tbl st_2308 A0 0 T 0 d134_l0 = true := checkDesubChildren_cons_of d148_ok d134_l1_ok
private def d134 : DesubTree := BS 0 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2308 A0 d134 = true := checkDesubTree_branchS_of rfl d134_l0_ok
private theorem st_2308_ok : ∃ st mv, certSigmaS1Tbl.get 2308 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2308) (mv := MD d134) rfl (checkSigmaMove_desub_of rfl d134_ok)

private def st_2309 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 3)
private def d149_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d149_tl_ok : checkDesubChildren certSigmaS1Tbl st_2309 A0 0 T 0 d149_tl = true := rfl
private def d149 : DesubTree := BS 0 d149_tl
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2309 A0 d149 = true := checkDesubTree_branchS_of rfl d149_tl_ok
private theorem st_2309_ok : ∃ st mv, certSigmaS1Tbl.get 2309 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2309) (mv := MD d149) rfl (checkSigmaMove_desub_of rfl d149_ok)

private def st_2310 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 3)
private def d150_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d150_tl_ok : checkDesubChildren certSigmaS1Tbl st_2310 A0 0 T 0 d150_tl = true := rfl
private def d150 : DesubTree := BS 0 d150_tl
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2310 A0 d150 = true := checkDesubTree_branchS_of rfl d150_tl_ok
private theorem st_2310_ok : ∃ st mv, certSigmaS1Tbl.get 2310 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2310) (mv := MD d150) rfl (checkSigmaMove_desub_of rfl d150_ok)

private def st_2311 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 7)
private def d151_tl : List DesubTree := [(DL 0)]
private theorem d151_tl_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 10 d151_tl = true := rfl
private def d152_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl st_2311 (A0.setS 0 9) 1 F 4 d152_tl = true := rfl
private def d153_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl st_2311 ((A0.setS 0 9).setP 1 3) 1 T 0 d153_tl = true := rfl
private def d153 : DesubTree := BS 1 d153_tl
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2311 ((A0.setS 0 9).setP 1 3) d153 = true := checkDesubTree_branchS_of rfl d153_tl_ok
private def d152_l3 : List DesubTree := d153 :: d152_tl
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl st_2311 (A0.setS 0 9) 1 F 3 d152_l3 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (DG 2 1)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2311 ((A0.setS 0 9).setP 1 2) d154 = true := rfl
private def d152_l2 : List DesubTree := d154 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl st_2311 (A0.setS 0 9) 1 F 2 d152_l2 = true := checkDesubChildren_cons_of d154_ok d152_l3_ok
private def d155 : DesubTree := (DG 2 1)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2311 ((A0.setS 0 9).setP 1 1) d155 = true := rfl
private def d152_l1 : List DesubTree := d155 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl st_2311 (A0.setS 0 9) 1 F 1 d152_l1 = true := checkDesubChildren_cons_of d155_ok d152_l2_ok
private def d156 : DesubTree := (DG 2 1)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2311 ((A0.setS 0 9).setP 1 0) d156 = true := rfl
private def d152_l0 : List DesubTree := d156 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl st_2311 (A0.setS 0 9) 1 F 0 d152_l0 = true := checkDesubChildren_cons_of d156_ok d152_l1_ok
private def d152 : DesubTree := BP 1 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 9) d152 = true := checkDesubTree_branchP_of rfl d152_l0_ok
private def d151_l9 : List DesubTree := d152 :: d151_tl
private theorem d151_l9_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 9 d151_l9 = true := checkDesubChildren_cons_of d152_ok d151_tl_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 8) d157 = true := rfl
private def d151_l8 : List DesubTree := d157 :: d151_l9
private theorem d151_l8_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 8 d151_l8 = true := checkDesubChildren_cons_of d157_ok d151_l9_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 7) d158 = true := rfl
private def d151_l7 : List DesubTree := d158 :: d151_l8
private theorem d151_l7_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 7 d151_l7 = true := checkDesubChildren_cons_of d158_ok d151_l8_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 6) d159 = true := rfl
private def d151_l6 : List DesubTree := d159 :: d151_l7
private theorem d151_l6_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 6 d151_l6 = true := checkDesubChildren_cons_of d159_ok d151_l7_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 5) d160 = true := rfl
private def d151_l5 : List DesubTree := d160 :: d151_l6
private theorem d151_l5_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 5 d151_l5 = true := checkDesubChildren_cons_of d160_ok d151_l6_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 4) d161 = true := rfl
private def d151_l4 : List DesubTree := d161 :: d151_l5
private theorem d151_l4_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 4 d151_l4 = true := checkDesubChildren_cons_of d161_ok d151_l5_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 3) d162 = true := rfl
private def d151_l3 : List DesubTree := d162 :: d151_l4
private theorem d151_l3_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 3 d151_l3 = true := checkDesubChildren_cons_of d162_ok d151_l4_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 2) d163 = true := rfl
private def d151_l2 : List DesubTree := d163 :: d151_l3
private theorem d151_l2_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 2 d151_l2 = true := checkDesubChildren_cons_of d163_ok d151_l3_ok
private def d164 : DesubTree := (DL 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 1) d164 = true := rfl
private def d151_l1 : List DesubTree := d164 :: d151_l2
private theorem d151_l1_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 1 d151_l1 = true := checkDesubChildren_cons_of d164_ok d151_l2_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2311 (A0.setS 0 0) d165 = true := rfl
private def d151_l0 : List DesubTree := d165 :: d151_l1
private theorem d151_l0_ok : checkDesubChildren certSigmaS1Tbl st_2311 A0 0 T 0 d151_l0 = true := checkDesubChildren_cons_of d165_ok d151_l1_ok
private def d151 : DesubTree := BS 0 d151_l0
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2311 A0 d151 = true := checkDesubTree_branchS_of rfl d151_l0_ok
private theorem st_2311_ok : ∃ st mv, certSigmaS1Tbl.get 2311 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2311) (mv := MD d151) rfl (checkSigmaMove_desub_of rfl d151_ok)

private def st_2312 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d166_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS1Tbl st_2312 A0 0 T 0 d166_tl = true := rfl
private def d166 : DesubTree := BS 0 d166_tl
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2312 A0 d166 = true := checkDesubTree_branchS_of rfl d166_tl_ok
private theorem st_2312_ok : ∃ st mv, certSigmaS1Tbl.get 2312 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2312) (mv := MD d166) rfl (checkSigmaMove_desub_of rfl d166_ok)

private def st_2313 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d167_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl st_2313 A0 0 T 0 d167_tl = true := rfl
private def d167 : DesubTree := BS 0 d167_tl
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2313 A0 d167 = true := checkDesubTree_branchS_of rfl d167_tl_ok
private theorem st_2313_ok : ∃ st mv, certSigmaS1Tbl.get 2313 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2313) (mv := MD d167) rfl (checkSigmaMove_desub_of rfl d167_ok)

private def st_2314 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d168_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_2314 A0 0 T 0 d168_tl = true := rfl
private def d168 : DesubTree := BS 0 d168_tl
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2314 A0 d168 = true := checkDesubTree_branchS_of rfl d168_tl_ok
private theorem st_2314_ok : ∃ st mv, certSigmaS1Tbl.get 2314 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2314) (mv := MD d168) rfl (checkSigmaMove_desub_of rfl d168_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1234 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2315 sl3 = true := rfl

private def st_2316 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d169_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 8 d169_tl = true := rfl
private def d170_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 7) 2 F 3 d170_tl = true := rfl
private def d171_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 8 d171_tl = true := rfl
private def d172_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d172_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 7) 0 F 3 d172_tl = true := rfl
private def d173_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d173_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 5 d173_tl = true := rfl
private def d174 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2).setS 2 4) d174 = true := rfl
private def d173_l4 : List DesubTree := d174 :: d173_tl
private theorem d173_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 4 d173_l4 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d175 : DesubTree := (DG 1 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2).setS 2 3) d175 = true := rfl
private def d173_l3 : List DesubTree := d175 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 3 d173_l3 = true := checkDesubChildren_cons_of d175_ok d173_l4_ok
private def d176 : DesubTree := (DG 1 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2).setS 2 2) d176 = true := rfl
private def d173_l2 : List DesubTree := d176 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 2 d173_l2 = true := checkDesubChildren_cons_of d176_ok d173_l3_ok
private def d177 : DesubTree := (DG 1 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2).setS 2 1) d177 = true := rfl
private def d173_l1 : List DesubTree := d177 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 1 d173_l1 = true := checkDesubChildren_cons_of d177_ok d173_l2_ok
private def d178 : DesubTree := (DG 1 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2).setS 2 0) d178 = true := rfl
private def d173_l0 : List DesubTree := d178 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) 2 T 0 d173_l0 = true := checkDesubChildren_cons_of d178_ok d173_l1_ok
private def d173 : DesubTree := BS 2 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 2) d173 = true := checkDesubTree_branchS_of rfl d173_l0_ok
private def d172_l2 : List DesubTree := d173 :: d172_tl
private theorem d172_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 7) 0 F 2 d172_l2 = true := checkDesubChildren_cons_of d173_ok d172_tl_ok
private def d179 : DesubTree := (DG 2 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 1) d179 = true := rfl
private def d172_l1 : List DesubTree := d179 :: d172_l2
private theorem d172_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 7) 0 F 1 d172_l1 = true := checkDesubChildren_cons_of d179_ok d172_l2_ok
private def d180 : DesubTree := (DG 2 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 7).setP 0 0) d180 = true := rfl
private def d172_l0 : List DesubTree := d180 :: d172_l1
private theorem d172_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 7) 0 F 0 d172_l0 = true := checkDesubChildren_cons_of d180_ok d172_l1_ok
private def d172 : DesubTree := BP 0 d172_l0
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 7) d172 = true := checkDesubTree_branchP_of rfl d172_l0_ok
private def d171_l7 : List DesubTree := d172 :: d171_tl
private theorem d171_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 7 d171_l7 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d181 : DesubTree := (DG 5 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 6) d181 = true := rfl
private def d171_l6 : List DesubTree := d181 :: d171_l7
private theorem d171_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 6 d171_l6 = true := checkDesubChildren_cons_of d181_ok d171_l7_ok
private def d182 : DesubTree := (DG 5 0)
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 5) d182 = true := rfl
private def d171_l5 : List DesubTree := d182 :: d171_l6
private theorem d171_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 5 d171_l5 = true := checkDesubChildren_cons_of d182_ok d171_l6_ok
private def d183_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d183_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 4) 0 F 3 d183_tl = true := rfl
private def d184_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d184_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 5 d184_tl = true := rfl
private def d185 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2).setS 2 4) d185 = true := rfl
private def d184_l4 : List DesubTree := d185 :: d184_tl
private theorem d184_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 4 d184_l4 = true := checkDesubChildren_cons_of d185_ok d184_tl_ok
private def d186 : DesubTree := (DG 1 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2).setS 2 3) d186 = true := rfl
private def d184_l3 : List DesubTree := d186 :: d184_l4
private theorem d184_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 3 d184_l3 = true := checkDesubChildren_cons_of d186_ok d184_l4_ok
private def d187 : DesubTree := (DG 1 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2).setS 2 2) d187 = true := rfl
private def d184_l2 : List DesubTree := d187 :: d184_l3
private theorem d184_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 2 d184_l2 = true := checkDesubChildren_cons_of d187_ok d184_l3_ok
private def d188 : DesubTree := (DG 1 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2).setS 2 1) d188 = true := rfl
private def d184_l1 : List DesubTree := d188 :: d184_l2
private theorem d184_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 1 d184_l1 = true := checkDesubChildren_cons_of d188_ok d184_l2_ok
private def d189 : DesubTree := (DG 1 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2).setS 2 0) d189 = true := rfl
private def d184_l0 : List DesubTree := d189 :: d184_l1
private theorem d184_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) 2 T 0 d184_l0 = true := checkDesubChildren_cons_of d189_ok d184_l1_ok
private def d184 : DesubTree := BS 2 d184_l0
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 2) d184 = true := checkDesubTree_branchS_of rfl d184_l0_ok
private def d183_l2 : List DesubTree := d184 :: d183_tl
private theorem d183_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 4) 0 F 2 d183_l2 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d190 : DesubTree := (DG 2 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 1) d190 = true := rfl
private def d183_l1 : List DesubTree := d190 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 4) 0 F 1 d183_l1 = true := checkDesubChildren_cons_of d190_ok d183_l2_ok
private def d191 : DesubTree := (DG 2 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 7).setP 2 2).setS 3 4).setP 0 0) d191 = true := rfl
private def d183_l0 : List DesubTree := d191 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 4) 0 F 0 d183_l0 = true := checkDesubChildren_cons_of d191_ok d183_l1_ok
private def d183 : DesubTree := BP 0 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 4) d183 = true := checkDesubTree_branchP_of rfl d183_l0_ok
private def d171_l4 : List DesubTree := d183 :: d171_l5
private theorem d171_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 4 d171_l4 = true := checkDesubChildren_cons_of d183_ok d171_l5_ok
private def d192 : DesubTree := (DG 5 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 3) d192 = true := rfl
private def d171_l3 : List DesubTree := d192 :: d171_l4
private theorem d171_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 3 d171_l3 = true := checkDesubChildren_cons_of d192_ok d171_l4_ok
private def d193 : DesubTree := (DG 5 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 2) d193 = true := rfl
private def d171_l2 : List DesubTree := d193 :: d171_l3
private theorem d171_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 2 d171_l2 = true := checkDesubChildren_cons_of d193_ok d171_l3_ok
private def d194 : DesubTree := (DG 5 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 1) d194 = true := rfl
private def d171_l1 : List DesubTree := d194 :: d171_l2
private theorem d171_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 1 d171_l1 = true := checkDesubChildren_cons_of d194_ok d171_l2_ok
private def d195 : DesubTree := (DG 5 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 7).setP 2 2).setS 3 0) d195 = true := rfl
private def d171_l0 : List DesubTree := d195 :: d171_l1
private theorem d171_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) 3 T 0 d171_l0 = true := checkDesubChildren_cons_of d195_ok d171_l1_ok
private def d171 : DesubTree := BS 3 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 2) d171 = true := checkDesubTree_branchS_of rfl d171_l0_ok
private def d170_l2 : List DesubTree := d171 :: d170_tl
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 7) 2 F 2 d170_l2 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d196 : DesubTree := (DG 1 1)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 1) d196 = true := rfl
private def d170_l1 : List DesubTree := d196 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 7) 2 F 1 d170_l1 = true := checkDesubChildren_cons_of d196_ok d170_l2_ok
private def d197 : DesubTree := (DG 1 1)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 7).setP 2 0) d197 = true := rfl
private def d170_l0 : List DesubTree := d197 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 7) 2 F 0 d170_l0 = true := checkDesubChildren_cons_of d197_ok d170_l1_ok
private def d170 : DesubTree := BP 2 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 7) d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private def d169_l7 : List DesubTree := d170 :: d169_tl
private theorem d169_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 7 d169_l7 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d198_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 5 d198_tl = true := rfl
private def d199_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d199_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 7 d199_tl = true := rfl
private def d200_tl : List DesubTree := [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) 0 F 4 d200_tl = true := rfl
private def d201 : DesubTree := (DG 2 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 6).setP 2 4).setS 3 6).setP 0 3) d201 = true := rfl
private def d200_l3 : List DesubTree := d201 :: d200_tl
private theorem d200_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) 0 F 3 d200_l3 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d202 : DesubTree := (DG 2 0)
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 6).setP 2 4).setS 3 6).setP 0 2) d202 = true := rfl
private def d200_l2 : List DesubTree := d202 :: d200_l3
private theorem d200_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) 0 F 2 d200_l2 = true := checkDesubChildren_cons_of d202_ok d200_l3_ok
private def d203 : DesubTree := (DG 2 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 6).setP 2 4).setS 3 6).setP 0 1) d203 = true := rfl
private def d200_l1 : List DesubTree := d203 :: d200_l2
private theorem d200_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) 0 F 1 d200_l1 = true := checkDesubChildren_cons_of d203_ok d200_l2_ok
private def d204 : DesubTree := (DG 2 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 6).setP 2 4).setS 3 6).setP 0 0) d204 = true := rfl
private def d200_l0 : List DesubTree := d204 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) 0 F 0 d200_l0 = true := checkDesubChildren_cons_of d204_ok d200_l1_ok
private def d200 : DesubTree := BP 0 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 6) d200 = true := checkDesubTree_branchP_of rfl d200_l0_ok
private def d199_l6 : List DesubTree := d200 :: d199_tl
private theorem d199_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 6 d199_l6 = true := checkDesubChildren_cons_of d200_ok d199_tl_ok
private def d205 : DesubTree := (DG 5 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 5) d205 = true := rfl
private def d199_l5 : List DesubTree := d205 :: d199_l6
private theorem d199_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 5 d199_l5 = true := checkDesubChildren_cons_of d205_ok d199_l6_ok
private def d206 : DesubTree := (DG 5 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 4) d206 = true := rfl
private def d199_l4 : List DesubTree := d206 :: d199_l5
private theorem d199_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 4 d199_l4 = true := checkDesubChildren_cons_of d206_ok d199_l5_ok
private def d207 : DesubTree := (DG 5 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 3) d207 = true := rfl
private def d199_l3 : List DesubTree := d207 :: d199_l4
private theorem d199_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 3 d199_l3 = true := checkDesubChildren_cons_of d207_ok d199_l4_ok
private def d208 : DesubTree := (DG 5 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 2) d208 = true := rfl
private def d199_l2 : List DesubTree := d208 :: d199_l3
private theorem d199_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 2 d199_l2 = true := checkDesubChildren_cons_of d208_ok d199_l3_ok
private def d209 : DesubTree := (DG 5 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 1) d209 = true := rfl
private def d199_l1 : List DesubTree := d209 :: d199_l2
private theorem d199_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 1 d199_l1 = true := checkDesubChildren_cons_of d209_ok d199_l2_ok
private def d210 : DesubTree := (DG 5 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 6).setP 2 4).setS 3 0) d210 = true := rfl
private def d199_l0 : List DesubTree := d210 :: d199_l1
private theorem d199_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) 3 T 0 d199_l0 = true := checkDesubChildren_cons_of d210_ok d199_l1_ok
private def d199 : DesubTree := BS 3 d199_l0
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 4) d199 = true := checkDesubTree_branchS_of rfl d199_l0_ok
private def d198_l4 : List DesubTree := d199 :: d198_tl
private theorem d198_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 4 d198_l4 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d211 : DesubTree := (DG 1 1)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 3) d211 = true := rfl
private def d198_l3 : List DesubTree := d211 :: d198_l4
private theorem d198_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 3 d198_l3 = true := checkDesubChildren_cons_of d211_ok d198_l4_ok
private def d212 : DesubTree := (DG 1 1)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 2) d212 = true := rfl
private def d198_l2 : List DesubTree := d212 :: d198_l3
private theorem d198_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 2 d198_l2 = true := checkDesubChildren_cons_of d212_ok d198_l3_ok
private def d213 : DesubTree := (DG 1 1)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 1) d213 = true := rfl
private def d198_l1 : List DesubTree := d213 :: d198_l2
private theorem d198_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 1 d198_l1 = true := checkDesubChildren_cons_of d213_ok d198_l2_ok
private def d214 : DesubTree := (DG 1 1)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 6).setP 2 0) d214 = true := rfl
private def d198_l0 : List DesubTree := d214 :: d198_l1
private theorem d198_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 6) 2 F 0 d198_l0 = true := checkDesubChildren_cons_of d214_ok d198_l1_ok
private def d198 : DesubTree := BP 2 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 6) d198 = true := checkDesubTree_branchP_of rfl d198_l0_ok
private def d169_l6 : List DesubTree := d198 :: d169_l7
private theorem d169_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 6 d169_l6 = true := checkDesubChildren_cons_of d198_ok d169_l7_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 5) d215 = true := rfl
private def d169_l5 : List DesubTree := d215 :: d169_l6
private theorem d169_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 5 d169_l5 = true := checkDesubChildren_cons_of d215_ok d169_l6_ok
private def d216_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d216_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 4) 2 F 3 d216_tl = true := rfl
private def d217_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d217_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 8 d217_tl = true := rfl
private def d218_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 7) 0 F 3 d218_tl = true := rfl
private def d219_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 5 d219_tl = true := rfl
private def d220 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2).setS 2 4) d220 = true := rfl
private def d219_l4 : List DesubTree := d220 :: d219_tl
private theorem d219_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 4 d219_l4 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d221 : DesubTree := (DG 1 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2).setS 2 3) d221 = true := rfl
private def d219_l3 : List DesubTree := d221 :: d219_l4
private theorem d219_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 3 d219_l3 = true := checkDesubChildren_cons_of d221_ok d219_l4_ok
private def d222 : DesubTree := (DG 1 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2).setS 2 2) d222 = true := rfl
private def d219_l2 : List DesubTree := d222 :: d219_l3
private theorem d219_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 2 d219_l2 = true := checkDesubChildren_cons_of d222_ok d219_l3_ok
private def d223 : DesubTree := (DG 1 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2).setS 2 1) d223 = true := rfl
private def d219_l1 : List DesubTree := d223 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 1 d219_l1 = true := checkDesubChildren_cons_of d223_ok d219_l2_ok
private def d224 : DesubTree := (DG 1 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2).setS 2 0) d224 = true := rfl
private def d219_l0 : List DesubTree := d224 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) 2 T 0 d219_l0 = true := checkDesubChildren_cons_of d224_ok d219_l1_ok
private def d219 : DesubTree := BS 2 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 2) d219 = true := checkDesubTree_branchS_of rfl d219_l0_ok
private def d218_l2 : List DesubTree := d219 :: d218_tl
private theorem d218_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 7) 0 F 2 d218_l2 = true := checkDesubChildren_cons_of d219_ok d218_tl_ok
private def d225 : DesubTree := (DG 2 0)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 1) d225 = true := rfl
private def d218_l1 : List DesubTree := d225 :: d218_l2
private theorem d218_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 7) 0 F 1 d218_l1 = true := checkDesubChildren_cons_of d225_ok d218_l2_ok
private def d226 : DesubTree := (DG 2 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 7).setP 0 0) d226 = true := rfl
private def d218_l0 : List DesubTree := d226 :: d218_l1
private theorem d218_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 7) 0 F 0 d218_l0 = true := checkDesubChildren_cons_of d226_ok d218_l1_ok
private def d218 : DesubTree := BP 0 d218_l0
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 7) d218 = true := checkDesubTree_branchP_of rfl d218_l0_ok
private def d217_l7 : List DesubTree := d218 :: d217_tl
private theorem d217_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 7 d217_l7 = true := checkDesubChildren_cons_of d218_ok d217_tl_ok
private def d227 : DesubTree := (DG 5 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 6) d227 = true := rfl
private def d217_l6 : List DesubTree := d227 :: d217_l7
private theorem d217_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 6 d217_l6 = true := checkDesubChildren_cons_of d227_ok d217_l7_ok
private def d228 : DesubTree := (DG 5 0)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 5) d228 = true := rfl
private def d217_l5 : List DesubTree := d228 :: d217_l6
private theorem d217_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 5 d217_l5 = true := checkDesubChildren_cons_of d228_ok d217_l6_ok
private def d229_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d229_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 4) 0 F 3 d229_tl = true := rfl
private def d230_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d230_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 5 d230_tl = true := rfl
private def d231 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2).setS 2 4) d231 = true := rfl
private def d230_l4 : List DesubTree := d231 :: d230_tl
private theorem d230_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 4 d230_l4 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d232 : DesubTree := (DG 1 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2).setS 2 3) d232 = true := rfl
private def d230_l3 : List DesubTree := d232 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 3 d230_l3 = true := checkDesubChildren_cons_of d232_ok d230_l4_ok
private def d233 : DesubTree := (DG 1 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2).setS 2 2) d233 = true := rfl
private def d230_l2 : List DesubTree := d233 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 2 d230_l2 = true := checkDesubChildren_cons_of d233_ok d230_l3_ok
private def d234 : DesubTree := (DG 1 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2).setS 2 1) d234 = true := rfl
private def d230_l1 : List DesubTree := d234 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 1 d230_l1 = true := checkDesubChildren_cons_of d234_ok d230_l2_ok
private def d235 : DesubTree := (DG 1 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2).setS 2 0) d235 = true := rfl
private def d230_l0 : List DesubTree := d235 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) 2 T 0 d230_l0 = true := checkDesubChildren_cons_of d235_ok d230_l1_ok
private def d230 : DesubTree := BS 2 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 2) d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def d229_l2 : List DesubTree := d230 :: d229_tl
private theorem d229_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 4) 0 F 2 d229_l2 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d236 : DesubTree := (DG 2 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 1) d236 = true := rfl
private def d229_l1 : List DesubTree := d236 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 4) 0 F 1 d229_l1 = true := checkDesubChildren_cons_of d236_ok d229_l2_ok
private def d237 : DesubTree := (DG 2 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 4).setP 2 2).setS 3 4).setP 0 0) d237 = true := rfl
private def d229_l0 : List DesubTree := d237 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 4) 0 F 0 d229_l0 = true := checkDesubChildren_cons_of d237_ok d229_l1_ok
private def d229 : DesubTree := BP 0 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 4) d229 = true := checkDesubTree_branchP_of rfl d229_l0_ok
private def d217_l4 : List DesubTree := d229 :: d217_l5
private theorem d217_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 4 d217_l4 = true := checkDesubChildren_cons_of d229_ok d217_l5_ok
private def d238 : DesubTree := (DG 5 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 3) d238 = true := rfl
private def d217_l3 : List DesubTree := d238 :: d217_l4
private theorem d217_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 3 d217_l3 = true := checkDesubChildren_cons_of d238_ok d217_l4_ok
private def d239 : DesubTree := (DG 5 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 2) d239 = true := rfl
private def d217_l2 : List DesubTree := d239 :: d217_l3
private theorem d217_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 2 d217_l2 = true := checkDesubChildren_cons_of d239_ok d217_l3_ok
private def d240 : DesubTree := (DG 5 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 1) d240 = true := rfl
private def d217_l1 : List DesubTree := d240 :: d217_l2
private theorem d217_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 1 d217_l1 = true := checkDesubChildren_cons_of d240_ok d217_l2_ok
private def d241 : DesubTree := (DG 5 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 4).setP 2 2).setS 3 0) d241 = true := rfl
private def d217_l0 : List DesubTree := d241 :: d217_l1
private theorem d217_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) 3 T 0 d217_l0 = true := checkDesubChildren_cons_of d241_ok d217_l1_ok
private def d217 : DesubTree := BS 3 d217_l0
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 2) d217 = true := checkDesubTree_branchS_of rfl d217_l0_ok
private def d216_l2 : List DesubTree := d217 :: d216_tl
private theorem d216_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 4) 2 F 2 d216_l2 = true := checkDesubChildren_cons_of d217_ok d216_tl_ok
private def d242 : DesubTree := (DG 1 1)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 1) d242 = true := rfl
private def d216_l1 : List DesubTree := d242 :: d216_l2
private theorem d216_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 4) 2 F 1 d216_l1 = true := checkDesubChildren_cons_of d242_ok d216_l2_ok
private def d243 : DesubTree := (DG 1 1)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 4).setP 2 0) d243 = true := rfl
private def d216_l0 : List DesubTree := d243 :: d216_l1
private theorem d216_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 4) 2 F 0 d216_l0 = true := checkDesubChildren_cons_of d243_ok d216_l1_ok
private def d216 : DesubTree := BP 2 d216_l0
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 4) d216 = true := checkDesubTree_branchP_of rfl d216_l0_ok
private def d169_l4 : List DesubTree := d216 :: d169_l5
private theorem d169_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 4 d169_l4 = true := checkDesubChildren_cons_of d216_ok d169_l5_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 3) d244 = true := rfl
private def d169_l3 : List DesubTree := d244 :: d169_l4
private theorem d169_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 3 d169_l3 = true := checkDesubChildren_cons_of d244_ok d169_l4_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 2) d245 = true := rfl
private def d169_l2 : List DesubTree := d245 :: d169_l3
private theorem d169_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 2 d169_l2 = true := checkDesubChildren_cons_of d245_ok d169_l3_ok
private def d246_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 1) 2 F 4 d246_tl = true := rfl
private def d247_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 3) 3 T 2 d247_tl = true := rfl
private def d248_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) 0 F 4 d248_tl = true := rfl
private def d249_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DN (SW 606 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d249_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 1).setP 2 3).setS 3 1).setP 0 3) 2 T 0 d249_tl = true := rfl
private def d249 : DesubTree := BS 2 d249_tl
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 1).setP 2 3).setS 3 1).setP 0 3) d249 = true := checkDesubTree_branchS_of rfl d249_tl_ok
private def d248_l3 : List DesubTree := d249 :: d248_tl
private theorem d248_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) 0 F 3 d248_l3 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d250 : DesubTree := (DG 2 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 1).setP 2 3).setS 3 1).setP 0 2) d250 = true := rfl
private def d248_l2 : List DesubTree := d250 :: d248_l3
private theorem d248_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) 0 F 2 d248_l2 = true := checkDesubChildren_cons_of d250_ok d248_l3_ok
private def d251 : DesubTree := (DG 2 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 1).setP 2 3).setS 3 1).setP 0 1) d251 = true := rfl
private def d248_l1 : List DesubTree := d251 :: d248_l2
private theorem d248_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) 0 F 1 d248_l1 = true := checkDesubChildren_cons_of d251_ok d248_l2_ok
private def d252 : DesubTree := (DG 2 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 1).setP 2 3).setS 3 1).setP 0 0) d252 = true := rfl
private def d248_l0 : List DesubTree := d252 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) 0 F 0 d248_l0 = true := checkDesubChildren_cons_of d252_ok d248_l1_ok
private def d248 : DesubTree := BP 0 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 1) d248 = true := checkDesubTree_branchP_of rfl d248_l0_ok
private def d247_l1 : List DesubTree := d248 :: d247_tl
private theorem d247_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 3) 3 T 1 d247_l1 = true := checkDesubChildren_cons_of d248_ok d247_tl_ok
private def d253 : DesubTree := (DG 5 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 1).setP 2 3).setS 3 0) d253 = true := rfl
private def d247_l0 : List DesubTree := d253 :: d247_l1
private theorem d247_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 3) 3 T 0 d247_l0 = true := checkDesubChildren_cons_of d253_ok d247_l1_ok
private def d247 : DesubTree := BS 3 d247_l0
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 3) d247 = true := checkDesubTree_branchS_of rfl d247_l0_ok
private def d246_l3 : List DesubTree := d247 :: d246_tl
private theorem d246_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 1) 2 F 3 d246_l3 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d254 : DesubTree := (DG 1 1)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 2) d254 = true := rfl
private def d246_l2 : List DesubTree := d254 :: d246_l3
private theorem d246_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 1) 2 F 2 d246_l2 = true := checkDesubChildren_cons_of d254_ok d246_l3_ok
private def d255 : DesubTree := (DG 1 1)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 1) d255 = true := rfl
private def d246_l1 : List DesubTree := d255 :: d246_l2
private theorem d246_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 1) 2 F 1 d246_l1 = true := checkDesubChildren_cons_of d255_ok d246_l2_ok
private def d256 : DesubTree := (DG 1 1)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 1).setP 2 0) d256 = true := rfl
private def d246_l0 : List DesubTree := d256 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 1) 2 F 0 d246_l0 = true := checkDesubChildren_cons_of d256_ok d246_l1_ok
private def d246 : DesubTree := BP 2 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 1) d246 = true := checkDesubTree_branchP_of rfl d246_l0_ok
private def d169_l1 : List DesubTree := d246 :: d169_l2
private theorem d169_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 1 d169_l1 = true := checkDesubChildren_cons_of d246_ok d169_l2_ok
private def d257_tl : List DesubTree := []
private theorem d257_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 9 d257_tl = true := rfl
private def d258_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 8) 3 T 1 d258_tl = true := rfl
private def d259_tl : List DesubTree := []
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 9 d259_tl = true := rfl
private def d260_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8) 2 T 1 d260_tl = true := rfl
private def d261_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])]
private theorem d261_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 6 d261_tl = true := rfl
private def d262 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 5) d262 = true := rfl
private def d261_l5 : List DesubTree := d262 :: d261_tl
private theorem d261_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 5 d261_l5 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DG 2 1)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 4) d263 = true := rfl
private def d261_l4 : List DesubTree := d263 :: d261_l5
private theorem d261_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 4 d261_l4 = true := checkDesubChildren_cons_of d263_ok d261_l5_ok
private def d264 : DesubTree := (DG 2 1)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 3) d264 = true := rfl
private def d261_l3 : List DesubTree := d264 :: d261_l4
private theorem d261_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 3 d261_l3 = true := checkDesubChildren_cons_of d264_ok d261_l4_ok
private def d265 : DesubTree := (DG 2 1)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 2) d265 = true := rfl
private def d261_l2 : List DesubTree := d265 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 2 d261_l2 = true := checkDesubChildren_cons_of d265_ok d261_l3_ok
private def d266 : DesubTree := (DG 2 1)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 1) d266 = true := rfl
private def d261_l1 : List DesubTree := d266 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 1 d261_l1 = true := checkDesubChildren_cons_of d266_ok d261_l2_ok
private def d267 : DesubTree := (DG 2 1)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0).setP 3 0) d267 = true := rfl
private def d261_l0 : List DesubTree := d267 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) 3 F 0 d261_l0 = true := checkDesubChildren_cons_of d267_ok d261_l1_ok
private def d261 : DesubTree := BP 3 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8).setS 2 0) d261 = true := checkDesubTree_branchP_of rfl d261_l0_ok
private def d260_l0 : List DesubTree := d261 :: d260_tl
private theorem d260_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8) 2 T 0 d260_l0 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d260 : DesubTree := BS 2 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 8) d260 = true := checkDesubTree_branchS_of rfl d260_l0_ok
private def d259_l8 : List DesubTree := d260 :: d259_tl
private theorem d259_l8_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 8 d259_l8 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d268 : DesubTree := (DG 2 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 7) d268 = true := rfl
private def d259_l7 : List DesubTree := d268 :: d259_l8
private theorem d259_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 7 d259_l7 = true := checkDesubChildren_cons_of d268_ok d259_l8_ok
private def d269 : DesubTree := (DG 2 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 6) d269 = true := rfl
private def d259_l6 : List DesubTree := d269 :: d259_l7
private theorem d259_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 6 d259_l6 = true := checkDesubChildren_cons_of d269_ok d259_l7_ok
private def d270_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d270_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5) 2 T 1 d270_tl = true := rfl
private def d271_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 6 d271_tl = true := rfl
private def d272 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 5) d272 = true := rfl
private def d271_l5 : List DesubTree := d272 :: d271_tl
private theorem d271_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 5 d271_l5 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d273 : DesubTree := (DG 2 1)
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 4) d273 = true := rfl
private def d271_l4 : List DesubTree := d273 :: d271_l5
private theorem d271_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 4 d271_l4 = true := checkDesubChildren_cons_of d273_ok d271_l5_ok
private def d274 : DesubTree := (DG 2 1)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 3) d274 = true := rfl
private def d271_l3 : List DesubTree := d274 :: d271_l4
private theorem d271_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 3 d271_l3 = true := checkDesubChildren_cons_of d274_ok d271_l4_ok
private def d275 : DesubTree := (DG 2 1)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 2) d275 = true := rfl
private def d271_l2 : List DesubTree := d275 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 2 d271_l2 = true := checkDesubChildren_cons_of d275_ok d271_l3_ok
private def d276 : DesubTree := (DG 2 1)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 1) d276 = true := rfl
private def d271_l1 : List DesubTree := d276 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 1 d271_l1 = true := checkDesubChildren_cons_of d276_ok d271_l2_ok
private def d277 : DesubTree := (DG 2 1)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0).setP 3 0) d277 = true := rfl
private def d271_l0 : List DesubTree := d277 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) 3 F 0 d271_l0 = true := checkDesubChildren_cons_of d277_ok d271_l1_ok
private def d271 : DesubTree := BP 3 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5).setS 2 0) d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def d270_l0 : List DesubTree := d271 :: d270_tl
private theorem d270_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5) 2 T 0 d270_l0 = true := checkDesubChildren_cons_of d271_ok d270_tl_ok
private def d270 : DesubTree := BS 2 d270_l0
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 5) d270 = true := checkDesubTree_branchS_of rfl d270_l0_ok
private def d259_l5 : List DesubTree := d270 :: d259_l6
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 5 d259_l5 = true := checkDesubChildren_cons_of d270_ok d259_l6_ok
private def d278 : DesubTree := (DG 2 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 4) d278 = true := rfl
private def d259_l4 : List DesubTree := d278 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 4 d259_l4 = true := checkDesubChildren_cons_of d278_ok d259_l5_ok
private def d279 : DesubTree := (DG 2 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 3) d279 = true := rfl
private def d259_l3 : List DesubTree := d279 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 3 d259_l3 = true := checkDesubChildren_cons_of d279_ok d259_l4_ok
private def d280 : DesubTree := (DG 2 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 2) d280 = true := rfl
private def d259_l2 : List DesubTree := d280 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 2 d259_l2 = true := checkDesubChildren_cons_of d280_ok d259_l3_ok
private def d281 : DesubTree := (DG 2 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 1) d281 = true := rfl
private def d259_l1 : List DesubTree := d281 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 1 d259_l1 = true := checkDesubChildren_cons_of d281_ok d259_l2_ok
private def d282 : DesubTree := (DG 2 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 8).setS 3 0).setP 0 0) d282 = true := rfl
private def d259_l0 : List DesubTree := d282 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) 0 F 0 d259_l0 = true := checkDesubChildren_cons_of d282_ok d259_l1_ok
private def d259 : DesubTree := BP 0 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 8).setS 3 0) d259 = true := checkDesubTree_branchP_of rfl d259_l0_ok
private def d258_l0 : List DesubTree := d259 :: d258_tl
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 8) 3 T 0 d258_l0 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d258 : DesubTree := BS 3 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 8) d258 = true := checkDesubTree_branchS_of rfl d258_l0_ok
private def d257_l8 : List DesubTree := d258 :: d257_tl
private theorem d257_l8_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 8 d257_l8 = true := checkDesubChildren_cons_of d258_ok d257_tl_ok
private def d283 : DesubTree := (DG 1 1)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 7) d283 = true := rfl
private def d257_l7 : List DesubTree := d283 :: d257_l8
private theorem d257_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 7 d257_l7 = true := checkDesubChildren_cons_of d283_ok d257_l8_ok
private def d284 : DesubTree := (DG 1 1)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 6) d284 = true := rfl
private def d257_l6 : List DesubTree := d284 :: d257_l7
private theorem d257_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 6 d257_l6 = true := checkDesubChildren_cons_of d284_ok d257_l7_ok
private def d285_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d285_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 5) 3 T 1 d285_tl = true := rfl
private def d286_tl : List DesubTree := []
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 9 d286_tl = true := rfl
private def d287_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8) 2 T 1 d287_tl = true := rfl
private def d288_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])]
private theorem d288_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 6 d288_tl = true := rfl
private def d289 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 5) d289 = true := rfl
private def d288_l5 : List DesubTree := d289 :: d288_tl
private theorem d288_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 5 d288_l5 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d290 : DesubTree := (DG 2 1)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 4) d290 = true := rfl
private def d288_l4 : List DesubTree := d290 :: d288_l5
private theorem d288_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 4 d288_l4 = true := checkDesubChildren_cons_of d290_ok d288_l5_ok
private def d291 : DesubTree := (DG 2 1)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 3) d291 = true := rfl
private def d288_l3 : List DesubTree := d291 :: d288_l4
private theorem d288_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 3 d288_l3 = true := checkDesubChildren_cons_of d291_ok d288_l4_ok
private def d292 : DesubTree := (DG 2 1)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 2) d292 = true := rfl
private def d288_l2 : List DesubTree := d292 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 2 d288_l2 = true := checkDesubChildren_cons_of d292_ok d288_l3_ok
private def d293 : DesubTree := (DG 2 1)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 1) d293 = true := rfl
private def d288_l1 : List DesubTree := d293 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 1 d288_l1 = true := checkDesubChildren_cons_of d293_ok d288_l2_ok
private def d294 : DesubTree := (DG 2 1)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0).setP 3 0) d294 = true := rfl
private def d288_l0 : List DesubTree := d294 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) 3 F 0 d288_l0 = true := checkDesubChildren_cons_of d294_ok d288_l1_ok
private def d288 : DesubTree := BP 3 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8).setS 2 0) d288 = true := checkDesubTree_branchP_of rfl d288_l0_ok
private def d287_l0 : List DesubTree := d288 :: d287_tl
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8) 2 T 0 d287_l0 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d287 : DesubTree := BS 2 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 8) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d286_l8 : List DesubTree := d287 :: d286_tl
private theorem d286_l8_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 8 d286_l8 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d295 : DesubTree := (DG 2 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 7) d295 = true := rfl
private def d286_l7 : List DesubTree := d295 :: d286_l8
private theorem d286_l7_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 7 d286_l7 = true := checkDesubChildren_cons_of d295_ok d286_l8_ok
private def d296 : DesubTree := (DG 2 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 6) d296 = true := rfl
private def d286_l6 : List DesubTree := d296 :: d286_l7
private theorem d286_l6_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 6 d286_l6 = true := checkDesubChildren_cons_of d296_ok d286_l7_ok
private def d297_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d297_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5) 2 T 1 d297_tl = true := rfl
private def d298_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])]
private theorem d298_tl_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 6 d298_tl = true := rfl
private def d299 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 5) d299 = true := rfl
private def d298_l5 : List DesubTree := d299 :: d298_tl
private theorem d298_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 5 d298_l5 = true := checkDesubChildren_cons_of d299_ok d298_tl_ok
private def d300 : DesubTree := (DG 2 1)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 4) d300 = true := rfl
private def d298_l4 : List DesubTree := d300 :: d298_l5
private theorem d298_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 4 d298_l4 = true := checkDesubChildren_cons_of d300_ok d298_l5_ok
private def d301 : DesubTree := (DG 2 1)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 3) d301 = true := rfl
private def d298_l3 : List DesubTree := d301 :: d298_l4
private theorem d298_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 3 d298_l3 = true := checkDesubChildren_cons_of d301_ok d298_l4_ok
private def d302 : DesubTree := (DG 2 1)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 2) d302 = true := rfl
private def d298_l2 : List DesubTree := d302 :: d298_l3
private theorem d298_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 2 d298_l2 = true := checkDesubChildren_cons_of d302_ok d298_l3_ok
private def d303 : DesubTree := (DG 2 1)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 1) d303 = true := rfl
private def d298_l1 : List DesubTree := d303 :: d298_l2
private theorem d298_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 1 d298_l1 = true := checkDesubChildren_cons_of d303_ok d298_l2_ok
private def d304 : DesubTree := (DG 2 1)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0).setP 3 0) d304 = true := rfl
private def d298_l0 : List DesubTree := d304 :: d298_l1
private theorem d298_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) 3 F 0 d298_l0 = true := checkDesubChildren_cons_of d304_ok d298_l1_ok
private def d298 : DesubTree := BP 3 d298_l0
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2316 (((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5).setS 2 0) d298 = true := checkDesubTree_branchP_of rfl d298_l0_ok
private def d297_l0 : List DesubTree := d298 :: d297_tl
private theorem d297_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5) 2 T 0 d297_l0 = true := checkDesubChildren_cons_of d298_ok d297_tl_ok
private def d297 : DesubTree := BS 2 d297_l0
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 5) d297 = true := checkDesubTree_branchS_of rfl d297_l0_ok
private def d286_l5 : List DesubTree := d297 :: d286_l6
private theorem d286_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 5 d286_l5 = true := checkDesubChildren_cons_of d297_ok d286_l6_ok
private def d305 : DesubTree := (DG 2 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 4) d305 = true := rfl
private def d286_l4 : List DesubTree := d305 :: d286_l5
private theorem d286_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 4 d286_l4 = true := checkDesubChildren_cons_of d305_ok d286_l5_ok
private def d306 : DesubTree := (DG 2 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 3) d306 = true := rfl
private def d286_l3 : List DesubTree := d306 :: d286_l4
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 3 d286_l3 = true := checkDesubChildren_cons_of d306_ok d286_l4_ok
private def d307 : DesubTree := (DG 2 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 2) d307 = true := rfl
private def d286_l2 : List DesubTree := d307 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 2 d286_l2 = true := checkDesubChildren_cons_of d307_ok d286_l3_ok
private def d308 : DesubTree := (DG 2 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 1) d308 = true := rfl
private def d286_l1 : List DesubTree := d308 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 1 d286_l1 = true := checkDesubChildren_cons_of d308_ok d286_l2_ok
private def d309 : DesubTree := (DG 2 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2316 ((((A0.setS 0 0).setP 2 5).setS 3 0).setP 0 0) d309 = true := rfl
private def d286_l0 : List DesubTree := d309 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) 0 F 0 d286_l0 = true := checkDesubChildren_cons_of d309_ok d286_l1_ok
private def d286 : DesubTree := BP 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2316 (((A0.setS 0 0).setP 2 5).setS 3 0) d286 = true := checkDesubTree_branchP_of rfl d286_l0_ok
private def d285_l0 : List DesubTree := d286 :: d285_tl
private theorem d285_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 5) 3 T 0 d285_l0 = true := checkDesubChildren_cons_of d286_ok d285_tl_ok
private def d285 : DesubTree := BS 3 d285_l0
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 5) d285 = true := checkDesubTree_branchS_of rfl d285_l0_ok
private def d257_l5 : List DesubTree := d285 :: d257_l6
private theorem d257_l5_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 5 d257_l5 = true := checkDesubChildren_cons_of d285_ok d257_l6_ok
private def d310 : DesubTree := (DG 1 1)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 4) d310 = true := rfl
private def d257_l4 : List DesubTree := d310 :: d257_l5
private theorem d257_l4_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 4 d257_l4 = true := checkDesubChildren_cons_of d310_ok d257_l5_ok
private def d311 : DesubTree := (DG 1 1)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 3) d311 = true := rfl
private def d257_l3 : List DesubTree := d311 :: d257_l4
private theorem d257_l3_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 3 d257_l3 = true := checkDesubChildren_cons_of d311_ok d257_l4_ok
private def d312 : DesubTree := (DG 1 1)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 2) d312 = true := rfl
private def d257_l2 : List DesubTree := d312 :: d257_l3
private theorem d257_l2_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 2 d257_l2 = true := checkDesubChildren_cons_of d312_ok d257_l3_ok
private def d313 : DesubTree := (DG 1 1)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 1) d313 = true := rfl
private def d257_l1 : List DesubTree := d313 :: d257_l2
private theorem d257_l1_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 1 d257_l1 = true := checkDesubChildren_cons_of d313_ok d257_l2_ok
private def d314 : DesubTree := (DG 1 1)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2316 ((A0.setS 0 0).setP 2 0) d314 = true := rfl
private def d257_l0 : List DesubTree := d314 :: d257_l1
private theorem d257_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 (A0.setS 0 0) 2 F 0 d257_l0 = true := checkDesubChildren_cons_of d314_ok d257_l1_ok
private def d257 : DesubTree := BP 2 d257_l0
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2316 (A0.setS 0 0) d257 = true := checkDesubTree_branchP_of rfl d257_l0_ok
private def d169_l0 : List DesubTree := d257 :: d169_l1
private theorem d169_l0_ok : checkDesubChildren certSigmaS1Tbl st_2316 A0 0 T 0 d169_l0 = true := checkDesubChildren_cons_of d257_ok d169_l1_ok
private def d169 : DesubTree := BS 0 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2316 A0 d169 = true := checkDesubTree_branchS_of rfl d169_l0_ok
private theorem st_2316_ok : ∃ st mv, certSigmaS1Tbl.get 2316 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2316) (mv := MD d169) rfl (checkSigmaMove_desub_of rfl d169_ok)

private def st_2317 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d315_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 7 d315_tl = true := rfl
private def d316 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 6) d316 = true := rfl
private def d315_l6 : List DesubTree := d316 :: d315_tl
private theorem d315_l6_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 6 d315_l6 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 5) d317 = true := rfl
private def d315_l5 : List DesubTree := d317 :: d315_l6
private theorem d315_l5_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 5 d315_l5 = true := checkDesubChildren_cons_of d317_ok d315_l6_ok
private def d318 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 4) d318 = true := rfl
private def d315_l4 : List DesubTree := d318 :: d315_l5
private theorem d315_l4_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 4 d315_l4 = true := checkDesubChildren_cons_of d318_ok d315_l5_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 3) d319 = true := rfl
private def d315_l3 : List DesubTree := d319 :: d315_l4
private theorem d315_l3_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 3 d315_l3 = true := checkDesubChildren_cons_of d319_ok d315_l4_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 2) d320 = true := rfl
private def d315_l2 : List DesubTree := d320 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 2 d315_l2 = true := checkDesubChildren_cons_of d320_ok d315_l3_ok
private def d321_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d321_tl_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 1) 1 F 4 d321_tl = true := rfl
private def d322_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d322_tl_ok : checkDesubChildren certSigmaS1Tbl st_2317 ((A0.setS 0 1).setP 1 3) 2 T 0 d322_tl = true := rfl
private def d322 : DesubTree := BS 2 d322_tl
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 1).setP 1 3) d322 = true := checkDesubTree_branchS_of rfl d322_tl_ok
private def d321_l3 : List DesubTree := d322 :: d321_tl
private theorem d321_l3_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 1) 1 F 3 d321_l3 = true := checkDesubChildren_cons_of d322_ok d321_tl_ok
private def d323 : DesubTree := (DG 1 1)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 1).setP 1 2) d323 = true := rfl
private def d321_l2 : List DesubTree := d323 :: d321_l3
private theorem d321_l2_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 1) 1 F 2 d321_l2 = true := checkDesubChildren_cons_of d323_ok d321_l3_ok
private def d324 : DesubTree := (DG 1 1)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 1).setP 1 1) d324 = true := rfl
private def d321_l1 : List DesubTree := d324 :: d321_l2
private theorem d321_l1_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 1) 1 F 1 d321_l1 = true := checkDesubChildren_cons_of d324_ok d321_l2_ok
private def d325 : DesubTree := (DG 1 1)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 1).setP 1 0) d325 = true := rfl
private def d321_l0 : List DesubTree := d325 :: d321_l1
private theorem d321_l0_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 1) 1 F 0 d321_l0 = true := checkDesubChildren_cons_of d325_ok d321_l1_ok
private def d321 : DesubTree := BP 1 d321_l0
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 1) d321 = true := checkDesubTree_branchP_of rfl d321_l0_ok
private def d315_l1 : List DesubTree := d321 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 1 d315_l1 = true := checkDesubChildren_cons_of d321_ok d315_l2_ok
private def d326_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d326_tl_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 0) 1 F 4 d326_tl = true := rfl
private def d327 : DesubTree := (DG 1 1)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 0).setP 1 3) d327 = true := rfl
private def d326_l3 : List DesubTree := d327 :: d326_tl
private theorem d326_l3_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 0) 1 F 3 d326_l3 = true := checkDesubChildren_cons_of d327_ok d326_tl_ok
private def d328 : DesubTree := (DG 1 1)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 0).setP 1 2) d328 = true := rfl
private def d326_l2 : List DesubTree := d328 :: d326_l3
private theorem d326_l2_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 0) 1 F 2 d326_l2 = true := checkDesubChildren_cons_of d328_ok d326_l3_ok
private def d329 : DesubTree := (DG 1 1)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 0).setP 1 1) d329 = true := rfl
private def d326_l1 : List DesubTree := d329 :: d326_l2
private theorem d326_l1_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 0) 1 F 1 d326_l1 = true := checkDesubChildren_cons_of d329_ok d326_l2_ok
private def d330 : DesubTree := (DG 1 1)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2317 ((A0.setS 0 0).setP 1 0) d330 = true := rfl
private def d326_l0 : List DesubTree := d330 :: d326_l1
private theorem d326_l0_ok : checkDesubChildren certSigmaS1Tbl st_2317 (A0.setS 0 0) 1 F 0 d326_l0 = true := checkDesubChildren_cons_of d330_ok d326_l1_ok
private def d326 : DesubTree := BP 1 d326_l0
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2317 (A0.setS 0 0) d326 = true := checkDesubTree_branchP_of rfl d326_l0_ok
private def d315_l0 : List DesubTree := d326 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl st_2317 A0 0 T 0 d315_l0 = true := checkDesubChildren_cons_of d326_ok d315_l1_ok
private def d315 : DesubTree := BS 0 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2317 A0 d315 = true := checkDesubTree_branchS_of rfl d315_l0_ok
private theorem st_2317_ok : ∃ st mv, certSigmaS1Tbl.get 2317 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2317) (mv := MD d315) rfl (checkSigmaMove_desub_of rfl d315_ok)

private def st_2318 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d331_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 7 d331_tl = true := rfl
private def d332 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 6) d332 = true := rfl
private def d331_l6 : List DesubTree := d332 :: d331_tl
private theorem d331_l6_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 6 d331_l6 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d333 : DesubTree := (DL 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 5) d333 = true := rfl
private def d331_l5 : List DesubTree := d333 :: d331_l6
private theorem d331_l5_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 5 d331_l5 = true := checkDesubChildren_cons_of d333_ok d331_l6_ok
private def d334 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 4) d334 = true := rfl
private def d331_l4 : List DesubTree := d334 :: d331_l5
private theorem d331_l4_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 4 d331_l4 = true := checkDesubChildren_cons_of d334_ok d331_l5_ok
private def d335 : DesubTree := (DL 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 3) d335 = true := rfl
private def d331_l3 : List DesubTree := d335 :: d331_l4
private theorem d331_l3_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 3 d331_l3 = true := checkDesubChildren_cons_of d335_ok d331_l4_ok
private def d336 : DesubTree := (DL 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 2) d336 = true := rfl
private def d331_l2 : List DesubTree := d336 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 2 d331_l2 = true := checkDesubChildren_cons_of d336_ok d331_l3_ok
private def d337_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 1) 1 F 4 d337_tl = true := rfl
private def d338_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS1Tbl st_2318 ((A0.setS 0 1).setP 1 3) 2 T 0 d338_tl = true := rfl
private def d338 : DesubTree := BS 2 d338_tl
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 1).setP 1 3) d338 = true := checkDesubTree_branchS_of rfl d338_tl_ok
private def d337_l3 : List DesubTree := d338 :: d337_tl
private theorem d337_l3_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 1) 1 F 3 d337_l3 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DG 1 1)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 1).setP 1 2) d339 = true := rfl
private def d337_l2 : List DesubTree := d339 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 1) 1 F 2 d337_l2 = true := checkDesubChildren_cons_of d339_ok d337_l3_ok
private def d340 : DesubTree := (DG 1 1)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 1).setP 1 1) d340 = true := rfl
private def d337_l1 : List DesubTree := d340 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 1) 1 F 1 d337_l1 = true := checkDesubChildren_cons_of d340_ok d337_l2_ok
private def d341 : DesubTree := (DG 1 1)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 1).setP 1 0) d341 = true := rfl
private def d337_l0 : List DesubTree := d341 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 1) 1 F 0 d337_l0 = true := checkDesubChildren_cons_of d341_ok d337_l1_ok
private def d337 : DesubTree := BP 1 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 1) d337 = true := checkDesubTree_branchP_of rfl d337_l0_ok
private def d331_l1 : List DesubTree := d337 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 1 d331_l1 = true := checkDesubChildren_cons_of d337_ok d331_l2_ok
private def d342_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d342_tl_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 0) 1 F 4 d342_tl = true := rfl
private def d343 : DesubTree := (DG 1 1)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 0).setP 1 3) d343 = true := rfl
private def d342_l3 : List DesubTree := d343 :: d342_tl
private theorem d342_l3_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 0) 1 F 3 d342_l3 = true := checkDesubChildren_cons_of d343_ok d342_tl_ok
private def d344 : DesubTree := (DG 1 1)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 0).setP 1 2) d344 = true := rfl
private def d342_l2 : List DesubTree := d344 :: d342_l3
private theorem d342_l2_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 0) 1 F 2 d342_l2 = true := checkDesubChildren_cons_of d344_ok d342_l3_ok
private def d345 : DesubTree := (DG 1 1)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 0).setP 1 1) d345 = true := rfl
private def d342_l1 : List DesubTree := d345 :: d342_l2
private theorem d342_l1_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 0) 1 F 1 d342_l1 = true := checkDesubChildren_cons_of d345_ok d342_l2_ok
private def d346 : DesubTree := (DG 1 1)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2318 ((A0.setS 0 0).setP 1 0) d346 = true := rfl
private def d342_l0 : List DesubTree := d346 :: d342_l1
private theorem d342_l0_ok : checkDesubChildren certSigmaS1Tbl st_2318 (A0.setS 0 0) 1 F 0 d342_l0 = true := checkDesubChildren_cons_of d346_ok d342_l1_ok
private def d342 : DesubTree := BP 1 d342_l0
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2318 (A0.setS 0 0) d342 = true := checkDesubTree_branchP_of rfl d342_l0_ok
private def d331_l0 : List DesubTree := d342 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS1Tbl st_2318 A0 0 T 0 d331_l0 = true := checkDesubChildren_cons_of d342_ok d331_l1_ok
private def d331 : DesubTree := BS 0 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2318 A0 d331 = true := checkDesubTree_branchS_of rfl d331_l0_ok
private theorem st_2318_ok : ∃ st mv, certSigmaS1Tbl.get 2318 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2318) (mv := MD d331) rfl (checkSigmaMove_desub_of rfl d331_ok)

private def st_2319 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d347_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 7 d347_tl = true := rfl
private def d348 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 6) d348 = true := rfl
private def d347_l6 : List DesubTree := d348 :: d347_tl
private theorem d347_l6_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 6 d347_l6 = true := checkDesubChildren_cons_of d348_ok d347_tl_ok
private def d349 : DesubTree := (DL 0)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 5) d349 = true := rfl
private def d347_l5 : List DesubTree := d349 :: d347_l6
private theorem d347_l5_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 5 d347_l5 = true := checkDesubChildren_cons_of d349_ok d347_l6_ok
private def d350 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 4) d350 = true := rfl
private def d347_l4 : List DesubTree := d350 :: d347_l5
private theorem d347_l4_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 4 d347_l4 = true := checkDesubChildren_cons_of d350_ok d347_l5_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 3) d351 = true := rfl
private def d347_l3 : List DesubTree := d351 :: d347_l4
private theorem d347_l3_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 3 d347_l3 = true := checkDesubChildren_cons_of d351_ok d347_l4_ok
private def d352 : DesubTree := (DL 0)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 2) d352 = true := rfl
private def d347_l2 : List DesubTree := d352 :: d347_l3
private theorem d347_l2_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 2 d347_l2 = true := checkDesubChildren_cons_of d352_ok d347_l3_ok
private def d353_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d353_tl_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 1) 1 F 4 d353_tl = true := rfl
private def d354_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d354_tl_ok : checkDesubChildren certSigmaS1Tbl st_2319 ((A0.setS 0 1).setP 1 3) 2 T 0 d354_tl = true := rfl
private def d354 : DesubTree := BS 2 d354_tl
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 1).setP 1 3) d354 = true := checkDesubTree_branchS_of rfl d354_tl_ok
private def d353_l3 : List DesubTree := d354 :: d353_tl
private theorem d353_l3_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 1) 1 F 3 d353_l3 = true := checkDesubChildren_cons_of d354_ok d353_tl_ok
private def d355 : DesubTree := (DG 1 1)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 1).setP 1 2) d355 = true := rfl
private def d353_l2 : List DesubTree := d355 :: d353_l3
private theorem d353_l2_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 1) 1 F 2 d353_l2 = true := checkDesubChildren_cons_of d355_ok d353_l3_ok
private def d356 : DesubTree := (DG 1 1)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 1).setP 1 1) d356 = true := rfl
private def d353_l1 : List DesubTree := d356 :: d353_l2
private theorem d353_l1_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 1) 1 F 1 d353_l1 = true := checkDesubChildren_cons_of d356_ok d353_l2_ok
private def d357 : DesubTree := (DG 1 1)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 1).setP 1 0) d357 = true := rfl
private def d353_l0 : List DesubTree := d357 :: d353_l1
private theorem d353_l0_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 1) 1 F 0 d353_l0 = true := checkDesubChildren_cons_of d357_ok d353_l1_ok
private def d353 : DesubTree := BP 1 d353_l0
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 1) d353 = true := checkDesubTree_branchP_of rfl d353_l0_ok
private def d347_l1 : List DesubTree := d353 :: d347_l2
private theorem d347_l1_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 1 d347_l1 = true := checkDesubChildren_cons_of d353_ok d347_l2_ok
private def d358_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 0) 1 F 4 d358_tl = true := rfl
private def d359 : DesubTree := (DG 1 1)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 0).setP 1 3) d359 = true := rfl
private def d358_l3 : List DesubTree := d359 :: d358_tl
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 0) 1 F 3 d358_l3 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d360 : DesubTree := (DG 1 1)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 0).setP 1 2) d360 = true := rfl
private def d358_l2 : List DesubTree := d360 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 0) 1 F 2 d358_l2 = true := checkDesubChildren_cons_of d360_ok d358_l3_ok
private def d361 : DesubTree := (DG 1 1)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 0).setP 1 1) d361 = true := rfl
private def d358_l1 : List DesubTree := d361 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 0) 1 F 1 d358_l1 = true := checkDesubChildren_cons_of d361_ok d358_l2_ok
private def d362 : DesubTree := (DG 1 1)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2319 ((A0.setS 0 0).setP 1 0) d362 = true := rfl
private def d358_l0 : List DesubTree := d362 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl st_2319 (A0.setS 0 0) 1 F 0 d358_l0 = true := checkDesubChildren_cons_of d362_ok d358_l1_ok
private def d358 : DesubTree := BP 1 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2319 (A0.setS 0 0) d358 = true := checkDesubTree_branchP_of rfl d358_l0_ok
private def d347_l0 : List DesubTree := d358 :: d347_l1
private theorem d347_l0_ok : checkDesubChildren certSigmaS1Tbl st_2319 A0 0 T 0 d347_l0 = true := checkDesubChildren_cons_of d358_ok d347_l1_ok
private def d347 : DesubTree := BS 0 d347_l0
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2319 A0 d347 = true := checkDesubTree_branchS_of rfl d347_l0_ok
private theorem st_2319_ok : ∃ st mv, certSigmaS1Tbl.get 2319 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2319) (mv := MD d347) rfl (checkSigmaMove_desub_of rfl d347_ok)

private def st_2320 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d363_tl : List DesubTree := [(DL 0)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 10 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl st_2320 (A0.setS 0 9) 1 F 4 d364_tl = true := rfl
private def d365_tl : List DesubTree := [(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 663 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl st_2320 ((A0.setS 0 9).setP 1 3) 2 T 0 d365_tl = true := rfl
private def d365 : DesubTree := BS 2 d365_tl
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2320 ((A0.setS 0 9).setP 1 3) d365 = true := checkDesubTree_branchS_of rfl d365_tl_ok
private def d364_l3 : List DesubTree := d365 :: d364_tl
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl st_2320 (A0.setS 0 9) 1 F 3 d364_l3 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DR 1)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2320 ((A0.setS 0 9).setP 1 2) d366 = true := rfl
private def d364_l2 : List DesubTree := d366 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl st_2320 (A0.setS 0 9) 1 F 2 d364_l2 = true := checkDesubChildren_cons_of d366_ok d364_l3_ok
private def d367 : DesubTree := (DR 1)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2320 ((A0.setS 0 9).setP 1 1) d367 = true := rfl
private def d364_l1 : List DesubTree := d367 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl st_2320 (A0.setS 0 9) 1 F 1 d364_l1 = true := checkDesubChildren_cons_of d367_ok d364_l2_ok
private def d368 : DesubTree := (DR 1)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2320 ((A0.setS 0 9).setP 1 0) d368 = true := rfl
private def d364_l0 : List DesubTree := d368 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl st_2320 (A0.setS 0 9) 1 F 0 d364_l0 = true := checkDesubChildren_cons_of d368_ok d364_l1_ok
private def d364 : DesubTree := BP 1 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 9) d364 = true := checkDesubTree_branchP_of rfl d364_l0_ok
private def d363_l9 : List DesubTree := d364 :: d363_tl
private theorem d363_l9_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 9 d363_l9 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 8) d369 = true := rfl
private def d363_l8 : List DesubTree := d369 :: d363_l9
private theorem d363_l8_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 8 d363_l8 = true := checkDesubChildren_cons_of d369_ok d363_l9_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 7) d370 = true := rfl
private def d363_l7 : List DesubTree := d370 :: d363_l8
private theorem d363_l7_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 7 d363_l7 = true := checkDesubChildren_cons_of d370_ok d363_l8_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 6) d371 = true := rfl
private def d363_l6 : List DesubTree := d371 :: d363_l7
private theorem d363_l6_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 6 d363_l6 = true := checkDesubChildren_cons_of d371_ok d363_l7_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 5) d372 = true := rfl
private def d363_l5 : List DesubTree := d372 :: d363_l6
private theorem d363_l5_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 5 d363_l5 = true := checkDesubChildren_cons_of d372_ok d363_l6_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 4) d373 = true := rfl
private def d363_l4 : List DesubTree := d373 :: d363_l5
private theorem d363_l4_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 4 d363_l4 = true := checkDesubChildren_cons_of d373_ok d363_l5_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 3) d374 = true := rfl
private def d363_l3 : List DesubTree := d374 :: d363_l4
private theorem d363_l3_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 3 d363_l3 = true := checkDesubChildren_cons_of d374_ok d363_l4_ok
private def d375 : DesubTree := (DL 0)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 2) d375 = true := rfl
private def d363_l2 : List DesubTree := d375 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 2 d363_l2 = true := checkDesubChildren_cons_of d375_ok d363_l3_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 1) d376 = true := rfl
private def d363_l1 : List DesubTree := d376 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 1 d363_l1 = true := checkDesubChildren_cons_of d376_ok d363_l2_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2320 (A0.setS 0 0) d377 = true := rfl
private def d363_l0 : List DesubTree := d377 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS1Tbl st_2320 A0 0 T 0 d363_l0 = true := checkDesubChildren_cons_of d377_ok d363_l1_ok
private def d363 : DesubTree := BS 0 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2320 A0 d363 = true := checkDesubTree_branchS_of rfl d363_l0_ok
private theorem st_2320_ok : ∃ st mv, certSigmaS1Tbl.get 2320 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2320) (mv := MD d363) rfl (checkSigmaMove_desub_of rfl d363_ok)

private def st_2321 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d378_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS1Tbl st_2321 A0 0 T 0 d378_tl = true := rfl
private def d378 : DesubTree := BS 0 d378_tl
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2321 A0 d378 = true := checkDesubTree_branchS_of rfl d378_tl_ok
private theorem st_2321_ok : ∃ st mv, certSigmaS1Tbl.get 2321 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2321) (mv := MD d378) rfl (checkSigmaMove_desub_of rfl d378_ok)

private def st_2322 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d379_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d379_tl_ok : checkDesubChildren certSigmaS1Tbl st_2322 A0 0 T 0 d379_tl = true := rfl
private def d379 : DesubTree := BS 0 d379_tl
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2322 A0 d379 = true := checkDesubTree_branchS_of rfl d379_tl_ok
private theorem st_2322_ok : ∃ st mv, certSigmaS1Tbl.get 2322 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2322) (mv := MD d379) rfl (checkSigmaMove_desub_of rfl d379_ok)

private def st_2323 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d380_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d380_tl_ok : checkDesubChildren certSigmaS1Tbl st_2323 A0 0 T 0 d380_tl = true := rfl
private def d380 : DesubTree := BS 0 d380_tl
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2323 A0 d380 = true := checkDesubTree_branchS_of rfl d380_tl_ok
private theorem st_2323_ok : ∃ st mv, certSigmaS1Tbl.get 2323 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2323) (mv := MD d380) rfl (checkSigmaMove_desub_of rfl d380_ok)

private def st_2324 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d381_tl : List DesubTree := [(DL 0)]
private theorem d381_tl_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 10 d381_tl = true := rfl
private def d382_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl st_2324 (A0.setS 0 9) 1 F 4 d382_tl = true := rfl
private def d383_tl : List DesubTree := [(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 836 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl st_2324 ((A0.setS 0 9).setP 1 3) 2 T 0 d383_tl = true := rfl
private def d383 : DesubTree := BS 2 d383_tl
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2324 ((A0.setS 0 9).setP 1 3) d383 = true := checkDesubTree_branchS_of rfl d383_tl_ok
private def d382_l3 : List DesubTree := d383 :: d382_tl
private theorem d382_l3_ok : checkDesubChildren certSigmaS1Tbl st_2324 (A0.setS 0 9) 1 F 3 d382_l3 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d384 : DesubTree := (DR 1)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2324 ((A0.setS 0 9).setP 1 2) d384 = true := rfl
private def d382_l2 : List DesubTree := d384 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl st_2324 (A0.setS 0 9) 1 F 2 d382_l2 = true := checkDesubChildren_cons_of d384_ok d382_l3_ok
private def d385 : DesubTree := (DR 1)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2324 ((A0.setS 0 9).setP 1 1) d385 = true := rfl
private def d382_l1 : List DesubTree := d385 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl st_2324 (A0.setS 0 9) 1 F 1 d382_l1 = true := checkDesubChildren_cons_of d385_ok d382_l2_ok
private def d386 : DesubTree := (DR 1)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2324 ((A0.setS 0 9).setP 1 0) d386 = true := rfl
private def d382_l0 : List DesubTree := d386 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl st_2324 (A0.setS 0 9) 1 F 0 d382_l0 = true := checkDesubChildren_cons_of d386_ok d382_l1_ok
private def d382 : DesubTree := BP 1 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 9) d382 = true := checkDesubTree_branchP_of rfl d382_l0_ok
private def d381_l9 : List DesubTree := d382 :: d381_tl
private theorem d381_l9_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 9 d381_l9 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d387 : DesubTree := (DL 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 8) d387 = true := rfl
private def d381_l8 : List DesubTree := d387 :: d381_l9
private theorem d381_l8_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 8 d381_l8 = true := checkDesubChildren_cons_of d387_ok d381_l9_ok
private def d388 : DesubTree := (DL 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 7) d388 = true := rfl
private def d381_l7 : List DesubTree := d388 :: d381_l8
private theorem d381_l7_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 7 d381_l7 = true := checkDesubChildren_cons_of d388_ok d381_l8_ok
private def d389 : DesubTree := (DL 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 6) d389 = true := rfl
private def d381_l6 : List DesubTree := d389 :: d381_l7
private theorem d381_l6_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 6 d381_l6 = true := checkDesubChildren_cons_of d389_ok d381_l7_ok
private def d390 : DesubTree := (DL 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 5) d390 = true := rfl
private def d381_l5 : List DesubTree := d390 :: d381_l6
private theorem d381_l5_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 5 d381_l5 = true := checkDesubChildren_cons_of d390_ok d381_l6_ok
private def d391 : DesubTree := (DL 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 4) d391 = true := rfl
private def d381_l4 : List DesubTree := d391 :: d381_l5
private theorem d381_l4_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 4 d381_l4 = true := checkDesubChildren_cons_of d391_ok d381_l5_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 3) d392 = true := rfl
private def d381_l3 : List DesubTree := d392 :: d381_l4
private theorem d381_l3_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 3 d381_l3 = true := checkDesubChildren_cons_of d392_ok d381_l4_ok
private def d393 : DesubTree := (DL 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 2) d393 = true := rfl
private def d381_l2 : List DesubTree := d393 :: d381_l3
private theorem d381_l2_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 2 d381_l2 = true := checkDesubChildren_cons_of d393_ok d381_l3_ok
private def d394 : DesubTree := (DL 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 1) d394 = true := rfl
private def d381_l1 : List DesubTree := d394 :: d381_l2
private theorem d381_l1_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 1 d381_l1 = true := checkDesubChildren_cons_of d394_ok d381_l2_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2324 (A0.setS 0 0) d395 = true := rfl
private def d381_l0 : List DesubTree := d395 :: d381_l1
private theorem d381_l0_ok : checkDesubChildren certSigmaS1Tbl st_2324 A0 0 T 0 d381_l0 = true := checkDesubChildren_cons_of d395_ok d381_l1_ok
private def d381 : DesubTree := BS 0 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2324 A0 d381 = true := checkDesubTree_branchS_of rfl d381_l0_ok
private theorem st_2324_ok : ∃ st mv, certSigmaS1Tbl.get 2324 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2324) (mv := MD d381) rfl (checkSigmaMove_desub_of rfl d381_ok)

private def st_2325 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d396_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d396_tl_ok : checkDesubChildren certSigmaS1Tbl st_2325 A0 0 T 0 d396_tl = true := rfl
private def d396 : DesubTree := BS 0 d396_tl
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2325 A0 d396 = true := checkDesubTree_branchS_of rfl d396_tl_ok
private theorem st_2325_ok : ∃ st mv, certSigmaS1Tbl.get 2325 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2325) (mv := MD d396) rfl (checkSigmaMove_desub_of rfl d396_ok)

private def st_2326 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d397_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d397_tl_ok : checkDesubChildren certSigmaS1Tbl st_2326 A0 0 T 0 d397_tl = true := rfl
private def d397 : DesubTree := BS 0 d397_tl
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2326 A0 d397 = true := checkDesubTree_branchS_of rfl d397_tl_ok
private theorem st_2326_ok : ∃ st mv, certSigmaS1Tbl.get 2326 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2326) (mv := MD d397) rfl (checkSigmaMove_desub_of rfl d397_ok)

private def st_2327 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 15)
private def d398_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d398_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 8 d398_tl = true := rfl
private def d399_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d399_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 7) 1 F 3 d399_tl = true := rfl
private def d400_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d400_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 8 d400_tl = true := rfl
private def d401_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d401_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 3 d401_tl = true := rfl
private def d402_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 5 d402_tl = true := rfl
private def d403 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2).setS 1 4) d403 = true := rfl
private def d402_l4 : List DesubTree := d403 :: d402_tl
private theorem d402_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 4 d402_l4 = true := checkDesubChildren_cons_of d403_ok d402_tl_ok
private def d404 : DesubTree := (DG 0 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2).setS 1 3) d404 = true := rfl
private def d402_l3 : List DesubTree := d404 :: d402_l4
private theorem d402_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 3 d402_l3 = true := checkDesubChildren_cons_of d404_ok d402_l4_ok
private def d405 : DesubTree := (DG 0 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2).setS 1 2) d405 = true := rfl
private def d402_l2 : List DesubTree := d405 :: d402_l3
private theorem d402_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 2 d402_l2 = true := checkDesubChildren_cons_of d405_ok d402_l3_ok
private def d406 : DesubTree := (DG 0 0)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2).setS 1 1) d406 = true := rfl
private def d402_l1 : List DesubTree := d406 :: d402_l2
private theorem d402_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 1 d402_l1 = true := checkDesubChildren_cons_of d406_ok d402_l2_ok
private def d407 : DesubTree := (DG 0 0)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2).setS 1 0) d407 = true := rfl
private def d402_l0 : List DesubTree := d407 :: d402_l1
private theorem d402_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) 1 T 0 d402_l0 = true := checkDesubChildren_cons_of d407_ok d402_l1_ok
private def d402 : DesubTree := BS 1 d402_l0
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) d402 = true := checkDesubTree_branchS_of rfl d402_l0_ok
private def d401_l2 : List DesubTree := d402 :: d401_tl
private theorem d401_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 2 d401_l2 = true := checkDesubChildren_cons_of d402_ok d401_tl_ok
private def d408 : DesubTree := (DG 1 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 1) d408 = true := rfl
private def d401_l1 : List DesubTree := d408 :: d401_l2
private theorem d401_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 1 d401_l1 = true := checkDesubChildren_cons_of d408_ok d401_l2_ok
private def d409 : DesubTree := (DG 1 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 0) d409 = true := rfl
private def d401_l0 : List DesubTree := d409 :: d401_l1
private theorem d401_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 0 d401_l0 = true := checkDesubChildren_cons_of d409_ok d401_l1_ok
private def d401 : DesubTree := BP 0 d401_l0
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 7) d401 = true := checkDesubTree_branchP_of rfl d401_l0_ok
private def d400_l7 : List DesubTree := d401 :: d400_tl
private theorem d400_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 7 d400_l7 = true := checkDesubChildren_cons_of d401_ok d400_tl_ok
private def d410 : DesubTree := (DG 4 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 6) d410 = true := rfl
private def d400_l6 : List DesubTree := d410 :: d400_l7
private theorem d400_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 6 d400_l6 = true := checkDesubChildren_cons_of d410_ok d400_l7_ok
private def d411 : DesubTree := (DG 4 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 5) d411 = true := rfl
private def d400_l5 : List DesubTree := d411 :: d400_l6
private theorem d400_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 5 d400_l5 = true := checkDesubChildren_cons_of d411_ok d400_l6_ok
private def d412_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d412_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 3 d412_tl = true := rfl
private def d413_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d413_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 5 d413_tl = true := rfl
private def d414 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2).setS 1 4) d414 = true := rfl
private def d413_l4 : List DesubTree := d414 :: d413_tl
private theorem d413_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 4 d413_l4 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d415 : DesubTree := (DG 0 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2).setS 1 3) d415 = true := rfl
private def d413_l3 : List DesubTree := d415 :: d413_l4
private theorem d413_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 3 d413_l3 = true := checkDesubChildren_cons_of d415_ok d413_l4_ok
private def d416 : DesubTree := (DG 0 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2).setS 1 2) d416 = true := rfl
private def d413_l2 : List DesubTree := d416 :: d413_l3
private theorem d413_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 2 d413_l2 = true := checkDesubChildren_cons_of d416_ok d413_l3_ok
private def d417 : DesubTree := (DG 0 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2).setS 1 1) d417 = true := rfl
private def d413_l1 : List DesubTree := d417 :: d413_l2
private theorem d413_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 1 d413_l1 = true := checkDesubChildren_cons_of d417_ok d413_l2_ok
private def d418 : DesubTree := (DG 0 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2).setS 1 0) d418 = true := rfl
private def d413_l0 : List DesubTree := d418 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) 1 T 0 d413_l0 = true := checkDesubChildren_cons_of d418_ok d413_l1_ok
private def d413 : DesubTree := BS 1 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) d413 = true := checkDesubTree_branchS_of rfl d413_l0_ok
private def d412_l2 : List DesubTree := d413 :: d412_tl
private theorem d412_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 2 d412_l2 = true := checkDesubChildren_cons_of d413_ok d412_tl_ok
private def d419 : DesubTree := (DG 1 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 1) d419 = true := rfl
private def d412_l1 : List DesubTree := d419 :: d412_l2
private theorem d412_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 1 d412_l1 = true := checkDesubChildren_cons_of d419_ok d412_l2_ok
private def d420 : DesubTree := (DG 1 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 0) d420 = true := rfl
private def d412_l0 : List DesubTree := d420 :: d412_l1
private theorem d412_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 0 d412_l0 = true := checkDesubChildren_cons_of d420_ok d412_l1_ok
private def d412 : DesubTree := BP 0 d412_l0
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 4) d412 = true := checkDesubTree_branchP_of rfl d412_l0_ok
private def d400_l4 : List DesubTree := d412 :: d400_l5
private theorem d400_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 4 d400_l4 = true := checkDesubChildren_cons_of d412_ok d400_l5_ok
private def d421 : DesubTree := (DG 4 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 3) d421 = true := rfl
private def d400_l3 : List DesubTree := d421 :: d400_l4
private theorem d400_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 3 d400_l3 = true := checkDesubChildren_cons_of d421_ok d400_l4_ok
private def d422 : DesubTree := (DG 4 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 2) d422 = true := rfl
private def d400_l2 : List DesubTree := d422 :: d400_l3
private theorem d400_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 2 d400_l2 = true := checkDesubChildren_cons_of d422_ok d400_l3_ok
private def d423 : DesubTree := (DG 4 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 1) d423 = true := rfl
private def d400_l1 : List DesubTree := d423 :: d400_l2
private theorem d400_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 1 d400_l1 = true := checkDesubChildren_cons_of d423_ok d400_l2_ok
private def d424 : DesubTree := (DG 4 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 7).setP 1 2).setS 2 0) d424 = true := rfl
private def d400_l0 : List DesubTree := d424 :: d400_l1
private theorem d400_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) 2 T 0 d400_l0 = true := checkDesubChildren_cons_of d424_ok d400_l1_ok
private def d400 : DesubTree := BS 2 d400_l0
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 2) d400 = true := checkDesubTree_branchS_of rfl d400_l0_ok
private def d399_l2 : List DesubTree := d400 :: d399_tl
private theorem d399_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 7) 1 F 2 d399_l2 = true := checkDesubChildren_cons_of d400_ok d399_tl_ok
private def d425 : DesubTree := (DG 0 1)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 1) d425 = true := rfl
private def d399_l1 : List DesubTree := d425 :: d399_l2
private theorem d399_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 7) 1 F 1 d399_l1 = true := checkDesubChildren_cons_of d425_ok d399_l2_ok
private def d426 : DesubTree := (DG 0 1)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 7).setP 1 0) d426 = true := rfl
private def d399_l0 : List DesubTree := d426 :: d399_l1
private theorem d399_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 7) 1 F 0 d399_l0 = true := checkDesubChildren_cons_of d426_ok d399_l1_ok
private def d399 : DesubTree := BP 1 d399_l0
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 7) d399 = true := checkDesubTree_branchP_of rfl d399_l0_ok
private def d398_l7 : List DesubTree := d399 :: d398_tl
private theorem d398_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 7 d398_l7 = true := checkDesubChildren_cons_of d399_ok d398_tl_ok
private def d427_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d427_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 5 d427_tl = true := rfl
private def d428_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d428_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 7 d428_tl = true := rfl
private def d429_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d429_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 5 d429_tl = true := rfl
private def d430_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 4) 1 T 0 d430_tl = true := rfl
private def d430 : DesubTree := BS 1 d430_tl
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 4) d430 = true := checkDesubTree_branchS_of rfl d430_tl_ok
private def d429_l4 : List DesubTree := d430 :: d429_tl
private theorem d429_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 4 d429_l4 = true := checkDesubChildren_cons_of d430_ok d429_tl_ok
private def d431 : DesubTree := (DG 1 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 3) d431 = true := rfl
private def d429_l3 : List DesubTree := d431 :: d429_l4
private theorem d429_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 3 d429_l3 = true := checkDesubChildren_cons_of d431_ok d429_l4_ok
private def d432 : DesubTree := (DG 1 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 2) d432 = true := rfl
private def d429_l2 : List DesubTree := d432 :: d429_l3
private theorem d429_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 2 d429_l2 = true := checkDesubChildren_cons_of d432_ok d429_l3_ok
private def d433 : DesubTree := (DG 1 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 1) d433 = true := rfl
private def d429_l1 : List DesubTree := d433 :: d429_l2
private theorem d429_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 1 d429_l1 = true := checkDesubChildren_cons_of d433_ok d429_l2_ok
private def d434 : DesubTree := (DG 1 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 6).setP 1 4).setS 2 6).setP 0 0) d434 = true := rfl
private def d429_l0 : List DesubTree := d434 :: d429_l1
private theorem d429_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) 0 F 0 d429_l0 = true := checkDesubChildren_cons_of d434_ok d429_l1_ok
private def d429 : DesubTree := BP 0 d429_l0
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 6) d429 = true := checkDesubTree_branchP_of rfl d429_l0_ok
private def d428_l6 : List DesubTree := d429 :: d428_tl
private theorem d428_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 6 d428_l6 = true := checkDesubChildren_cons_of d429_ok d428_tl_ok
private def d435 : DesubTree := (DG 4 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 5) d435 = true := rfl
private def d428_l5 : List DesubTree := d435 :: d428_l6
private theorem d428_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 5 d428_l5 = true := checkDesubChildren_cons_of d435_ok d428_l6_ok
private def d436 : DesubTree := (DG 4 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 4) d436 = true := rfl
private def d428_l4 : List DesubTree := d436 :: d428_l5
private theorem d428_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 4 d428_l4 = true := checkDesubChildren_cons_of d436_ok d428_l5_ok
private def d437 : DesubTree := (DG 4 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 3) d437 = true := rfl
private def d428_l3 : List DesubTree := d437 :: d428_l4
private theorem d428_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 3 d428_l3 = true := checkDesubChildren_cons_of d437_ok d428_l4_ok
private def d438 : DesubTree := (DG 4 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 2) d438 = true := rfl
private def d428_l2 : List DesubTree := d438 :: d428_l3
private theorem d428_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 2 d428_l2 = true := checkDesubChildren_cons_of d438_ok d428_l3_ok
private def d439 : DesubTree := (DG 4 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 1) d439 = true := rfl
private def d428_l1 : List DesubTree := d439 :: d428_l2
private theorem d428_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 1 d428_l1 = true := checkDesubChildren_cons_of d439_ok d428_l2_ok
private def d440 : DesubTree := (DG 4 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 6).setP 1 4).setS 2 0) d440 = true := rfl
private def d428_l0 : List DesubTree := d440 :: d428_l1
private theorem d428_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) 2 T 0 d428_l0 = true := checkDesubChildren_cons_of d440_ok d428_l1_ok
private def d428 : DesubTree := BS 2 d428_l0
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 4) d428 = true := checkDesubTree_branchS_of rfl d428_l0_ok
private def d427_l4 : List DesubTree := d428 :: d427_tl
private theorem d427_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 4 d427_l4 = true := checkDesubChildren_cons_of d428_ok d427_tl_ok
private def d441 : DesubTree := (DG 0 1)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 3) d441 = true := rfl
private def d427_l3 : List DesubTree := d441 :: d427_l4
private theorem d427_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 3 d427_l3 = true := checkDesubChildren_cons_of d441_ok d427_l4_ok
private def d442 : DesubTree := (DG 0 1)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 2) d442 = true := rfl
private def d427_l2 : List DesubTree := d442 :: d427_l3
private theorem d427_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 2 d427_l2 = true := checkDesubChildren_cons_of d442_ok d427_l3_ok
private def d443 : DesubTree := (DG 0 1)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 1) d443 = true := rfl
private def d427_l1 : List DesubTree := d443 :: d427_l2
private theorem d427_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 1 d427_l1 = true := checkDesubChildren_cons_of d443_ok d427_l2_ok
private def d444 : DesubTree := (DG 0 1)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 6).setP 1 0) d444 = true := rfl
private def d427_l0 : List DesubTree := d444 :: d427_l1
private theorem d427_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 6) 1 F 0 d427_l0 = true := checkDesubChildren_cons_of d444_ok d427_l1_ok
private def d427 : DesubTree := BP 1 d427_l0
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 6) d427 = true := checkDesubTree_branchP_of rfl d427_l0_ok
private def d398_l6 : List DesubTree := d427 :: d398_l7
private theorem d398_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 6 d398_l6 = true := checkDesubChildren_cons_of d427_ok d398_l7_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 5) d445 = true := rfl
private def d398_l5 : List DesubTree := d445 :: d398_l6
private theorem d398_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 5 d398_l5 = true := checkDesubChildren_cons_of d445_ok d398_l6_ok
private def d446_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 4) 1 F 3 d446_tl = true := rfl
private def d447_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 8 d447_tl = true := rfl
private def d448_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d448_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 3 d448_tl = true := rfl
private def d449_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d449_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 5 d449_tl = true := rfl
private def d450 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2).setS 1 4) d450 = true := rfl
private def d449_l4 : List DesubTree := d450 :: d449_tl
private theorem d449_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 4 d449_l4 = true := checkDesubChildren_cons_of d450_ok d449_tl_ok
private def d451 : DesubTree := (DG 0 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2).setS 1 3) d451 = true := rfl
private def d449_l3 : List DesubTree := d451 :: d449_l4
private theorem d449_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 3 d449_l3 = true := checkDesubChildren_cons_of d451_ok d449_l4_ok
private def d452 : DesubTree := (DG 0 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2).setS 1 2) d452 = true := rfl
private def d449_l2 : List DesubTree := d452 :: d449_l3
private theorem d449_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 2 d449_l2 = true := checkDesubChildren_cons_of d452_ok d449_l3_ok
private def d453 : DesubTree := (DG 0 0)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2).setS 1 1) d453 = true := rfl
private def d449_l1 : List DesubTree := d453 :: d449_l2
private theorem d449_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 1 d449_l1 = true := checkDesubChildren_cons_of d453_ok d449_l2_ok
private def d454 : DesubTree := (DG 0 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2).setS 1 0) d454 = true := rfl
private def d449_l0 : List DesubTree := d454 :: d449_l1
private theorem d449_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) 1 T 0 d449_l0 = true := checkDesubChildren_cons_of d454_ok d449_l1_ok
private def d449 : DesubTree := BS 1 d449_l0
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) d449 = true := checkDesubTree_branchS_of rfl d449_l0_ok
private def d448_l2 : List DesubTree := d449 :: d448_tl
private theorem d448_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 2 d448_l2 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d455 : DesubTree := (DG 1 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 1) d455 = true := rfl
private def d448_l1 : List DesubTree := d455 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 1 d448_l1 = true := checkDesubChildren_cons_of d455_ok d448_l2_ok
private def d456 : DesubTree := (DG 1 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 0) d456 = true := rfl
private def d448_l0 : List DesubTree := d456 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 0 d448_l0 = true := checkDesubChildren_cons_of d456_ok d448_l1_ok
private def d448 : DesubTree := BP 0 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 7) d448 = true := checkDesubTree_branchP_of rfl d448_l0_ok
private def d447_l7 : List DesubTree := d448 :: d447_tl
private theorem d447_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 7 d447_l7 = true := checkDesubChildren_cons_of d448_ok d447_tl_ok
private def d457 : DesubTree := (DG 4 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 6) d457 = true := rfl
private def d447_l6 : List DesubTree := d457 :: d447_l7
private theorem d447_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 6 d447_l6 = true := checkDesubChildren_cons_of d457_ok d447_l7_ok
private def d458 : DesubTree := (DG 4 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 5) d458 = true := rfl
private def d447_l5 : List DesubTree := d458 :: d447_l6
private theorem d447_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 5 d447_l5 = true := checkDesubChildren_cons_of d458_ok d447_l6_ok
private def d459_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d459_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 3 d459_tl = true := rfl
private def d460_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 5 d460_tl = true := rfl
private def d461 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2).setS 1 4) d461 = true := rfl
private def d460_l4 : List DesubTree := d461 :: d460_tl
private theorem d460_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 4 d460_l4 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d462 : DesubTree := (DG 0 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2).setS 1 3) d462 = true := rfl
private def d460_l3 : List DesubTree := d462 :: d460_l4
private theorem d460_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 3 d460_l3 = true := checkDesubChildren_cons_of d462_ok d460_l4_ok
private def d463 : DesubTree := (DG 0 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2).setS 1 2) d463 = true := rfl
private def d460_l2 : List DesubTree := d463 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 2 d460_l2 = true := checkDesubChildren_cons_of d463_ok d460_l3_ok
private def d464 : DesubTree := (DG 0 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2).setS 1 1) d464 = true := rfl
private def d460_l1 : List DesubTree := d464 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 1 d460_l1 = true := checkDesubChildren_cons_of d464_ok d460_l2_ok
private def d465 : DesubTree := (DG 0 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2).setS 1 0) d465 = true := rfl
private def d460_l0 : List DesubTree := d465 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) 1 T 0 d460_l0 = true := checkDesubChildren_cons_of d465_ok d460_l1_ok
private def d460 : DesubTree := BS 1 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d459_l2 : List DesubTree := d460 :: d459_tl
private theorem d459_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 2 d459_l2 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d466 : DesubTree := (DG 1 0)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 1) d466 = true := rfl
private def d459_l1 : List DesubTree := d466 :: d459_l2
private theorem d459_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 1 d459_l1 = true := checkDesubChildren_cons_of d466_ok d459_l2_ok
private def d467 : DesubTree := (DG 1 0)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 0) d467 = true := rfl
private def d459_l0 : List DesubTree := d467 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 0 d459_l0 = true := checkDesubChildren_cons_of d467_ok d459_l1_ok
private def d459 : DesubTree := BP 0 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 4) d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private def d447_l4 : List DesubTree := d459 :: d447_l5
private theorem d447_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 4 d447_l4 = true := checkDesubChildren_cons_of d459_ok d447_l5_ok
private def d468 : DesubTree := (DG 4 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 3) d468 = true := rfl
private def d447_l3 : List DesubTree := d468 :: d447_l4
private theorem d447_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 3 d447_l3 = true := checkDesubChildren_cons_of d468_ok d447_l4_ok
private def d469 : DesubTree := (DG 4 0)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 2) d469 = true := rfl
private def d447_l2 : List DesubTree := d469 :: d447_l3
private theorem d447_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 2 d447_l2 = true := checkDesubChildren_cons_of d469_ok d447_l3_ok
private def d470 : DesubTree := (DG 4 0)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 1) d470 = true := rfl
private def d447_l1 : List DesubTree := d470 :: d447_l2
private theorem d447_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 1 d447_l1 = true := checkDesubChildren_cons_of d470_ok d447_l2_ok
private def d471 : DesubTree := (DG 4 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 4).setP 1 2).setS 2 0) d471 = true := rfl
private def d447_l0 : List DesubTree := d471 :: d447_l1
private theorem d447_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) 2 T 0 d447_l0 = true := checkDesubChildren_cons_of d471_ok d447_l1_ok
private def d447 : DesubTree := BS 2 d447_l0
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 2) d447 = true := checkDesubTree_branchS_of rfl d447_l0_ok
private def d446_l2 : List DesubTree := d447 :: d446_tl
private theorem d446_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 4) 1 F 2 d446_l2 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d472 : DesubTree := (DG 0 1)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 1) d472 = true := rfl
private def d446_l1 : List DesubTree := d472 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 4) 1 F 1 d446_l1 = true := checkDesubChildren_cons_of d472_ok d446_l2_ok
private def d473 : DesubTree := (DG 0 1)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 4).setP 1 0) d473 = true := rfl
private def d446_l0 : List DesubTree := d473 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 4) 1 F 0 d446_l0 = true := checkDesubChildren_cons_of d473_ok d446_l1_ok
private def d446 : DesubTree := BP 1 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 4) d446 = true := checkDesubTree_branchP_of rfl d446_l0_ok
private def d398_l4 : List DesubTree := d446 :: d398_l5
private theorem d398_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 4 d398_l4 = true := checkDesubChildren_cons_of d446_ok d398_l5_ok
private def d474 : DesubTree := (DL 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 3) d474 = true := rfl
private def d398_l3 : List DesubTree := d474 :: d398_l4
private theorem d398_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 3 d398_l3 = true := checkDesubChildren_cons_of d474_ok d398_l4_ok
private def d475 : DesubTree := (DL 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 2) d475 = true := rfl
private def d398_l2 : List DesubTree := d475 :: d398_l3
private theorem d398_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 2 d398_l2 = true := checkDesubChildren_cons_of d475_ok d398_l3_ok
private def d476_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d476_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 1) 1 F 4 d476_tl = true := rfl
private def d477_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d477_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 3) 2 T 2 d477_tl = true := rfl
private def d478_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d478_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 4 d478_tl = true := rfl
private def d479_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d479_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 3) 1 T 0 d479_tl = true := rfl
private def d479 : DesubTree := BS 1 d479_tl
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 3) d479 = true := checkDesubTree_branchS_of rfl d479_tl_ok
private def d478_l3 : List DesubTree := d479 :: d478_tl
private theorem d478_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 3 d478_l3 = true := checkDesubChildren_cons_of d479_ok d478_tl_ok
private def d480 : DesubTree := (DG 1 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 2) d480 = true := rfl
private def d478_l2 : List DesubTree := d480 :: d478_l3
private theorem d478_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 2 d478_l2 = true := checkDesubChildren_cons_of d480_ok d478_l3_ok
private def d481 : DesubTree := (DG 1 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 1) d481 = true := rfl
private def d478_l1 : List DesubTree := d481 :: d478_l2
private theorem d478_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 1 d478_l1 = true := checkDesubChildren_cons_of d481_ok d478_l2_ok
private def d482 : DesubTree := (DG 1 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 0 0) d482 = true := rfl
private def d478_l0 : List DesubTree := d482 :: d478_l1
private theorem d478_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) 0 F 0 d478_l0 = true := checkDesubChildren_cons_of d482_ok d478_l1_ok
private def d478 : DesubTree := BP 0 d478_l0
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 1) d478 = true := checkDesubTree_branchP_of rfl d478_l0_ok
private def d477_l1 : List DesubTree := d478 :: d477_tl
private theorem d477_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 3) 2 T 1 d477_l1 = true := checkDesubChildren_cons_of d478_ok d477_tl_ok
private def d483 : DesubTree := (DG 4 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 1).setP 1 3).setS 2 0) d483 = true := rfl
private def d477_l0 : List DesubTree := d483 :: d477_l1
private theorem d477_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 3) 2 T 0 d477_l0 = true := checkDesubChildren_cons_of d483_ok d477_l1_ok
private def d477 : DesubTree := BS 2 d477_l0
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 3) d477 = true := checkDesubTree_branchS_of rfl d477_l0_ok
private def d476_l3 : List DesubTree := d477 :: d476_tl
private theorem d476_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 1) 1 F 3 d476_l3 = true := checkDesubChildren_cons_of d477_ok d476_tl_ok
private def d484 : DesubTree := (DG 0 1)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 2) d484 = true := rfl
private def d476_l2 : List DesubTree := d484 :: d476_l3
private theorem d476_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 1) 1 F 2 d476_l2 = true := checkDesubChildren_cons_of d484_ok d476_l3_ok
private def d485 : DesubTree := (DG 0 1)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 1) d485 = true := rfl
private def d476_l1 : List DesubTree := d485 :: d476_l2
private theorem d476_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 1) 1 F 1 d476_l1 = true := checkDesubChildren_cons_of d485_ok d476_l2_ok
private def d486 : DesubTree := (DG 0 1)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 1).setP 1 0) d486 = true := rfl
private def d476_l0 : List DesubTree := d486 :: d476_l1
private theorem d476_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 1) 1 F 0 d476_l0 = true := checkDesubChildren_cons_of d486_ok d476_l1_ok
private def d476 : DesubTree := BP 1 d476_l0
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 1) d476 = true := checkDesubTree_branchP_of rfl d476_l0_ok
private def d398_l1 : List DesubTree := d476 :: d398_l2
private theorem d398_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 1 d398_l1 = true := checkDesubChildren_cons_of d476_ok d398_l2_ok
private def d487_tl : List DesubTree := []
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 9 d487_tl = true := rfl
private def d488_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 8) 2 T 1 d488_tl = true := rfl
private def d489_tl : List DesubTree := []
private theorem d489_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 9 d489_tl = true := rfl
private def d490_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d490_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8) 1 T 1 d490_tl = true := rfl
private def d491_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 614 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 615 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d491_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 6 d491_tl = true := rfl
private def d492 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 2 0 1 3 [6,7,8,1,0,2,4,3,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 5) d492 = true := rfl
private def d491_l5 : List DesubTree := d492 :: d491_tl
private theorem d491_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 5 d491_l5 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d493 : DesubTree := (DG 1 1)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 4) d493 = true := rfl
private def d491_l4 : List DesubTree := d493 :: d491_l5
private theorem d491_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 4 d491_l4 = true := checkDesubChildren_cons_of d493_ok d491_l5_ok
private def d494 : DesubTree := (DG 1 1)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 3) d494 = true := rfl
private def d491_l3 : List DesubTree := d494 :: d491_l4
private theorem d491_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 3 d491_l3 = true := checkDesubChildren_cons_of d494_ok d491_l4_ok
private def d495 : DesubTree := (DG 1 1)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 2) d495 = true := rfl
private def d491_l2 : List DesubTree := d495 :: d491_l3
private theorem d491_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 2 d491_l2 = true := checkDesubChildren_cons_of d495_ok d491_l3_ok
private def d496 : DesubTree := (DG 1 1)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 1) d496 = true := rfl
private def d491_l1 : List DesubTree := d496 :: d491_l2
private theorem d491_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 1 d491_l1 = true := checkDesubChildren_cons_of d496_ok d491_l2_ok
private def d497 : DesubTree := (DG 1 1)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0).setP 2 0) d497 = true := rfl
private def d491_l0 : List DesubTree := d497 :: d491_l1
private theorem d491_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) 2 F 0 d491_l0 = true := checkDesubChildren_cons_of d497_ok d491_l1_ok
private def d491 : DesubTree := BP 2 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8).setS 1 0) d491 = true := checkDesubTree_branchP_of rfl d491_l0_ok
private def d490_l0 : List DesubTree := d491 :: d490_tl
private theorem d490_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8) 1 T 0 d490_l0 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d490 : DesubTree := BS 1 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 8) d490 = true := checkDesubTree_branchS_of rfl d490_l0_ok
private def d489_l8 : List DesubTree := d490 :: d489_tl
private theorem d489_l8_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 8 d489_l8 = true := checkDesubChildren_cons_of d490_ok d489_tl_ok
private def d498 : DesubTree := (DG 1 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 7) d498 = true := rfl
private def d489_l7 : List DesubTree := d498 :: d489_l8
private theorem d489_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 7 d489_l7 = true := checkDesubChildren_cons_of d498_ok d489_l8_ok
private def d499 : DesubTree := (DG 1 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 6) d499 = true := rfl
private def d489_l6 : List DesubTree := d499 :: d489_l7
private theorem d489_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d489_l6 = true := checkDesubChildren_cons_of d499_ok d489_l7_ok
private def d500_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) 1 T 1 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 6 d501_tl = true := rfl
private def d502 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 5) d502 = true := rfl
private def d501_l5 : List DesubTree := d502 :: d501_tl
private theorem d501_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 5 d501_l5 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 1 1)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 4) d503 = true := rfl
private def d501_l4 : List DesubTree := d503 :: d501_l5
private theorem d501_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 4 d501_l4 = true := checkDesubChildren_cons_of d503_ok d501_l5_ok
private def d504 : DesubTree := (DG 1 1)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 3) d504 = true := rfl
private def d501_l3 : List DesubTree := d504 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 3 d501_l3 = true := checkDesubChildren_cons_of d504_ok d501_l4_ok
private def d505 : DesubTree := (DG 1 1)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 2) d505 = true := rfl
private def d501_l2 : List DesubTree := d505 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 2 d501_l2 = true := checkDesubChildren_cons_of d505_ok d501_l3_ok
private def d506 : DesubTree := (DG 1 1)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 1) d506 = true := rfl
private def d501_l1 : List DesubTree := d506 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 1 d501_l1 = true := checkDesubChildren_cons_of d506_ok d501_l2_ok
private def d507 : DesubTree := (DG 1 1)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0).setP 2 0) d507 = true := rfl
private def d501_l0 : List DesubTree := d507 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) 2 F 0 d501_l0 = true := checkDesubChildren_cons_of d507_ok d501_l1_ok
private def d501 : DesubTree := BP 2 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5).setS 1 0) d501 = true := checkDesubTree_branchP_of rfl d501_l0_ok
private def d500_l0 : List DesubTree := d501 :: d500_tl
private theorem d500_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) 1 T 0 d500_l0 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d500 : DesubTree := BS 1 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def d489_l5 : List DesubTree := d500 :: d489_l6
private theorem d489_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d489_l5 = true := checkDesubChildren_cons_of d500_ok d489_l6_ok
private def d508 : DesubTree := (DG 1 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d508 = true := rfl
private def d489_l4 : List DesubTree := d508 :: d489_l5
private theorem d489_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d489_l4 = true := checkDesubChildren_cons_of d508_ok d489_l5_ok
private def d509 : DesubTree := (DG 1 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d509 = true := rfl
private def d489_l3 : List DesubTree := d509 :: d489_l4
private theorem d489_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d489_l3 = true := checkDesubChildren_cons_of d509_ok d489_l4_ok
private def d510 : DesubTree := (DG 1 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d510 = true := rfl
private def d489_l2 : List DesubTree := d510 :: d489_l3
private theorem d489_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d489_l2 = true := checkDesubChildren_cons_of d510_ok d489_l3_ok
private def d511 : DesubTree := (DG 1 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d511 = true := rfl
private def d489_l1 : List DesubTree := d511 :: d489_l2
private theorem d489_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d489_l1 = true := checkDesubChildren_cons_of d511_ok d489_l2_ok
private def d512 : DesubTree := (DG 1 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d512 = true := rfl
private def d489_l0 : List DesubTree := d512 :: d489_l1
private theorem d489_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d489_l0 = true := checkDesubChildren_cons_of d512_ok d489_l1_ok
private def d489 : DesubTree := BP 0 d489_l0
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 8).setS 2 0) d489 = true := checkDesubTree_branchP_of rfl d489_l0_ok
private def d488_l0 : List DesubTree := d489 :: d488_tl
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 8) 2 T 0 d488_l0 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d488 : DesubTree := BS 2 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 8) d488 = true := checkDesubTree_branchS_of rfl d488_l0_ok
private def d487_l8 : List DesubTree := d488 :: d487_tl
private theorem d487_l8_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 8 d487_l8 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d513 : DesubTree := (DG 0 1)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 7) d513 = true := rfl
private def d487_l7 : List DesubTree := d513 :: d487_l8
private theorem d487_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 7 d487_l7 = true := checkDesubChildren_cons_of d513_ok d487_l8_ok
private def d514 : DesubTree := (DG 0 1)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 6) d514 = true := rfl
private def d487_l6 : List DesubTree := d514 :: d487_l7
private theorem d487_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 6 d487_l6 = true := checkDesubChildren_cons_of d514_ok d487_l7_ok
private def d515_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 5) 2 T 1 d515_tl = true := rfl
private def d516_tl : List DesubTree := []
private theorem d516_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 9 d516_tl = true := rfl
private def d517_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8) 1 T 1 d517_tl = true := rfl
private def d518_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d518_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 6 d518_tl = true := rfl
private def d519 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 5) d519 = true := rfl
private def d518_l5 : List DesubTree := d519 :: d518_tl
private theorem d518_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 5 d518_l5 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d520 : DesubTree := (DG 1 1)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 4) d520 = true := rfl
private def d518_l4 : List DesubTree := d520 :: d518_l5
private theorem d518_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 4 d518_l4 = true := checkDesubChildren_cons_of d520_ok d518_l5_ok
private def d521 : DesubTree := (DG 1 1)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 3) d521 = true := rfl
private def d518_l3 : List DesubTree := d521 :: d518_l4
private theorem d518_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 3 d518_l3 = true := checkDesubChildren_cons_of d521_ok d518_l4_ok
private def d522 : DesubTree := (DG 1 1)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 2) d522 = true := rfl
private def d518_l2 : List DesubTree := d522 :: d518_l3
private theorem d518_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 2 d518_l2 = true := checkDesubChildren_cons_of d522_ok d518_l3_ok
private def d523 : DesubTree := (DG 1 1)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 1) d523 = true := rfl
private def d518_l1 : List DesubTree := d523 :: d518_l2
private theorem d518_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 1 d518_l1 = true := checkDesubChildren_cons_of d523_ok d518_l2_ok
private def d524 : DesubTree := (DG 1 1)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0).setP 2 0) d524 = true := rfl
private def d518_l0 : List DesubTree := d524 :: d518_l1
private theorem d518_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) 2 F 0 d518_l0 = true := checkDesubChildren_cons_of d524_ok d518_l1_ok
private def d518 : DesubTree := BP 2 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8).setS 1 0) d518 = true := checkDesubTree_branchP_of rfl d518_l0_ok
private def d517_l0 : List DesubTree := d518 :: d517_tl
private theorem d517_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8) 1 T 0 d517_l0 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d517 : DesubTree := BS 1 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 8) d517 = true := checkDesubTree_branchS_of rfl d517_l0_ok
private def d516_l8 : List DesubTree := d517 :: d516_tl
private theorem d516_l8_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 8 d516_l8 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d525 : DesubTree := (DG 1 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 7) d525 = true := rfl
private def d516_l7 : List DesubTree := d525 :: d516_l8
private theorem d516_l7_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 7 d516_l7 = true := checkDesubChildren_cons_of d525_ok d516_l8_ok
private def d526 : DesubTree := (DG 1 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 6) d526 = true := rfl
private def d516_l6 : List DesubTree := d526 :: d516_l7
private theorem d516_l6_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d516_l6 = true := checkDesubChildren_cons_of d526_ok d516_l7_ok
private def d527_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) 1 T 1 d527_tl = true := rfl
private def d528_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d528_tl_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 6 d528_tl = true := rfl
private def d529 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 608 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 609 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 5) d529 = true := rfl
private def d528_l5 : List DesubTree := d529 :: d528_tl
private theorem d528_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 5 d528_l5 = true := checkDesubChildren_cons_of d529_ok d528_tl_ok
private def d530 : DesubTree := (DG 1 1)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 4) d530 = true := rfl
private def d528_l4 : List DesubTree := d530 :: d528_l5
private theorem d528_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 4 d528_l4 = true := checkDesubChildren_cons_of d530_ok d528_l5_ok
private def d531 : DesubTree := (DG 1 1)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 3) d531 = true := rfl
private def d528_l3 : List DesubTree := d531 :: d528_l4
private theorem d528_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 3 d528_l3 = true := checkDesubChildren_cons_of d531_ok d528_l4_ok
private def d532 : DesubTree := (DG 1 1)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 2) d532 = true := rfl
private def d528_l2 : List DesubTree := d532 :: d528_l3
private theorem d528_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 2 d528_l2 = true := checkDesubChildren_cons_of d532_ok d528_l3_ok
private def d533 : DesubTree := (DG 1 1)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 1) d533 = true := rfl
private def d528_l1 : List DesubTree := d533 :: d528_l2
private theorem d528_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 1 d528_l1 = true := checkDesubChildren_cons_of d533_ok d528_l2_ok
private def d534 : DesubTree := (DG 1 1)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0).setP 2 0) d534 = true := rfl
private def d528_l0 : List DesubTree := d534 :: d528_l1
private theorem d528_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) 2 F 0 d528_l0 = true := checkDesubChildren_cons_of d534_ok d528_l1_ok
private def d528 : DesubTree := BP 2 d528_l0
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2327 (((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5).setS 1 0) d528 = true := checkDesubTree_branchP_of rfl d528_l0_ok
private def d527_l0 : List DesubTree := d528 :: d527_tl
private theorem d527_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) 1 T 0 d527_l0 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d527 : DesubTree := BS 1 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d527 = true := checkDesubTree_branchS_of rfl d527_l0_ok
private def d516_l5 : List DesubTree := d527 :: d516_l6
private theorem d516_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d516_l5 = true := checkDesubChildren_cons_of d527_ok d516_l6_ok
private def d535 : DesubTree := (DG 1 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d535 = true := rfl
private def d516_l4 : List DesubTree := d535 :: d516_l5
private theorem d516_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d516_l4 = true := checkDesubChildren_cons_of d535_ok d516_l5_ok
private def d536 : DesubTree := (DG 1 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d536 = true := rfl
private def d516_l3 : List DesubTree := d536 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d516_l3 = true := checkDesubChildren_cons_of d536_ok d516_l4_ok
private def d537 : DesubTree := (DG 1 0)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d537 = true := rfl
private def d516_l2 : List DesubTree := d537 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d516_l2 = true := checkDesubChildren_cons_of d537_ok d516_l3_ok
private def d538 : DesubTree := (DG 1 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d538 = true := rfl
private def d516_l1 : List DesubTree := d538 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d516_l1 = true := checkDesubChildren_cons_of d538_ok d516_l2_ok
private def d539 : DesubTree := (DG 1 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2327 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d539 = true := rfl
private def d516_l0 : List DesubTree := d539 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d516_l0 = true := checkDesubChildren_cons_of d539_ok d516_l1_ok
private def d516 : DesubTree := BP 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2327 (((A0.setS 0 0).setP 1 5).setS 2 0) d516 = true := checkDesubTree_branchP_of rfl d516_l0_ok
private def d515_l0 : List DesubTree := d516 :: d515_tl
private theorem d515_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 5) 2 T 0 d515_l0 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d515 : DesubTree := BS 2 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 5) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d487_l5 : List DesubTree := d515 :: d487_l6
private theorem d487_l5_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 5 d487_l5 = true := checkDesubChildren_cons_of d515_ok d487_l6_ok
private def d540 : DesubTree := (DG 0 1)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 4) d540 = true := rfl
private def d487_l4 : List DesubTree := d540 :: d487_l5
private theorem d487_l4_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 4 d487_l4 = true := checkDesubChildren_cons_of d540_ok d487_l5_ok
private def d541 : DesubTree := (DG 0 1)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 3) d541 = true := rfl
private def d487_l3 : List DesubTree := d541 :: d487_l4
private theorem d487_l3_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 3 d487_l3 = true := checkDesubChildren_cons_of d541_ok d487_l4_ok
private def d542 : DesubTree := (DG 0 1)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 2) d542 = true := rfl
private def d487_l2 : List DesubTree := d542 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 2 d487_l2 = true := checkDesubChildren_cons_of d542_ok d487_l3_ok
private def d543 : DesubTree := (DG 0 1)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 1) d543 = true := rfl
private def d487_l1 : List DesubTree := d543 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 1 d487_l1 = true := checkDesubChildren_cons_of d543_ok d487_l2_ok
private def d544 : DesubTree := (DG 0 1)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2327 ((A0.setS 0 0).setP 1 0) d544 = true := rfl
private def d487_l0 : List DesubTree := d544 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 (A0.setS 0 0) 1 F 0 d487_l0 = true := checkDesubChildren_cons_of d544_ok d487_l1_ok
private def d487 : DesubTree := BP 1 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2327 (A0.setS 0 0) d487 = true := checkDesubTree_branchP_of rfl d487_l0_ok
private def d398_l0 : List DesubTree := d487 :: d398_l1
private theorem d398_l0_ok : checkDesubChildren certSigmaS1Tbl st_2327 A0 0 T 0 d398_l0 = true := checkDesubChildren_cons_of d487_ok d398_l1_ok
private def d398 : DesubTree := BS 0 d398_l0
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2327 A0 d398 = true := checkDesubTree_branchS_of rfl d398_l0_ok
private theorem st_2327_ok : ∃ st mv, certSigmaS1Tbl.get 2327 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2327) (mv := MD d398) rfl (checkSigmaMove_desub_of rfl d398_ok)

private def st_2328 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d545_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d545_tl_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 7 d545_tl = true := rfl
private def d546 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 6) d546 = true := rfl
private def d545_l6 : List DesubTree := d546 :: d545_tl
private theorem d545_l6_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 6 d545_l6 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d547 : DesubTree := (DL 0)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 5) d547 = true := rfl
private def d545_l5 : List DesubTree := d547 :: d545_l6
private theorem d545_l5_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 5 d545_l5 = true := checkDesubChildren_cons_of d547_ok d545_l6_ok
private def d548 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 4) d548 = true := rfl
private def d545_l4 : List DesubTree := d548 :: d545_l5
private theorem d545_l4_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 4 d545_l4 = true := checkDesubChildren_cons_of d548_ok d545_l5_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 3) d549 = true := rfl
private def d545_l3 : List DesubTree := d549 :: d545_l4
private theorem d545_l3_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 3 d545_l3 = true := checkDesubChildren_cons_of d549_ok d545_l4_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 2) d550 = true := rfl
private def d545_l2 : List DesubTree := d550 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 2 d545_l2 = true := checkDesubChildren_cons_of d550_ok d545_l3_ok
private def d551_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 1) 1 F 4 d551_tl = true := rfl
private def d552_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d552_tl_ok : checkDesubChildren certSigmaS1Tbl st_2328 ((A0.setS 0 1).setP 1 3) 2 T 0 d552_tl = true := rfl
private def d552 : DesubTree := BS 2 d552_tl
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 1).setP 1 3) d552 = true := checkDesubTree_branchS_of rfl d552_tl_ok
private def d551_l3 : List DesubTree := d552 :: d551_tl
private theorem d551_l3_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 1) 1 F 3 d551_l3 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (DG 1 1)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 1).setP 1 2) d553 = true := rfl
private def d551_l2 : List DesubTree := d553 :: d551_l3
private theorem d551_l2_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 1) 1 F 2 d551_l2 = true := checkDesubChildren_cons_of d553_ok d551_l3_ok
private def d554 : DesubTree := (DG 1 1)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 1).setP 1 1) d554 = true := rfl
private def d551_l1 : List DesubTree := d554 :: d551_l2
private theorem d551_l1_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 1) 1 F 1 d551_l1 = true := checkDesubChildren_cons_of d554_ok d551_l2_ok
private def d555 : DesubTree := (DG 1 1)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 1).setP 1 0) d555 = true := rfl
private def d551_l0 : List DesubTree := d555 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 1) 1 F 0 d551_l0 = true := checkDesubChildren_cons_of d555_ok d551_l1_ok
private def d551 : DesubTree := BP 1 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 1) d551 = true := checkDesubTree_branchP_of rfl d551_l0_ok
private def d545_l1 : List DesubTree := d551 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 1 d545_l1 = true := checkDesubChildren_cons_of d551_ok d545_l2_ok
private def d556_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d556_tl_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 0) 1 F 4 d556_tl = true := rfl
private def d557 : DesubTree := (DG 1 1)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 0).setP 1 3) d557 = true := rfl
private def d556_l3 : List DesubTree := d557 :: d556_tl
private theorem d556_l3_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 0) 1 F 3 d556_l3 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d558 : DesubTree := (DG 1 1)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 0).setP 1 2) d558 = true := rfl
private def d556_l2 : List DesubTree := d558 :: d556_l3
private theorem d556_l2_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 0) 1 F 2 d556_l2 = true := checkDesubChildren_cons_of d558_ok d556_l3_ok
private def d559 : DesubTree := (DG 1 1)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 0).setP 1 1) d559 = true := rfl
private def d556_l1 : List DesubTree := d559 :: d556_l2
private theorem d556_l1_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 0) 1 F 1 d556_l1 = true := checkDesubChildren_cons_of d559_ok d556_l2_ok
private def d560 : DesubTree := (DG 1 1)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2328 ((A0.setS 0 0).setP 1 0) d560 = true := rfl
private def d556_l0 : List DesubTree := d560 :: d556_l1
private theorem d556_l0_ok : checkDesubChildren certSigmaS1Tbl st_2328 (A0.setS 0 0) 1 F 0 d556_l0 = true := checkDesubChildren_cons_of d560_ok d556_l1_ok
private def d556 : DesubTree := BP 1 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2328 (A0.setS 0 0) d556 = true := checkDesubTree_branchP_of rfl d556_l0_ok
private def d545_l0 : List DesubTree := d556 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS1Tbl st_2328 A0 0 T 0 d545_l0 = true := checkDesubChildren_cons_of d556_ok d545_l1_ok
private def d545 : DesubTree := BS 0 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2328 A0 d545 = true := checkDesubTree_branchS_of rfl d545_l0_ok
private theorem st_2328_ok : ∃ st mv, certSigmaS1Tbl.get 2328 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2328) (mv := MD d545) rfl (checkSigmaMove_desub_of rfl d545_ok)

private def st_2329 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d561_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 7 d561_tl = true := rfl
private def d562 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 6) d562 = true := rfl
private def d561_l6 : List DesubTree := d562 :: d561_tl
private theorem d561_l6_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 6 d561_l6 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 5) d563 = true := rfl
private def d561_l5 : List DesubTree := d563 :: d561_l6
private theorem d561_l5_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 5 d561_l5 = true := checkDesubChildren_cons_of d563_ok d561_l6_ok
private def d564 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 4) d564 = true := rfl
private def d561_l4 : List DesubTree := d564 :: d561_l5
private theorem d561_l4_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 4 d561_l4 = true := checkDesubChildren_cons_of d564_ok d561_l5_ok
private def d565 : DesubTree := (DL 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 3) d565 = true := rfl
private def d561_l3 : List DesubTree := d565 :: d561_l4
private theorem d561_l3_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 3 d561_l3 = true := checkDesubChildren_cons_of d565_ok d561_l4_ok
private def d566 : DesubTree := (DL 0)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 2) d566 = true := rfl
private def d561_l2 : List DesubTree := d566 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 2 d561_l2 = true := checkDesubChildren_cons_of d566_ok d561_l3_ok
private def d567_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 1) 1 F 4 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS1Tbl st_2329 ((A0.setS 0 1).setP 1 3) 2 T 0 d568_tl = true := rfl
private def d568 : DesubTree := BS 2 d568_tl
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 1).setP 1 3) d568 = true := checkDesubTree_branchS_of rfl d568_tl_ok
private def d567_l3 : List DesubTree := d568 :: d567_tl
private theorem d567_l3_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 1) 1 F 3 d567_l3 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d569 : DesubTree := (DG 1 1)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 1).setP 1 2) d569 = true := rfl
private def d567_l2 : List DesubTree := d569 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 1) 1 F 2 d567_l2 = true := checkDesubChildren_cons_of d569_ok d567_l3_ok
private def d570 : DesubTree := (DG 1 1)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 1).setP 1 1) d570 = true := rfl
private def d567_l1 : List DesubTree := d570 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 1) 1 F 1 d567_l1 = true := checkDesubChildren_cons_of d570_ok d567_l2_ok
private def d571 : DesubTree := (DG 1 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 1).setP 1 0) d571 = true := rfl
private def d567_l0 : List DesubTree := d571 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 1) 1 F 0 d567_l0 = true := checkDesubChildren_cons_of d571_ok d567_l1_ok
private def d567 : DesubTree := BP 1 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 1) d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def d561_l1 : List DesubTree := d567 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 1 d561_l1 = true := checkDesubChildren_cons_of d567_ok d561_l2_ok
private def d572_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d572_tl_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 0) 1 F 4 d572_tl = true := rfl
private def d573 : DesubTree := (DG 1 1)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 0).setP 1 3) d573 = true := rfl
private def d572_l3 : List DesubTree := d573 :: d572_tl
private theorem d572_l3_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 0) 1 F 3 d572_l3 = true := checkDesubChildren_cons_of d573_ok d572_tl_ok
private def d574 : DesubTree := (DG 1 1)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 0).setP 1 2) d574 = true := rfl
private def d572_l2 : List DesubTree := d574 :: d572_l3
private theorem d572_l2_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 0) 1 F 2 d572_l2 = true := checkDesubChildren_cons_of d574_ok d572_l3_ok
private def d575 : DesubTree := (DG 1 1)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 0).setP 1 1) d575 = true := rfl
private def d572_l1 : List DesubTree := d575 :: d572_l2
private theorem d572_l1_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 0) 1 F 1 d572_l1 = true := checkDesubChildren_cons_of d575_ok d572_l2_ok
private def d576 : DesubTree := (DG 1 1)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2329 ((A0.setS 0 0).setP 1 0) d576 = true := rfl
private def d572_l0 : List DesubTree := d576 :: d572_l1
private theorem d572_l0_ok : checkDesubChildren certSigmaS1Tbl st_2329 (A0.setS 0 0) 1 F 0 d572_l0 = true := checkDesubChildren_cons_of d576_ok d572_l1_ok
private def d572 : DesubTree := BP 1 d572_l0
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2329 (A0.setS 0 0) d572 = true := checkDesubTree_branchP_of rfl d572_l0_ok
private def d561_l0 : List DesubTree := d572 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS1Tbl st_2329 A0 0 T 0 d561_l0 = true := checkDesubChildren_cons_of d572_ok d561_l1_ok
private def d561 : DesubTree := BS 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2329 A0 d561 = true := checkDesubTree_branchS_of rfl d561_l0_ok
private theorem st_2329_ok : ∃ st mv, certSigmaS1Tbl.get 2329 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2329) (mv := MD d561) rfl (checkSigmaMove_desub_of rfl d561_ok)

private def st_2330 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 7)
private def d577_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d577_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 7 d577_tl = true := rfl
private def d578 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 6) d578 = true := rfl
private def d577_l6 : List DesubTree := d578 :: d577_tl
private theorem d577_l6_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 6 d577_l6 = true := checkDesubChildren_cons_of d578_ok d577_tl_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 5) d579 = true := rfl
private def d577_l5 : List DesubTree := d579 :: d577_l6
private theorem d577_l5_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 5 d577_l5 = true := checkDesubChildren_cons_of d579_ok d577_l6_ok
private def d580 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 4) d580 = true := rfl
private def d577_l4 : List DesubTree := d580 :: d577_l5
private theorem d577_l4_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 4 d577_l4 = true := checkDesubChildren_cons_of d580_ok d577_l5_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 3) d581 = true := rfl
private def d577_l3 : List DesubTree := d581 :: d577_l4
private theorem d577_l3_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 3 d577_l3 = true := checkDesubChildren_cons_of d581_ok d577_l4_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 2) d582 = true := rfl
private def d577_l2 : List DesubTree := d582 :: d577_l3
private theorem d577_l2_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 2 d577_l2 = true := checkDesubChildren_cons_of d582_ok d577_l3_ok
private def d583 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 1) d583 = true := rfl
private def d577_l1 : List DesubTree := d583 :: d577_l2
private theorem d577_l1_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 1 d577_l1 = true := checkDesubChildren_cons_of d583_ok d577_l2_ok
private def d584_tl : List DesubTree := []
private theorem d584_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 9 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 8) 2 T 1 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 631 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DN (SW 632 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d586_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d586_tl = true := rfl
private def d587 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 630 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DN (SW 631 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d587 = true := rfl
private def d586_l5 : List DesubTree := d587 :: d586_tl
private theorem d586_l5_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d586_l5 = true := checkDesubChildren_cons_of d587_ok d586_tl_ok
private def d588 : DesubTree := (DG 0 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d588 = true := rfl
private def d586_l4 : List DesubTree := d588 :: d586_l5
private theorem d586_l4_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d586_l4 = true := checkDesubChildren_cons_of d588_ok d586_l5_ok
private def d589 : DesubTree := (DG 0 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d589 = true := rfl
private def d586_l3 : List DesubTree := d589 :: d586_l4
private theorem d586_l3_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d586_l3 = true := checkDesubChildren_cons_of d589_ok d586_l4_ok
private def d590 : DesubTree := (DG 0 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d590 = true := rfl
private def d586_l2 : List DesubTree := d590 :: d586_l3
private theorem d586_l2_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d586_l2 = true := checkDesubChildren_cons_of d590_ok d586_l3_ok
private def d591 : DesubTree := (DG 0 0)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d591 = true := rfl
private def d586_l1 : List DesubTree := d591 :: d586_l2
private theorem d586_l1_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d586_l1 = true := checkDesubChildren_cons_of d591_ok d586_l2_ok
private def d592 : DesubTree := (DG 0 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d592 = true := rfl
private def d586_l0 : List DesubTree := d592 :: d586_l1
private theorem d586_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d586_l0 = true := checkDesubChildren_cons_of d592_ok d586_l1_ok
private def d586 : DesubTree := BP 0 d586_l0
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 8).setS 2 0) d586 = true := checkDesubTree_branchP_of rfl d586_l0_ok
private def d585_l0 : List DesubTree := d586 :: d585_tl
private theorem d585_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 8) 2 T 0 d585_l0 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d585 : DesubTree := BS 2 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 8) d585 = true := checkDesubTree_branchS_of rfl d585_l0_ok
private def d584_l8 : List DesubTree := d585 :: d584_tl
private theorem d584_l8_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 8 d584_l8 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d593 : DesubTree := (DG 1 1)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 7) d593 = true := rfl
private def d584_l7 : List DesubTree := d593 :: d584_l8
private theorem d584_l7_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 7 d584_l7 = true := checkDesubChildren_cons_of d593_ok d584_l8_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 6) d594 = true := rfl
private def d584_l6 : List DesubTree := d594 :: d584_l7
private theorem d584_l6_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 6 d584_l6 = true := checkDesubChildren_cons_of d594_ok d584_l7_ok
private def d595_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d595_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 5) 2 T 1 d595_tl = true := rfl
private def d596_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 630 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DN (SW 631 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d596_tl_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d596_tl = true := rfl
private def d597 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 629 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DN (SW 630 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d597 = true := rfl
private def d596_l5 : List DesubTree := d597 :: d596_tl
private theorem d596_l5_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d596_l5 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d598 : DesubTree := (DG 0 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d598 = true := rfl
private def d596_l4 : List DesubTree := d598 :: d596_l5
private theorem d596_l4_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d596_l4 = true := checkDesubChildren_cons_of d598_ok d596_l5_ok
private def d599 : DesubTree := (DG 0 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d599 = true := rfl
private def d596_l3 : List DesubTree := d599 :: d596_l4
private theorem d596_l3_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d596_l3 = true := checkDesubChildren_cons_of d599_ok d596_l4_ok
private def d600 : DesubTree := (DG 0 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d600 = true := rfl
private def d596_l2 : List DesubTree := d600 :: d596_l3
private theorem d596_l2_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d596_l2 = true := checkDesubChildren_cons_of d600_ok d596_l3_ok
private def d601 : DesubTree := (DG 0 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d601 = true := rfl
private def d596_l1 : List DesubTree := d601 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d596_l1 = true := checkDesubChildren_cons_of d601_ok d596_l2_ok
private def d602 : DesubTree := (DG 0 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2330 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d602 = true := rfl
private def d596_l0 : List DesubTree := d602 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d596_l0 = true := checkDesubChildren_cons_of d602_ok d596_l1_ok
private def d596 : DesubTree := BP 0 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2330 (((A0.setS 0 0).setP 1 5).setS 2 0) d596 = true := checkDesubTree_branchP_of rfl d596_l0_ok
private def d595_l0 : List DesubTree := d596 :: d595_tl
private theorem d595_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 5) 2 T 0 d595_l0 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d595 : DesubTree := BS 2 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 5) d595 = true := checkDesubTree_branchS_of rfl d595_l0_ok
private def d584_l5 : List DesubTree := d595 :: d584_l6
private theorem d584_l5_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 5 d584_l5 = true := checkDesubChildren_cons_of d595_ok d584_l6_ok
private def d603 : DesubTree := (DG 1 1)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 4) d603 = true := rfl
private def d584_l4 : List DesubTree := d603 :: d584_l5
private theorem d584_l4_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 4 d584_l4 = true := checkDesubChildren_cons_of d603_ok d584_l5_ok
private def d604 : DesubTree := (DG 1 1)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 3) d604 = true := rfl
private def d584_l3 : List DesubTree := d604 :: d584_l4
private theorem d584_l3_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 3 d584_l3 = true := checkDesubChildren_cons_of d604_ok d584_l4_ok
private def d605 : DesubTree := (DG 1 1)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 2) d605 = true := rfl
private def d584_l2 : List DesubTree := d605 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 2 d584_l2 = true := checkDesubChildren_cons_of d605_ok d584_l3_ok
private def d606 : DesubTree := (DG 1 1)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 1) d606 = true := rfl
private def d584_l1 : List DesubTree := d606 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 1 d584_l1 = true := checkDesubChildren_cons_of d606_ok d584_l2_ok
private def d607 : DesubTree := (DG 1 1)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2330 ((A0.setS 0 0).setP 1 0) d607 = true := rfl
private def d584_l0 : List DesubTree := d607 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 (A0.setS 0 0) 1 F 0 d584_l0 = true := checkDesubChildren_cons_of d607_ok d584_l1_ok
private def d584 : DesubTree := BP 1 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2330 (A0.setS 0 0) d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private def d577_l0 : List DesubTree := d584 :: d577_l1
private theorem d577_l0_ok : checkDesubChildren certSigmaS1Tbl st_2330 A0 0 T 0 d577_l0 = true := checkDesubChildren_cons_of d584_ok d577_l1_ok
private def d577 : DesubTree := BS 0 d577_l0
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2330 A0 d577 = true := checkDesubTree_branchS_of rfl d577_l0_ok
private theorem st_2330_ok : ∃ st mv, certSigmaS1Tbl.get 2330 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2330) (mv := MD d577) rfl (checkSigmaMove_desub_of rfl d577_ok)

private def st_2331 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d608_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 7 d608_tl = true := rfl
private def d609 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 6) d609 = true := rfl
private def d608_l6 : List DesubTree := d609 :: d608_tl
private theorem d608_l6_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 6 d608_l6 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 5) d610 = true := rfl
private def d608_l5 : List DesubTree := d610 :: d608_l6
private theorem d608_l5_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 5 d608_l5 = true := checkDesubChildren_cons_of d610_ok d608_l6_ok
private def d611 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 4) d611 = true := rfl
private def d608_l4 : List DesubTree := d611 :: d608_l5
private theorem d608_l4_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d611_ok d608_l5_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 3) d612 = true := rfl
private def d608_l3 : List DesubTree := d612 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d612_ok d608_l4_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 2) d613 = true := rfl
private def d608_l2 : List DesubTree := d613 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d613_ok d608_l3_ok
private def d614 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 1) d614 = true := rfl
private def d608_l1 : List DesubTree := d614 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d614_ok d608_l2_ok
private def d615_tl : List DesubTree := []
private theorem d615_tl_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 9 d615_tl = true := rfl
private def d616_tl : List DesubTree := [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 8 0),(DG 2 1),(DG 2 1),(DN (SW 633 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 8) 2 T 0 d616_tl = true := rfl
private def d616 : DesubTree := BS 2 d616_tl
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 8) d616 = true := checkDesubTree_branchS_of rfl d616_tl_ok
private def d615_l8 : List DesubTree := d616 :: d615_tl
private theorem d615_l8_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 8 d615_l8 = true := checkDesubChildren_cons_of d616_ok d615_tl_ok
private def d617 : DesubTree := (DG 1 1)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 7) d617 = true := rfl
private def d615_l7 : List DesubTree := d617 :: d615_l8
private theorem d615_l7_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 7 d615_l7 = true := checkDesubChildren_cons_of d617_ok d615_l8_ok
private def d618 : DesubTree := (DG 1 1)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 6) d618 = true := rfl
private def d615_l6 : List DesubTree := d618 :: d615_l7
private theorem d615_l6_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 6 d615_l6 = true := checkDesubChildren_cons_of d618_ok d615_l7_ok
private def d619 : DesubTree := (BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 4 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 5) d619 = true := rfl
private def d615_l5 : List DesubTree := d619 :: d615_l6
private theorem d615_l5_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 5 d615_l5 = true := checkDesubChildren_cons_of d619_ok d615_l6_ok
private def d620 : DesubTree := (DG 1 1)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 4) d620 = true := rfl
private def d615_l4 : List DesubTree := d620 :: d615_l5
private theorem d615_l4_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 4 d615_l4 = true := checkDesubChildren_cons_of d620_ok d615_l5_ok
private def d621 : DesubTree := (DG 1 1)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 3) d621 = true := rfl
private def d615_l3 : List DesubTree := d621 :: d615_l4
private theorem d615_l3_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 3 d615_l3 = true := checkDesubChildren_cons_of d621_ok d615_l4_ok
private def d622 : DesubTree := (DG 1 1)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 2) d622 = true := rfl
private def d615_l2 : List DesubTree := d622 :: d615_l3
private theorem d615_l2_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 2 d615_l2 = true := checkDesubChildren_cons_of d622_ok d615_l3_ok
private def d623 : DesubTree := (DG 1 1)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 1) d623 = true := rfl
private def d615_l1 : List DesubTree := d623 :: d615_l2
private theorem d615_l1_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 1 d615_l1 = true := checkDesubChildren_cons_of d623_ok d615_l2_ok
private def d624 : DesubTree := (DG 1 1)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2331 ((A0.setS 0 0).setP 1 0) d624 = true := rfl
private def d615_l0 : List DesubTree := d624 :: d615_l1
private theorem d615_l0_ok : checkDesubChildren certSigmaS1Tbl st_2331 (A0.setS 0 0) 1 F 0 d615_l0 = true := checkDesubChildren_cons_of d624_ok d615_l1_ok
private def d615 : DesubTree := BP 1 d615_l0
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2331 (A0.setS 0 0) d615 = true := checkDesubTree_branchP_of rfl d615_l0_ok
private def d608_l0 : List DesubTree := d615 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS1Tbl st_2331 A0 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d615_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2331 A0 d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private theorem st_2331_ok : ∃ st mv, certSigmaS1Tbl.get 2331 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2331) (mv := MD d608) rfl (checkSigmaMove_desub_of rfl d608_ok)

private def st_2332 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d625_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d625_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 7 d625_tl = true := rfl
private def d626 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 6) d626 = true := rfl
private def d625_l6 : List DesubTree := d626 :: d625_tl
private theorem d625_l6_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 6 d625_l6 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d627 : DesubTree := (DL 0)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 5) d627 = true := rfl
private def d625_l5 : List DesubTree := d627 :: d625_l6
private theorem d625_l5_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 5 d625_l5 = true := checkDesubChildren_cons_of d627_ok d625_l6_ok
private def d628 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 4) d628 = true := rfl
private def d625_l4 : List DesubTree := d628 :: d625_l5
private theorem d625_l4_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 4 d625_l4 = true := checkDesubChildren_cons_of d628_ok d625_l5_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 3) d629 = true := rfl
private def d625_l3 : List DesubTree := d629 :: d625_l4
private theorem d625_l3_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 3 d625_l3 = true := checkDesubChildren_cons_of d629_ok d625_l4_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 2) d630 = true := rfl
private def d625_l2 : List DesubTree := d630 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 2 d625_l2 = true := checkDesubChildren_cons_of d630_ok d625_l3_ok
private def d631 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 1) d631 = true := rfl
private def d625_l1 : List DesubTree := d631 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 1 d625_l1 = true := checkDesubChildren_cons_of d631_ok d625_l2_ok
private def d632_tl : List DesubTree := []
private theorem d632_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 9 d632_tl = true := rfl
private def d633_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 8) 2 T 1 d633_tl = true := rfl
private def d634_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2714 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DN (SW 2715 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d634_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d634_tl = true := rfl
private def d635 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2713 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DN (SW 2714 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d635 = true := rfl
private def d634_l5 : List DesubTree := d635 :: d634_tl
private theorem d634_l5_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d634_l5 = true := checkDesubChildren_cons_of d635_ok d634_tl_ok
private def d636 : DesubTree := (DG 0 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d636 = true := rfl
private def d634_l4 : List DesubTree := d636 :: d634_l5
private theorem d634_l4_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d634_l4 = true := checkDesubChildren_cons_of d636_ok d634_l5_ok
private def d637 : DesubTree := (DG 0 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d637 = true := rfl
private def d634_l3 : List DesubTree := d637 :: d634_l4
private theorem d634_l3_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d634_l3 = true := checkDesubChildren_cons_of d637_ok d634_l4_ok
private def d638 : DesubTree := (DG 0 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d638 = true := rfl
private def d634_l2 : List DesubTree := d638 :: d634_l3
private theorem d634_l2_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d634_l2 = true := checkDesubChildren_cons_of d638_ok d634_l3_ok
private def d639 : DesubTree := (DG 0 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d639 = true := rfl
private def d634_l1 : List DesubTree := d639 :: d634_l2
private theorem d634_l1_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d634_l1 = true := checkDesubChildren_cons_of d639_ok d634_l2_ok
private def d640 : DesubTree := (DG 0 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d640 = true := rfl
private def d634_l0 : List DesubTree := d640 :: d634_l1
private theorem d634_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d634_l0 = true := checkDesubChildren_cons_of d640_ok d634_l1_ok
private def d634 : DesubTree := BP 0 d634_l0
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 8).setS 2 0) d634 = true := checkDesubTree_branchP_of rfl d634_l0_ok
private def d633_l0 : List DesubTree := d634 :: d633_tl
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 8) 2 T 0 d633_l0 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d633 : DesubTree := BS 2 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 8) d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def d632_l8 : List DesubTree := d633 :: d632_tl
private theorem d632_l8_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 8 d632_l8 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d641 : DesubTree := (DG 1 1)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 7) d641 = true := rfl
private def d632_l7 : List DesubTree := d641 :: d632_l8
private theorem d632_l7_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 7 d632_l7 = true := checkDesubChildren_cons_of d641_ok d632_l8_ok
private def d642 : DesubTree := (DG 1 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 6) d642 = true := rfl
private def d632_l6 : List DesubTree := d642 :: d632_l7
private theorem d632_l6_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 6 d632_l6 = true := checkDesubChildren_cons_of d642_ok d632_l7_ok
private def d643_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 5) 2 T 1 d643_tl = true := rfl
private def d644_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2713 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DN (SW 2714 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d644_tl = true := rfl
private def d645 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2712 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DN (SW 2713 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d645 = true := rfl
private def d644_l5 : List DesubTree := d645 :: d644_tl
private theorem d644_l5_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d644_l5 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d646 : DesubTree := (DG 0 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d646 = true := rfl
private def d644_l4 : List DesubTree := d646 :: d644_l5
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d644_l4 = true := checkDesubChildren_cons_of d646_ok d644_l5_ok
private def d647 : DesubTree := (DG 0 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d647 = true := rfl
private def d644_l3 : List DesubTree := d647 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d644_l3 = true := checkDesubChildren_cons_of d647_ok d644_l4_ok
private def d648 : DesubTree := (DG 0 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d648 = true := rfl
private def d644_l2 : List DesubTree := d648 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d644_l2 = true := checkDesubChildren_cons_of d648_ok d644_l3_ok
private def d649 : DesubTree := (DG 0 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d649 = true := rfl
private def d644_l1 : List DesubTree := d649 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d644_l1 = true := checkDesubChildren_cons_of d649_ok d644_l2_ok
private def d650 : DesubTree := (DG 0 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2332 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d650 = true := rfl
private def d644_l0 : List DesubTree := d650 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d644_l0 = true := checkDesubChildren_cons_of d650_ok d644_l1_ok
private def d644 : DesubTree := BP 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2332 (((A0.setS 0 0).setP 1 5).setS 2 0) d644 = true := checkDesubTree_branchP_of rfl d644_l0_ok
private def d643_l0 : List DesubTree := d644 :: d643_tl
private theorem d643_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 5) 2 T 0 d643_l0 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d643 : DesubTree := BS 2 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 5) d643 = true := checkDesubTree_branchS_of rfl d643_l0_ok
private def d632_l5 : List DesubTree := d643 :: d632_l6
private theorem d632_l5_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 5 d632_l5 = true := checkDesubChildren_cons_of d643_ok d632_l6_ok
private def d651 : DesubTree := (DG 1 1)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 4) d651 = true := rfl
private def d632_l4 : List DesubTree := d651 :: d632_l5
private theorem d632_l4_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 4 d632_l4 = true := checkDesubChildren_cons_of d651_ok d632_l5_ok
private def d652 : DesubTree := (DG 1 1)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 3) d652 = true := rfl
private def d632_l3 : List DesubTree := d652 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 3 d632_l3 = true := checkDesubChildren_cons_of d652_ok d632_l4_ok
private def d653 : DesubTree := (DG 1 1)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 2) d653 = true := rfl
private def d632_l2 : List DesubTree := d653 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 2 d632_l2 = true := checkDesubChildren_cons_of d653_ok d632_l3_ok
private def d654 : DesubTree := (DG 1 1)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 1) d654 = true := rfl
private def d632_l1 : List DesubTree := d654 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 1 d632_l1 = true := checkDesubChildren_cons_of d654_ok d632_l2_ok
private def d655 : DesubTree := (DG 1 1)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2332 ((A0.setS 0 0).setP 1 0) d655 = true := rfl
private def d632_l0 : List DesubTree := d655 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 (A0.setS 0 0) 1 F 0 d632_l0 = true := checkDesubChildren_cons_of d655_ok d632_l1_ok
private def d632 : DesubTree := BP 1 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2332 (A0.setS 0 0) d632 = true := checkDesubTree_branchP_of rfl d632_l0_ok
private def d625_l0 : List DesubTree := d632 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS1Tbl st_2332 A0 0 T 0 d625_l0 = true := checkDesubChildren_cons_of d632_ok d625_l1_ok
private def d625 : DesubTree := BS 0 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2332 A0 d625 = true := checkDesubTree_branchS_of rfl d625_l0_ok
private theorem st_2332_ok : ∃ st mv, certSigmaS1Tbl.get 2332 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2332) (mv := MD d625) rfl (checkSigmaMove_desub_of rfl d625_ok)

private def st_2333 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d656_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 7 d656_tl = true := rfl
private def d657 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 6) d657 = true := rfl
private def d656_l6 : List DesubTree := d657 :: d656_tl
private theorem d656_l6_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 6 d656_l6 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 5) d658 = true := rfl
private def d656_l5 : List DesubTree := d658 :: d656_l6
private theorem d656_l5_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 5 d656_l5 = true := checkDesubChildren_cons_of d658_ok d656_l6_ok
private def d659 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 4) d659 = true := rfl
private def d656_l4 : List DesubTree := d659 :: d656_l5
private theorem d656_l4_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 4 d656_l4 = true := checkDesubChildren_cons_of d659_ok d656_l5_ok
private def d660 : DesubTree := (DL 0)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 3) d660 = true := rfl
private def d656_l3 : List DesubTree := d660 :: d656_l4
private theorem d656_l3_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 3 d656_l3 = true := checkDesubChildren_cons_of d660_ok d656_l4_ok
private def d661 : DesubTree := (DL 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 2) d661 = true := rfl
private def d656_l2 : List DesubTree := d661 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 2 d656_l2 = true := checkDesubChildren_cons_of d661_ok d656_l3_ok
private def d662 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 1) d662 = true := rfl
private def d656_l1 : List DesubTree := d662 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 1 d656_l1 = true := checkDesubChildren_cons_of d662_ok d656_l2_ok
private def d663_tl : List DesubTree := []
private theorem d663_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 9 d663_tl = true := rfl
private def d664_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 8) 2 T 1 d664_tl = true := rfl
private def d665_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 636 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DN (SW 637 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d665_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d665_tl = true := rfl
private def d666 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 635 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DN (SW 636 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d666 = true := rfl
private def d665_l5 : List DesubTree := d666 :: d665_tl
private theorem d665_l5_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d665_l5 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d667 : DesubTree := (DG 0 0)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d667 = true := rfl
private def d665_l4 : List DesubTree := d667 :: d665_l5
private theorem d665_l4_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d665_l4 = true := checkDesubChildren_cons_of d667_ok d665_l5_ok
private def d668 : DesubTree := (DG 0 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d668 = true := rfl
private def d665_l3 : List DesubTree := d668 :: d665_l4
private theorem d665_l3_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d665_l3 = true := checkDesubChildren_cons_of d668_ok d665_l4_ok
private def d669 : DesubTree := (DG 0 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d669 = true := rfl
private def d665_l2 : List DesubTree := d669 :: d665_l3
private theorem d665_l2_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d665_l2 = true := checkDesubChildren_cons_of d669_ok d665_l3_ok
private def d670 : DesubTree := (DG 0 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d670 = true := rfl
private def d665_l1 : List DesubTree := d670 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d665_l1 = true := checkDesubChildren_cons_of d670_ok d665_l2_ok
private def d671 : DesubTree := (DG 0 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d671 = true := rfl
private def d665_l0 : List DesubTree := d671 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d665_l0 = true := checkDesubChildren_cons_of d671_ok d665_l1_ok
private def d665 : DesubTree := BP 0 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 8).setS 2 0) d665 = true := checkDesubTree_branchP_of rfl d665_l0_ok
private def d664_l0 : List DesubTree := d665 :: d664_tl
private theorem d664_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 8) 2 T 0 d664_l0 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d664 : DesubTree := BS 2 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 8) d664 = true := checkDesubTree_branchS_of rfl d664_l0_ok
private def d663_l8 : List DesubTree := d664 :: d663_tl
private theorem d663_l8_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 8 d663_l8 = true := checkDesubChildren_cons_of d664_ok d663_tl_ok
private def d672 : DesubTree := (DG 1 1)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 7) d672 = true := rfl
private def d663_l7 : List DesubTree := d672 :: d663_l8
private theorem d663_l7_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 7 d663_l7 = true := checkDesubChildren_cons_of d672_ok d663_l8_ok
private def d673 : DesubTree := (DG 1 1)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 6) d673 = true := rfl
private def d663_l6 : List DesubTree := d673 :: d663_l7
private theorem d663_l6_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 6 d663_l6 = true := checkDesubChildren_cons_of d673_ok d663_l7_ok
private def d674_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d674_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 5) 2 T 1 d674_tl = true := rfl
private def d675_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 635 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DN (SW 636 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d675_tl_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d675_tl = true := rfl
private def d676 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 634 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DN (SW 635 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d676 = true := rfl
private def d675_l5 : List DesubTree := d676 :: d675_tl
private theorem d675_l5_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d675_l5 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d677 : DesubTree := (DG 0 0)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d677 = true := rfl
private def d675_l4 : List DesubTree := d677 :: d675_l5
private theorem d675_l4_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d675_l4 = true := checkDesubChildren_cons_of d677_ok d675_l5_ok
private def d678 : DesubTree := (DG 0 0)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d678 = true := rfl
private def d675_l3 : List DesubTree := d678 :: d675_l4
private theorem d675_l3_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d675_l3 = true := checkDesubChildren_cons_of d678_ok d675_l4_ok
private def d679 : DesubTree := (DG 0 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d679 = true := rfl
private def d675_l2 : List DesubTree := d679 :: d675_l3
private theorem d675_l2_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d675_l2 = true := checkDesubChildren_cons_of d679_ok d675_l3_ok
private def d680 : DesubTree := (DG 0 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d680 = true := rfl
private def d675_l1 : List DesubTree := d680 :: d675_l2
private theorem d675_l1_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d675_l1 = true := checkDesubChildren_cons_of d680_ok d675_l2_ok
private def d681 : DesubTree := (DG 0 0)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2333 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d681 = true := rfl
private def d675_l0 : List DesubTree := d681 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d675_l0 = true := checkDesubChildren_cons_of d681_ok d675_l1_ok
private def d675 : DesubTree := BP 0 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2333 (((A0.setS 0 0).setP 1 5).setS 2 0) d675 = true := checkDesubTree_branchP_of rfl d675_l0_ok
private def d674_l0 : List DesubTree := d675 :: d674_tl
private theorem d674_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 5) 2 T 0 d674_l0 = true := checkDesubChildren_cons_of d675_ok d674_tl_ok
private def d674 : DesubTree := BS 2 d674_l0
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 5) d674 = true := checkDesubTree_branchS_of rfl d674_l0_ok
private def d663_l5 : List DesubTree := d674 :: d663_l6
private theorem d663_l5_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 5 d663_l5 = true := checkDesubChildren_cons_of d674_ok d663_l6_ok
private def d682 : DesubTree := (DG 1 1)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 4) d682 = true := rfl
private def d663_l4 : List DesubTree := d682 :: d663_l5
private theorem d663_l4_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 4 d663_l4 = true := checkDesubChildren_cons_of d682_ok d663_l5_ok
private def d683 : DesubTree := (DG 1 1)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 3) d683 = true := rfl
private def d663_l3 : List DesubTree := d683 :: d663_l4
private theorem d663_l3_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 3 d663_l3 = true := checkDesubChildren_cons_of d683_ok d663_l4_ok
private def d684 : DesubTree := (DG 1 1)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 2) d684 = true := rfl
private def d663_l2 : List DesubTree := d684 :: d663_l3
private theorem d663_l2_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 2 d663_l2 = true := checkDesubChildren_cons_of d684_ok d663_l3_ok
private def d685 : DesubTree := (DG 1 1)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 1) d685 = true := rfl
private def d663_l1 : List DesubTree := d685 :: d663_l2
private theorem d663_l1_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 1 d663_l1 = true := checkDesubChildren_cons_of d685_ok d663_l2_ok
private def d686 : DesubTree := (DG 1 1)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2333 ((A0.setS 0 0).setP 1 0) d686 = true := rfl
private def d663_l0 : List DesubTree := d686 :: d663_l1
private theorem d663_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 (A0.setS 0 0) 1 F 0 d663_l0 = true := checkDesubChildren_cons_of d686_ok d663_l1_ok
private def d663 : DesubTree := BP 1 d663_l0
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2333 (A0.setS 0 0) d663 = true := checkDesubTree_branchP_of rfl d663_l0_ok
private def d656_l0 : List DesubTree := d663 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS1Tbl st_2333 A0 0 T 0 d656_l0 = true := checkDesubChildren_cons_of d663_ok d656_l1_ok
private def d656 : DesubTree := BS 0 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2333 A0 d656 = true := checkDesubTree_branchS_of rfl d656_l0_ok
private theorem st_2333_ok : ∃ st mv, certSigmaS1Tbl.get 2333 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2333) (mv := MD d656) rfl (checkSigmaMove_desub_of rfl d656_ok)

private def st_2334 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d687_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 7 d687_tl = true := rfl
private def d688 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 6) d688 = true := rfl
private def d687_l6 : List DesubTree := d688 :: d687_tl
private theorem d687_l6_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 6 d687_l6 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d689 : DesubTree := (DL 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 5) d689 = true := rfl
private def d687_l5 : List DesubTree := d689 :: d687_l6
private theorem d687_l5_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 5 d687_l5 = true := checkDesubChildren_cons_of d689_ok d687_l6_ok
private def d690 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 4) d690 = true := rfl
private def d687_l4 : List DesubTree := d690 :: d687_l5
private theorem d687_l4_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 4 d687_l4 = true := checkDesubChildren_cons_of d690_ok d687_l5_ok
private def d691 : DesubTree := (DL 0)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 3) d691 = true := rfl
private def d687_l3 : List DesubTree := d691 :: d687_l4
private theorem d687_l3_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 3 d687_l3 = true := checkDesubChildren_cons_of d691_ok d687_l4_ok
private def d692 : DesubTree := (DL 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 2) d692 = true := rfl
private def d687_l2 : List DesubTree := d692 :: d687_l3
private theorem d687_l2_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 2 d687_l2 = true := checkDesubChildren_cons_of d692_ok d687_l3_ok
private def d693 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 1) d693 = true := rfl
private def d687_l1 : List DesubTree := d693 :: d687_l2
private theorem d687_l1_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 1 d687_l1 = true := checkDesubChildren_cons_of d693_ok d687_l2_ok
private def d694_tl : List DesubTree := []
private theorem d694_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 9 d694_tl = true := rfl
private def d695_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 8) 2 T 1 d695_tl = true := rfl
private def d696_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2718 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DN (SW 2719 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d696_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d696_tl = true := rfl
private def d697 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2717 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DN (SW 2718 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d697 = true := rfl
private def d696_l5 : List DesubTree := d697 :: d696_tl
private theorem d696_l5_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d696_l5 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d698 : DesubTree := (DG 0 0)
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d698 = true := rfl
private def d696_l4 : List DesubTree := d698 :: d696_l5
private theorem d696_l4_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d696_l4 = true := checkDesubChildren_cons_of d698_ok d696_l5_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d699 = true := rfl
private def d696_l3 : List DesubTree := d699 :: d696_l4
private theorem d696_l3_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d696_l3 = true := checkDesubChildren_cons_of d699_ok d696_l4_ok
private def d700 : DesubTree := (DG 0 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d700 = true := rfl
private def d696_l2 : List DesubTree := d700 :: d696_l3
private theorem d696_l2_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d696_l2 = true := checkDesubChildren_cons_of d700_ok d696_l3_ok
private def d701 : DesubTree := (DG 0 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d701 = true := rfl
private def d696_l1 : List DesubTree := d701 :: d696_l2
private theorem d696_l1_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d696_l1 = true := checkDesubChildren_cons_of d701_ok d696_l2_ok
private def d702 : DesubTree := (DG 0 0)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d702 = true := rfl
private def d696_l0 : List DesubTree := d702 :: d696_l1
private theorem d696_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d696_l0 = true := checkDesubChildren_cons_of d702_ok d696_l1_ok
private def d696 : DesubTree := BP 0 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 8).setS 2 0) d696 = true := checkDesubTree_branchP_of rfl d696_l0_ok
private def d695_l0 : List DesubTree := d696 :: d695_tl
private theorem d695_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 8) 2 T 0 d695_l0 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d695 : DesubTree := BS 2 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 8) d695 = true := checkDesubTree_branchS_of rfl d695_l0_ok
private def d694_l8 : List DesubTree := d695 :: d694_tl
private theorem d694_l8_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 8 d694_l8 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d703 : DesubTree := (DG 1 1)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 7) d703 = true := rfl
private def d694_l7 : List DesubTree := d703 :: d694_l8
private theorem d694_l7_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 7 d694_l7 = true := checkDesubChildren_cons_of d703_ok d694_l8_ok
private def d704 : DesubTree := (DG 1 1)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 6) d704 = true := rfl
private def d694_l6 : List DesubTree := d704 :: d694_l7
private theorem d694_l6_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 6 d694_l6 = true := checkDesubChildren_cons_of d704_ok d694_l7_ok
private def d705_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 5) 2 T 1 d705_tl = true := rfl
private def d706_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2717 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DN (SW 2718 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d706_tl_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d706_tl = true := rfl
private def d707 : DesubTree := (BS 1 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2716 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DN (SW 2717 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d707 = true := rfl
private def d706_l5 : List DesubTree := d707 :: d706_tl
private theorem d706_l5_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d706_l5 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d708 : DesubTree := (DG 0 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d708 = true := rfl
private def d706_l4 : List DesubTree := d708 :: d706_l5
private theorem d706_l4_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d706_l4 = true := checkDesubChildren_cons_of d708_ok d706_l5_ok
private def d709 : DesubTree := (DG 0 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d709 = true := rfl
private def d706_l3 : List DesubTree := d709 :: d706_l4
private theorem d706_l3_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d706_l3 = true := checkDesubChildren_cons_of d709_ok d706_l4_ok
private def d710 : DesubTree := (DG 0 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d710 = true := rfl
private def d706_l2 : List DesubTree := d710 :: d706_l3
private theorem d706_l2_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d706_l2 = true := checkDesubChildren_cons_of d710_ok d706_l3_ok
private def d711 : DesubTree := (DG 0 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d711 = true := rfl
private def d706_l1 : List DesubTree := d711 :: d706_l2
private theorem d706_l1_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d706_l1 = true := checkDesubChildren_cons_of d711_ok d706_l2_ok
private def d712 : DesubTree := (DG 0 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2334 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d712 = true := rfl
private def d706_l0 : List DesubTree := d712 :: d706_l1
private theorem d706_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d706_l0 = true := checkDesubChildren_cons_of d712_ok d706_l1_ok
private def d706 : DesubTree := BP 0 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2334 (((A0.setS 0 0).setP 1 5).setS 2 0) d706 = true := checkDesubTree_branchP_of rfl d706_l0_ok
private def d705_l0 : List DesubTree := d706 :: d705_tl
private theorem d705_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 5) 2 T 0 d705_l0 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d705 : DesubTree := BS 2 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 5) d705 = true := checkDesubTree_branchS_of rfl d705_l0_ok
private def d694_l5 : List DesubTree := d705 :: d694_l6
private theorem d694_l5_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 5 d694_l5 = true := checkDesubChildren_cons_of d705_ok d694_l6_ok
private def d713 : DesubTree := (DG 1 1)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 4) d713 = true := rfl
private def d694_l4 : List DesubTree := d713 :: d694_l5
private theorem d694_l4_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 4 d694_l4 = true := checkDesubChildren_cons_of d713_ok d694_l5_ok
private def d714 : DesubTree := (DG 1 1)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 3) d714 = true := rfl
private def d694_l3 : List DesubTree := d714 :: d694_l4
private theorem d694_l3_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 3 d694_l3 = true := checkDesubChildren_cons_of d714_ok d694_l4_ok
private def d715 : DesubTree := (DG 1 1)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 2) d715 = true := rfl
private def d694_l2 : List DesubTree := d715 :: d694_l3
private theorem d694_l2_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 2 d694_l2 = true := checkDesubChildren_cons_of d715_ok d694_l3_ok
private def d716 : DesubTree := (DG 1 1)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 1) d716 = true := rfl
private def d694_l1 : List DesubTree := d716 :: d694_l2
private theorem d694_l1_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 1 d694_l1 = true := checkDesubChildren_cons_of d716_ok d694_l2_ok
private def d717 : DesubTree := (DG 1 1)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2334 ((A0.setS 0 0).setP 1 0) d717 = true := rfl
private def d694_l0 : List DesubTree := d717 :: d694_l1
private theorem d694_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 (A0.setS 0 0) 1 F 0 d694_l0 = true := checkDesubChildren_cons_of d717_ok d694_l1_ok
private def d694 : DesubTree := BP 1 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2334 (A0.setS 0 0) d694 = true := checkDesubTree_branchP_of rfl d694_l0_ok
private def d687_l0 : List DesubTree := d694 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS1Tbl st_2334 A0 0 T 0 d687_l0 = true := checkDesubChildren_cons_of d694_ok d687_l1_ok
private def d687 : DesubTree := BS 0 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2334 A0 d687 = true := checkDesubTree_branchS_of rfl d687_l0_ok
private theorem st_2334_ok : ∃ st mv, certSigmaS1Tbl.get 2334 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2334) (mv := MD d687) rfl (checkSigmaMove_desub_of rfl d687_ok)

private def st_2335 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 7)
private def d718_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 8 d718_tl = true := rfl
private def d719_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d719_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 7) 1 F 3 d719_tl = true := rfl
private def d720_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d720_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 8 d720_tl = true := rfl
private def d721_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d721_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 3 d721_tl = true := rfl
private def d722 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) d722 = true := rfl
private def d721_l2 : List DesubTree := d722 :: d721_tl
private theorem d721_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 2 d721_l2 = true := checkDesubChildren_cons_of d722_ok d721_tl_ok
private def d723 : DesubTree := (DG 0 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 1) d723 = true := rfl
private def d721_l1 : List DesubTree := d723 :: d721_l2
private theorem d721_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 1 d721_l1 = true := checkDesubChildren_cons_of d723_ok d721_l2_ok
private def d724 : DesubTree := (DG 0 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 0) d724 = true := rfl
private def d721_l0 : List DesubTree := d724 :: d721_l1
private theorem d721_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 0 d721_l0 = true := checkDesubChildren_cons_of d724_ok d721_l1_ok
private def d721 : DesubTree := BP 0 d721_l0
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 7) d721 = true := checkDesubTree_branchP_of rfl d721_l0_ok
private def d720_l7 : List DesubTree := d721 :: d720_tl
private theorem d720_l7_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 7 d720_l7 = true := checkDesubChildren_cons_of d721_ok d720_tl_ok
private def d725 : DesubTree := (DG 5 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 6) d725 = true := rfl
private def d720_l6 : List DesubTree := d725 :: d720_l7
private theorem d720_l6_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 6 d720_l6 = true := checkDesubChildren_cons_of d725_ok d720_l7_ok
private def d726 : DesubTree := (DG 5 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 5) d726 = true := rfl
private def d720_l5 : List DesubTree := d726 :: d720_l6
private theorem d720_l5_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 5 d720_l5 = true := checkDesubChildren_cons_of d726_ok d720_l6_ok
private def d727_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d727_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 3 d727_tl = true := rfl
private def d728 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) d728 = true := rfl
private def d727_l2 : List DesubTree := d728 :: d727_tl
private theorem d727_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 2 d727_l2 = true := checkDesubChildren_cons_of d728_ok d727_tl_ok
private def d729 : DesubTree := (DG 0 0)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 1) d729 = true := rfl
private def d727_l1 : List DesubTree := d729 :: d727_l2
private theorem d727_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 1 d727_l1 = true := checkDesubChildren_cons_of d729_ok d727_l2_ok
private def d730 : DesubTree := (DG 0 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 0) d730 = true := rfl
private def d727_l0 : List DesubTree := d730 :: d727_l1
private theorem d727_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 0 d727_l0 = true := checkDesubChildren_cons_of d730_ok d727_l1_ok
private def d727 : DesubTree := BP 0 d727_l0
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 4) d727 = true := checkDesubTree_branchP_of rfl d727_l0_ok
private def d720_l4 : List DesubTree := d727 :: d720_l5
private theorem d720_l4_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 4 d720_l4 = true := checkDesubChildren_cons_of d727_ok d720_l5_ok
private def d731 : DesubTree := (DG 5 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 3) d731 = true := rfl
private def d720_l3 : List DesubTree := d731 :: d720_l4
private theorem d720_l3_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 3 d720_l3 = true := checkDesubChildren_cons_of d731_ok d720_l4_ok
private def d732 : DesubTree := (DG 5 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 2) d732 = true := rfl
private def d720_l2 : List DesubTree := d732 :: d720_l3
private theorem d720_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 2 d720_l2 = true := checkDesubChildren_cons_of d732_ok d720_l3_ok
private def d733 : DesubTree := (DG 5 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 1) d733 = true := rfl
private def d720_l1 : List DesubTree := d733 :: d720_l2
private theorem d720_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 1 d720_l1 = true := checkDesubChildren_cons_of d733_ok d720_l2_ok
private def d734 : DesubTree := (DG 5 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 7).setP 1 2).setS 2 0) d734 = true := rfl
private def d720_l0 : List DesubTree := d734 :: d720_l1
private theorem d720_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) 2 T 0 d720_l0 = true := checkDesubChildren_cons_of d734_ok d720_l1_ok
private def d720 : DesubTree := BS 2 d720_l0
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 2) d720 = true := checkDesubTree_branchS_of rfl d720_l0_ok
private def d719_l2 : List DesubTree := d720 :: d719_tl
private theorem d719_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 7) 1 F 2 d719_l2 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d735 : DesubTree := (DG 1 1)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 1) d735 = true := rfl
private def d719_l1 : List DesubTree := d735 :: d719_l2
private theorem d719_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 7) 1 F 1 d719_l1 = true := checkDesubChildren_cons_of d735_ok d719_l2_ok
private def d736 : DesubTree := (DG 1 1)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 7).setP 1 0) d736 = true := rfl
private def d719_l0 : List DesubTree := d736 :: d719_l1
private theorem d719_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 7) 1 F 0 d719_l0 = true := checkDesubChildren_cons_of d736_ok d719_l1_ok
private def d719 : DesubTree := BP 1 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 7) d719 = true := checkDesubTree_branchP_of rfl d719_l0_ok
private def d718_l7 : List DesubTree := d719 :: d718_tl
private theorem d718_l7_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 7 d718_l7 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d737 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 6) d737 = true := rfl
private def d718_l6 : List DesubTree := d737 :: d718_l7
private theorem d718_l6_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 6 d718_l6 = true := checkDesubChildren_cons_of d737_ok d718_l7_ok
private def d738 : DesubTree := (DL 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 5) d738 = true := rfl
private def d718_l5 : List DesubTree := d738 :: d718_l6
private theorem d718_l5_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 5 d718_l5 = true := checkDesubChildren_cons_of d738_ok d718_l6_ok
private def d739_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d739_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 4) 1 F 3 d739_tl = true := rfl
private def d740_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d740_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 8 d740_tl = true := rfl
private def d741_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 3 d741_tl = true := rfl
private def d742 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) d742 = true := rfl
private def d741_l2 : List DesubTree := d742 :: d741_tl
private theorem d741_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 2 d741_l2 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d743 : DesubTree := (DG 0 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 1) d743 = true := rfl
private def d741_l1 : List DesubTree := d743 :: d741_l2
private theorem d741_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 1 d741_l1 = true := checkDesubChildren_cons_of d743_ok d741_l2_ok
private def d744 : DesubTree := (DG 0 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 0) d744 = true := rfl
private def d741_l0 : List DesubTree := d744 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 0 d741_l0 = true := checkDesubChildren_cons_of d744_ok d741_l1_ok
private def d741 : DesubTree := BP 0 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 7) d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private def d740_l7 : List DesubTree := d741 :: d740_tl
private theorem d740_l7_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 7 d740_l7 = true := checkDesubChildren_cons_of d741_ok d740_tl_ok
private def d745 : DesubTree := (DG 5 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 6) d745 = true := rfl
private def d740_l6 : List DesubTree := d745 :: d740_l7
private theorem d740_l6_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 6 d740_l6 = true := checkDesubChildren_cons_of d745_ok d740_l7_ok
private def d746 : DesubTree := (DG 5 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 5) d746 = true := rfl
private def d740_l5 : List DesubTree := d746 :: d740_l6
private theorem d740_l5_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 5 d740_l5 = true := checkDesubChildren_cons_of d746_ok d740_l6_ok
private def d747_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 3 d747_tl = true := rfl
private def d748 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) d748 = true := rfl
private def d747_l2 : List DesubTree := d748 :: d747_tl
private theorem d747_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 2 d747_l2 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d749 : DesubTree := (DG 0 0)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 1) d749 = true := rfl
private def d747_l1 : List DesubTree := d749 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 1 d747_l1 = true := checkDesubChildren_cons_of d749_ok d747_l2_ok
private def d750 : DesubTree := (DG 0 0)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2335 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 0) d750 = true := rfl
private def d747_l0 : List DesubTree := d750 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 0 d747_l0 = true := checkDesubChildren_cons_of d750_ok d747_l1_ok
private def d747 : DesubTree := BP 0 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 4) d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private def d740_l4 : List DesubTree := d747 :: d740_l5
private theorem d740_l4_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 4 d740_l4 = true := checkDesubChildren_cons_of d747_ok d740_l5_ok
private def d751 : DesubTree := (DG 5 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 3) d751 = true := rfl
private def d740_l3 : List DesubTree := d751 :: d740_l4
private theorem d740_l3_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 3 d740_l3 = true := checkDesubChildren_cons_of d751_ok d740_l4_ok
private def d752 : DesubTree := (DG 5 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 2) d752 = true := rfl
private def d740_l2 : List DesubTree := d752 :: d740_l3
private theorem d740_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 2 d740_l2 = true := checkDesubChildren_cons_of d752_ok d740_l3_ok
private def d753 : DesubTree := (DG 5 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 1) d753 = true := rfl
private def d740_l1 : List DesubTree := d753 :: d740_l2
private theorem d740_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 1 d740_l1 = true := checkDesubChildren_cons_of d753_ok d740_l2_ok
private def d754 : DesubTree := (DG 5 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2335 (((A0.setS 0 4).setP 1 2).setS 2 0) d754 = true := rfl
private def d740_l0 : List DesubTree := d754 :: d740_l1
private theorem d740_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) 2 T 0 d740_l0 = true := checkDesubChildren_cons_of d754_ok d740_l1_ok
private def d740 : DesubTree := BS 2 d740_l0
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 2) d740 = true := checkDesubTree_branchS_of rfl d740_l0_ok
private def d739_l2 : List DesubTree := d740 :: d739_tl
private theorem d739_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 4) 1 F 2 d739_l2 = true := checkDesubChildren_cons_of d740_ok d739_tl_ok
private def d755 : DesubTree := (DG 1 1)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 1) d755 = true := rfl
private def d739_l1 : List DesubTree := d755 :: d739_l2
private theorem d739_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 4) 1 F 1 d739_l1 = true := checkDesubChildren_cons_of d755_ok d739_l2_ok
private def d756 : DesubTree := (DG 1 1)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 4).setP 1 0) d756 = true := rfl
private def d739_l0 : List DesubTree := d756 :: d739_l1
private theorem d739_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 4) 1 F 0 d739_l0 = true := checkDesubChildren_cons_of d756_ok d739_l1_ok
private def d739 : DesubTree := BP 1 d739_l0
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 4) d739 = true := checkDesubTree_branchP_of rfl d739_l0_ok
private def d718_l4 : List DesubTree := d739 :: d718_l5
private theorem d718_l4_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 4 d718_l4 = true := checkDesubChildren_cons_of d739_ok d718_l5_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 3) d757 = true := rfl
private def d718_l3 : List DesubTree := d757 :: d718_l4
private theorem d718_l3_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 3 d718_l3 = true := checkDesubChildren_cons_of d757_ok d718_l4_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 2) d758 = true := rfl
private def d718_l2 : List DesubTree := d758 :: d718_l3
private theorem d718_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 2 d718_l2 = true := checkDesubChildren_cons_of d758_ok d718_l3_ok
private def d759 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 1) d759 = true := rfl
private def d718_l1 : List DesubTree := d759 :: d718_l2
private theorem d718_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 1 d718_l1 = true := checkDesubChildren_cons_of d759_ok d718_l2_ok
private def d760_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d760_tl_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 0) 1 F 4 d760_tl = true := rfl
private def d761 : DesubTree := (DG 1 1)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 0).setP 1 3) d761 = true := rfl
private def d760_l3 : List DesubTree := d761 :: d760_tl
private theorem d760_l3_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 0) 1 F 3 d760_l3 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DG 1 1)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 0).setP 1 2) d762 = true := rfl
private def d760_l2 : List DesubTree := d762 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 0) 1 F 2 d760_l2 = true := checkDesubChildren_cons_of d762_ok d760_l3_ok
private def d763 : DesubTree := (DG 1 1)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 0).setP 1 1) d763 = true := rfl
private def d760_l1 : List DesubTree := d763 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 0) 1 F 1 d760_l1 = true := checkDesubChildren_cons_of d763_ok d760_l2_ok
private def d764 : DesubTree := (DG 1 1)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2335 ((A0.setS 0 0).setP 1 0) d764 = true := rfl
private def d760_l0 : List DesubTree := d764 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 (A0.setS 0 0) 1 F 0 d760_l0 = true := checkDesubChildren_cons_of d764_ok d760_l1_ok
private def d760 : DesubTree := BP 1 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2335 (A0.setS 0 0) d760 = true := checkDesubTree_branchP_of rfl d760_l0_ok
private def d718_l0 : List DesubTree := d760 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS1Tbl st_2335 A0 0 T 0 d718_l0 = true := checkDesubChildren_cons_of d760_ok d718_l1_ok
private def d718 : DesubTree := BS 0 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2335 A0 d718 = true := checkDesubTree_branchS_of rfl d718_l0_ok
private theorem st_2335_ok : ∃ st mv, certSigmaS1Tbl.get 2335 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2335) (mv := MD d718) rfl (checkSigmaMove_desub_of rfl d718_ok)

private def st_2336 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d765_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d765_tl_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 8 d765_tl = true := rfl
private def d766_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d766_tl_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 7) 1 F 3 d766_tl = true := rfl
private def d767_tl : List DesubTree := [(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d767_tl_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 5 d767_tl = true := rfl
private def d768 : DesubTree := (BP 0 [(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 4 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 8 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2336 (((A0.setS 0 7).setP 1 2).setS 2 4) d768 = true := rfl
private def d767_l4 : List DesubTree := d768 :: d767_tl
private theorem d767_l4_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 4 d767_l4 = true := checkDesubChildren_cons_of d768_ok d767_tl_ok
private def d769 : DesubTree := (DG 5 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2336 (((A0.setS 0 7).setP 1 2).setS 2 3) d769 = true := rfl
private def d767_l3 : List DesubTree := d769 :: d767_l4
private theorem d767_l3_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 3 d767_l3 = true := checkDesubChildren_cons_of d769_ok d767_l4_ok
private def d770 : DesubTree := (DG 5 0)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2336 (((A0.setS 0 7).setP 1 2).setS 2 2) d770 = true := rfl
private def d767_l2 : List DesubTree := d770 :: d767_l3
private theorem d767_l2_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 2 d767_l2 = true := checkDesubChildren_cons_of d770_ok d767_l3_ok
private def d771 : DesubTree := (DG 5 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2336 (((A0.setS 0 7).setP 1 2).setS 2 1) d771 = true := rfl
private def d767_l1 : List DesubTree := d771 :: d767_l2
private theorem d767_l1_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 1 d767_l1 = true := checkDesubChildren_cons_of d771_ok d767_l2_ok
private def d772 : DesubTree := (DG 5 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2336 (((A0.setS 0 7).setP 1 2).setS 2 0) d772 = true := rfl
private def d767_l0 : List DesubTree := d772 :: d767_l1
private theorem d767_l0_ok : checkDesubChildren certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) 2 T 0 d767_l0 = true := checkDesubChildren_cons_of d772_ok d767_l1_ok
private def d767 : DesubTree := BS 2 d767_l0
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 2) d767 = true := checkDesubTree_branchS_of rfl d767_l0_ok
private def d766_l2 : List DesubTree := d767 :: d766_tl
private theorem d766_l2_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 7) 1 F 2 d766_l2 = true := checkDesubChildren_cons_of d767_ok d766_tl_ok
private def d773 : DesubTree := (DG 1 1)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 1) d773 = true := rfl
private def d766_l1 : List DesubTree := d773 :: d766_l2
private theorem d766_l1_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 7) 1 F 1 d766_l1 = true := checkDesubChildren_cons_of d773_ok d766_l2_ok
private def d774 : DesubTree := (DG 1 1)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 7).setP 1 0) d774 = true := rfl
private def d766_l0 : List DesubTree := d774 :: d766_l1
private theorem d766_l0_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 7) 1 F 0 d766_l0 = true := checkDesubChildren_cons_of d774_ok d766_l1_ok
private def d766 : DesubTree := BP 1 d766_l0
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 7) d766 = true := checkDesubTree_branchP_of rfl d766_l0_ok
private def d765_l7 : List DesubTree := d766 :: d765_tl
private theorem d765_l7_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 7 d765_l7 = true := checkDesubChildren_cons_of d766_ok d765_tl_ok
private def d775 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 6) d775 = true := rfl
private def d765_l6 : List DesubTree := d775 :: d765_l7
private theorem d765_l6_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 6 d765_l6 = true := checkDesubChildren_cons_of d775_ok d765_l7_ok
private def d776 : DesubTree := (DL 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 5) d776 = true := rfl
private def d765_l5 : List DesubTree := d776 :: d765_l6
private theorem d765_l5_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 5 d765_l5 = true := checkDesubChildren_cons_of d776_ok d765_l6_ok
private def d777 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 4) d777 = true := rfl
private def d765_l4 : List DesubTree := d777 :: d765_l5
private theorem d765_l4_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 4 d765_l4 = true := checkDesubChildren_cons_of d777_ok d765_l5_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 3) d778 = true := rfl
private def d765_l3 : List DesubTree := d778 :: d765_l4
private theorem d765_l3_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 3 d765_l3 = true := checkDesubChildren_cons_of d778_ok d765_l4_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 2) d779 = true := rfl
private def d765_l2 : List DesubTree := d779 :: d765_l3
private theorem d765_l2_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 2 d765_l2 = true := checkDesubChildren_cons_of d779_ok d765_l3_ok
private def d780 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 1) d780 = true := rfl
private def d765_l1 : List DesubTree := d780 :: d765_l2
private theorem d765_l1_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 1 d765_l1 = true := checkDesubChildren_cons_of d780_ok d765_l2_ok
private def d781_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d781_tl_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 0) 1 F 4 d781_tl = true := rfl
private def d782 : DesubTree := (DG 1 1)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 0).setP 1 3) d782 = true := rfl
private def d781_l3 : List DesubTree := d782 :: d781_tl
private theorem d781_l3_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 0) 1 F 3 d781_l3 = true := checkDesubChildren_cons_of d782_ok d781_tl_ok
private def d783 : DesubTree := (DG 1 1)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 0).setP 1 2) d783 = true := rfl
private def d781_l2 : List DesubTree := d783 :: d781_l3
private theorem d781_l2_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 0) 1 F 2 d781_l2 = true := checkDesubChildren_cons_of d783_ok d781_l3_ok
private def d784 : DesubTree := (DG 1 1)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 0).setP 1 1) d784 = true := rfl
private def d781_l1 : List DesubTree := d784 :: d781_l2
private theorem d781_l1_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 0) 1 F 1 d781_l1 = true := checkDesubChildren_cons_of d784_ok d781_l2_ok
private def d785 : DesubTree := (DG 1 1)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2336 ((A0.setS 0 0).setP 1 0) d785 = true := rfl
private def d781_l0 : List DesubTree := d785 :: d781_l1
private theorem d781_l0_ok : checkDesubChildren certSigmaS1Tbl st_2336 (A0.setS 0 0) 1 F 0 d781_l0 = true := checkDesubChildren_cons_of d785_ok d781_l1_ok
private def d781 : DesubTree := BP 1 d781_l0
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2336 (A0.setS 0 0) d781 = true := checkDesubTree_branchP_of rfl d781_l0_ok
private def d765_l0 : List DesubTree := d781 :: d765_l1
private theorem d765_l0_ok : checkDesubChildren certSigmaS1Tbl st_2336 A0 0 T 0 d765_l0 = true := checkDesubChildren_cons_of d781_ok d765_l1_ok
private def d765 : DesubTree := BS 0 d765_l0
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2336 A0 d765 = true := checkDesubTree_branchS_of rfl d765_l0_ok
private theorem st_2336_ok : ∃ st mv, certSigmaS1Tbl.get 2336 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2336) (mv := MD d765) rfl (checkSigmaMove_desub_of rfl d765_ok)

private def st_2337 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d786_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 8 d786_tl = true := rfl
private def d787_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 7) 1 F 3 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 8 d788_tl = true := rfl
private def d789_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d789_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 3 d789_tl = true := rfl
private def d790 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) d790 = true := rfl
private def d789_l2 : List DesubTree := d790 :: d789_tl
private theorem d789_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 2 d789_l2 = true := checkDesubChildren_cons_of d790_ok d789_tl_ok
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 1) d791 = true := rfl
private def d789_l1 : List DesubTree := d791 :: d789_l2
private theorem d789_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 1 d789_l1 = true := checkDesubChildren_cons_of d791_ok d789_l2_ok
private def d792 : DesubTree := (DG 0 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 0) d792 = true := rfl
private def d789_l0 : List DesubTree := d792 :: d789_l1
private theorem d789_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 0 d789_l0 = true := checkDesubChildren_cons_of d792_ok d789_l1_ok
private def d789 : DesubTree := BP 0 d789_l0
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 7) d789 = true := checkDesubTree_branchP_of rfl d789_l0_ok
private def d788_l7 : List DesubTree := d789 :: d788_tl
private theorem d788_l7_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 7 d788_l7 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d793 : DesubTree := (DG 5 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 6) d793 = true := rfl
private def d788_l6 : List DesubTree := d793 :: d788_l7
private theorem d788_l6_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 6 d788_l6 = true := checkDesubChildren_cons_of d793_ok d788_l7_ok
private def d794 : DesubTree := (DG 5 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 5) d794 = true := rfl
private def d788_l5 : List DesubTree := d794 :: d788_l6
private theorem d788_l5_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 5 d788_l5 = true := checkDesubChildren_cons_of d794_ok d788_l6_ok
private def d795_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d795_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 3 d795_tl = true := rfl
private def d796 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) d796 = true := rfl
private def d795_l2 : List DesubTree := d796 :: d795_tl
private theorem d795_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 2 d795_l2 = true := checkDesubChildren_cons_of d796_ok d795_tl_ok
private def d797 : DesubTree := (DG 0 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 1) d797 = true := rfl
private def d795_l1 : List DesubTree := d797 :: d795_l2
private theorem d795_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 1 d795_l1 = true := checkDesubChildren_cons_of d797_ok d795_l2_ok
private def d798 : DesubTree := (DG 0 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 0) d798 = true := rfl
private def d795_l0 : List DesubTree := d798 :: d795_l1
private theorem d795_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 0 d795_l0 = true := checkDesubChildren_cons_of d798_ok d795_l1_ok
private def d795 : DesubTree := BP 0 d795_l0
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 4) d795 = true := checkDesubTree_branchP_of rfl d795_l0_ok
private def d788_l4 : List DesubTree := d795 :: d788_l5
private theorem d788_l4_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 4 d788_l4 = true := checkDesubChildren_cons_of d795_ok d788_l5_ok
private def d799 : DesubTree := (DG 5 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 3) d799 = true := rfl
private def d788_l3 : List DesubTree := d799 :: d788_l4
private theorem d788_l3_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 3 d788_l3 = true := checkDesubChildren_cons_of d799_ok d788_l4_ok
private def d800 : DesubTree := (DG 5 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 2) d800 = true := rfl
private def d788_l2 : List DesubTree := d800 :: d788_l3
private theorem d788_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 2 d788_l2 = true := checkDesubChildren_cons_of d800_ok d788_l3_ok
private def d801 : DesubTree := (DG 5 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 1) d801 = true := rfl
private def d788_l1 : List DesubTree := d801 :: d788_l2
private theorem d788_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 1 d788_l1 = true := checkDesubChildren_cons_of d801_ok d788_l2_ok
private def d802 : DesubTree := (DG 5 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 7).setP 1 2).setS 2 0) d802 = true := rfl
private def d788_l0 : List DesubTree := d802 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) 2 T 0 d788_l0 = true := checkDesubChildren_cons_of d802_ok d788_l1_ok
private def d788 : DesubTree := BS 2 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 2) d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def d787_l2 : List DesubTree := d788 :: d787_tl
private theorem d787_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 7) 1 F 2 d787_l2 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d803 : DesubTree := (DG 1 1)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 1) d803 = true := rfl
private def d787_l1 : List DesubTree := d803 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 7) 1 F 1 d787_l1 = true := checkDesubChildren_cons_of d803_ok d787_l2_ok
private def d804 : DesubTree := (DG 1 1)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 7).setP 1 0) d804 = true := rfl
private def d787_l0 : List DesubTree := d804 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 7) 1 F 0 d787_l0 = true := checkDesubChildren_cons_of d804_ok d787_l1_ok
private def d787 : DesubTree := BP 1 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 7) d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def d786_l7 : List DesubTree := d787 :: d786_tl
private theorem d786_l7_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 7 d786_l7 = true := checkDesubChildren_cons_of d787_ok d786_tl_ok
private def d805 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 6) d805 = true := rfl
private def d786_l6 : List DesubTree := d805 :: d786_l7
private theorem d786_l6_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 6 d786_l6 = true := checkDesubChildren_cons_of d805_ok d786_l7_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 5) d806 = true := rfl
private def d786_l5 : List DesubTree := d806 :: d786_l6
private theorem d786_l5_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 5 d786_l5 = true := checkDesubChildren_cons_of d806_ok d786_l6_ok
private def d807_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d807_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 4) 1 F 3 d807_tl = true := rfl
private def d808_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d808_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 8 d808_tl = true := rfl
private def d809_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d809_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 3 d809_tl = true := rfl
private def d810 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) d810 = true := rfl
private def d809_l2 : List DesubTree := d810 :: d809_tl
private theorem d809_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 2 d809_l2 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DG 0 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 1) d811 = true := rfl
private def d809_l1 : List DesubTree := d811 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 1 d809_l1 = true := checkDesubChildren_cons_of d811_ok d809_l2_ok
private def d812 : DesubTree := (DG 0 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 0) d812 = true := rfl
private def d809_l0 : List DesubTree := d812 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 0 d809_l0 = true := checkDesubChildren_cons_of d812_ok d809_l1_ok
private def d809 : DesubTree := BP 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 7) d809 = true := checkDesubTree_branchP_of rfl d809_l0_ok
private def d808_l7 : List DesubTree := d809 :: d808_tl
private theorem d808_l7_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 7 d808_l7 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d813 : DesubTree := (DG 5 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 6) d813 = true := rfl
private def d808_l6 : List DesubTree := d813 :: d808_l7
private theorem d808_l6_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 6 d808_l6 = true := checkDesubChildren_cons_of d813_ok d808_l7_ok
private def d814 : DesubTree := (DG 5 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 5) d814 = true := rfl
private def d808_l5 : List DesubTree := d814 :: d808_l6
private theorem d808_l5_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 5 d808_l5 = true := checkDesubChildren_cons_of d814_ok d808_l6_ok
private def d815_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d815_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 3 d815_tl = true := rfl
private def d816 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) d816 = true := rfl
private def d815_l2 : List DesubTree := d816 :: d815_tl
private theorem d815_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 2 d815_l2 = true := checkDesubChildren_cons_of d816_ok d815_tl_ok
private def d817 : DesubTree := (DG 0 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 1) d817 = true := rfl
private def d815_l1 : List DesubTree := d817 :: d815_l2
private theorem d815_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 1 d815_l1 = true := checkDesubChildren_cons_of d817_ok d815_l2_ok
private def d818 : DesubTree := (DG 0 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2337 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 0) d818 = true := rfl
private def d815_l0 : List DesubTree := d818 :: d815_l1
private theorem d815_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 0 d815_l0 = true := checkDesubChildren_cons_of d818_ok d815_l1_ok
private def d815 : DesubTree := BP 0 d815_l0
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 4) d815 = true := checkDesubTree_branchP_of rfl d815_l0_ok
private def d808_l4 : List DesubTree := d815 :: d808_l5
private theorem d808_l4_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 4 d808_l4 = true := checkDesubChildren_cons_of d815_ok d808_l5_ok
private def d819 : DesubTree := (DG 5 0)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 3) d819 = true := rfl
private def d808_l3 : List DesubTree := d819 :: d808_l4
private theorem d808_l3_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 3 d808_l3 = true := checkDesubChildren_cons_of d819_ok d808_l4_ok
private def d820 : DesubTree := (DG 5 0)
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 2) d820 = true := rfl
private def d808_l2 : List DesubTree := d820 :: d808_l3
private theorem d808_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 2 d808_l2 = true := checkDesubChildren_cons_of d820_ok d808_l3_ok
private def d821 : DesubTree := (DG 5 0)
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 1) d821 = true := rfl
private def d808_l1 : List DesubTree := d821 :: d808_l2
private theorem d808_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 1 d808_l1 = true := checkDesubChildren_cons_of d821_ok d808_l2_ok
private def d822 : DesubTree := (DG 5 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2337 (((A0.setS 0 4).setP 1 2).setS 2 0) d822 = true := rfl
private def d808_l0 : List DesubTree := d822 :: d808_l1
private theorem d808_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) 2 T 0 d808_l0 = true := checkDesubChildren_cons_of d822_ok d808_l1_ok
private def d808 : DesubTree := BS 2 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 2) d808 = true := checkDesubTree_branchS_of rfl d808_l0_ok
private def d807_l2 : List DesubTree := d808 :: d807_tl
private theorem d807_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 4) 1 F 2 d807_l2 = true := checkDesubChildren_cons_of d808_ok d807_tl_ok
private def d823 : DesubTree := (DG 1 1)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 1) d823 = true := rfl
private def d807_l1 : List DesubTree := d823 :: d807_l2
private theorem d807_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 4) 1 F 1 d807_l1 = true := checkDesubChildren_cons_of d823_ok d807_l2_ok
private def d824 : DesubTree := (DG 1 1)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 4).setP 1 0) d824 = true := rfl
private def d807_l0 : List DesubTree := d824 :: d807_l1
private theorem d807_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 4) 1 F 0 d807_l0 = true := checkDesubChildren_cons_of d824_ok d807_l1_ok
private def d807 : DesubTree := BP 1 d807_l0
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 4) d807 = true := checkDesubTree_branchP_of rfl d807_l0_ok
private def d786_l4 : List DesubTree := d807 :: d786_l5
private theorem d786_l4_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 4 d786_l4 = true := checkDesubChildren_cons_of d807_ok d786_l5_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 3) d825 = true := rfl
private def d786_l3 : List DesubTree := d825 :: d786_l4
private theorem d786_l3_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 3 d786_l3 = true := checkDesubChildren_cons_of d825_ok d786_l4_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 2) d826 = true := rfl
private def d786_l2 : List DesubTree := d826 :: d786_l3
private theorem d786_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 2 d786_l2 = true := checkDesubChildren_cons_of d826_ok d786_l3_ok
private def d827 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 1) d827 = true := rfl
private def d786_l1 : List DesubTree := d827 :: d786_l2
private theorem d786_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 1 d786_l1 = true := checkDesubChildren_cons_of d827_ok d786_l2_ok
private def d828_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d828_tl_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 0) 1 F 4 d828_tl = true := rfl
private def d829 : DesubTree := (DG 1 1)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 0).setP 1 3) d829 = true := rfl
private def d828_l3 : List DesubTree := d829 :: d828_tl
private theorem d828_l3_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 0) 1 F 3 d828_l3 = true := checkDesubChildren_cons_of d829_ok d828_tl_ok
private def d830 : DesubTree := (DG 1 1)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 0).setP 1 2) d830 = true := rfl
private def d828_l2 : List DesubTree := d830 :: d828_l3
private theorem d828_l2_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 0) 1 F 2 d828_l2 = true := checkDesubChildren_cons_of d830_ok d828_l3_ok
private def d831 : DesubTree := (DG 1 1)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 0).setP 1 1) d831 = true := rfl
private def d828_l1 : List DesubTree := d831 :: d828_l2
private theorem d828_l1_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 0) 1 F 1 d828_l1 = true := checkDesubChildren_cons_of d831_ok d828_l2_ok
private def d832 : DesubTree := (DG 1 1)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2337 ((A0.setS 0 0).setP 1 0) d832 = true := rfl
private def d828_l0 : List DesubTree := d832 :: d828_l1
private theorem d828_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 (A0.setS 0 0) 1 F 0 d828_l0 = true := checkDesubChildren_cons_of d832_ok d828_l1_ok
private def d828 : DesubTree := BP 1 d828_l0
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2337 (A0.setS 0 0) d828 = true := checkDesubTree_branchP_of rfl d828_l0_ok
private def d786_l0 : List DesubTree := d828 :: d786_l1
private theorem d786_l0_ok : checkDesubChildren certSigmaS1Tbl st_2337 A0 0 T 0 d786_l0 = true := checkDesubChildren_cons_of d828_ok d786_l1_ok
private def d786 : DesubTree := BS 0 d786_l0
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2337 A0 d786 = true := checkDesubTree_branchS_of rfl d786_l0_ok
private theorem st_2337_ok : ∃ st mv, certSigmaS1Tbl.get 2337 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2337) (mv := MD d786) rfl (checkSigmaMove_desub_of rfl d786_ok)

private def st_2338 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 7)
private def d833_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 7 d833_tl = true := rfl
private def d834_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d834_tl_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 5 d834_tl = true := rfl
private def d835_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d835_tl_ok : checkDesubChildren certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 4) 2 T 0 d835_tl = true := rfl
private def d835 : DesubTree := BS 2 d835_tl
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 4) d835 = true := checkDesubTree_branchS_of rfl d835_tl_ok
private def d834_l4 : List DesubTree := d835 :: d834_tl
private theorem d834_l4_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 4 d834_l4 = true := checkDesubChildren_cons_of d835_ok d834_tl_ok
private def d836 : DesubTree := (DG 1 1)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 3) d836 = true := rfl
private def d834_l3 : List DesubTree := d836 :: d834_l4
private theorem d834_l3_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 3 d834_l3 = true := checkDesubChildren_cons_of d836_ok d834_l4_ok
private def d837 : DesubTree := (DG 1 1)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 2) d837 = true := rfl
private def d834_l2 : List DesubTree := d837 :: d834_l3
private theorem d834_l2_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 2 d834_l2 = true := checkDesubChildren_cons_of d837_ok d834_l3_ok
private def d838 : DesubTree := (DG 1 1)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 1) d838 = true := rfl
private def d834_l1 : List DesubTree := d838 :: d834_l2
private theorem d834_l1_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 1 d834_l1 = true := checkDesubChildren_cons_of d838_ok d834_l2_ok
private def d839 : DesubTree := (DG 1 1)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 6).setP 1 0) d839 = true := rfl
private def d834_l0 : List DesubTree := d839 :: d834_l1
private theorem d834_l0_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 6) 1 F 0 d834_l0 = true := checkDesubChildren_cons_of d839_ok d834_l1_ok
private def d834 : DesubTree := BP 1 d834_l0
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 6) d834 = true := checkDesubTree_branchP_of rfl d834_l0_ok
private def d833_l6 : List DesubTree := d834 :: d833_tl
private theorem d833_l6_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 6 d833_l6 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d840 : DesubTree := (DL 0)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 5) d840 = true := rfl
private def d833_l5 : List DesubTree := d840 :: d833_l6
private theorem d833_l5_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 5 d833_l5 = true := checkDesubChildren_cons_of d840_ok d833_l6_ok
private def d841 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 4) d841 = true := rfl
private def d833_l4 : List DesubTree := d841 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 4 d833_l4 = true := checkDesubChildren_cons_of d841_ok d833_l5_ok
private def d842 : DesubTree := (DL 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 3) d842 = true := rfl
private def d833_l3 : List DesubTree := d842 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 3 d833_l3 = true := checkDesubChildren_cons_of d842_ok d833_l4_ok
private def d843 : DesubTree := (DL 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 2) d843 = true := rfl
private def d833_l2 : List DesubTree := d843 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 2 d833_l2 = true := checkDesubChildren_cons_of d843_ok d833_l3_ok
private def d844 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 1) d844 = true := rfl
private def d833_l1 : List DesubTree := d844 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 1 d833_l1 = true := checkDesubChildren_cons_of d844_ok d833_l2_ok
private def d845_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d845_tl_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 0) 1 F 4 d845_tl = true := rfl
private def d846 : DesubTree := (DG 1 1)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 0).setP 1 3) d846 = true := rfl
private def d845_l3 : List DesubTree := d846 :: d845_tl
private theorem d845_l3_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 0) 1 F 3 d845_l3 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d847 : DesubTree := (DG 1 1)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 0).setP 1 2) d847 = true := rfl
private def d845_l2 : List DesubTree := d847 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 0) 1 F 2 d845_l2 = true := checkDesubChildren_cons_of d847_ok d845_l3_ok
private def d848 : DesubTree := (DG 1 1)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 0).setP 1 1) d848 = true := rfl
private def d845_l1 : List DesubTree := d848 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 0) 1 F 1 d845_l1 = true := checkDesubChildren_cons_of d848_ok d845_l2_ok
private def d849 : DesubTree := (DG 1 1)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2338 ((A0.setS 0 0).setP 1 0) d849 = true := rfl
private def d845_l0 : List DesubTree := d849 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS1Tbl st_2338 (A0.setS 0 0) 1 F 0 d845_l0 = true := checkDesubChildren_cons_of d849_ok d845_l1_ok
private def d845 : DesubTree := BP 1 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2338 (A0.setS 0 0) d845 = true := checkDesubTree_branchP_of rfl d845_l0_ok
private def d833_l0 : List DesubTree := d845 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_2338 A0 0 T 0 d833_l0 = true := checkDesubChildren_cons_of d845_ok d833_l1_ok
private def d833 : DesubTree := BS 0 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2338 A0 d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private theorem st_2338_ok : ∃ st mv, certSigmaS1Tbl.get 2338 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2338) (mv := MD d833) rfl (checkSigmaMove_desub_of rfl d833_ok)

private def st_2339 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d850_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d850_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 8 d850_tl = true := rfl
private def d851_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d851_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 7) 1 F 3 d851_tl = true := rfl
private def d852_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d852_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 8 d852_tl = true := rfl
private def d853_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d853_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 3 d853_tl = true := rfl
private def d854 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) d854 = true := rfl
private def d853_l2 : List DesubTree := d854 :: d853_tl
private theorem d853_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 2 d853_l2 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d855 : DesubTree := (DG 0 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 1) d855 = true := rfl
private def d853_l1 : List DesubTree := d855 :: d853_l2
private theorem d853_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 1 d853_l1 = true := checkDesubChildren_cons_of d855_ok d853_l2_ok
private def d856 : DesubTree := (DG 0 0)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 0) d856 = true := rfl
private def d853_l0 : List DesubTree := d856 :: d853_l1
private theorem d853_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 0 d853_l0 = true := checkDesubChildren_cons_of d856_ok d853_l1_ok
private def d853 : DesubTree := BP 0 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 7) d853 = true := checkDesubTree_branchP_of rfl d853_l0_ok
private def d852_l7 : List DesubTree := d853 :: d852_tl
private theorem d852_l7_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 7 d852_l7 = true := checkDesubChildren_cons_of d853_ok d852_tl_ok
private def d857 : DesubTree := (DG 5 0)
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 6) d857 = true := rfl
private def d852_l6 : List DesubTree := d857 :: d852_l7
private theorem d852_l6_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 6 d852_l6 = true := checkDesubChildren_cons_of d857_ok d852_l7_ok
private def d858 : DesubTree := (DG 5 0)
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 5) d858 = true := rfl
private def d852_l5 : List DesubTree := d858 :: d852_l6
private theorem d852_l5_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 5 d852_l5 = true := checkDesubChildren_cons_of d858_ok d852_l6_ok
private def d859_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d859_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 3 d859_tl = true := rfl
private def d860 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) d860 = true := rfl
private def d859_l2 : List DesubTree := d860 :: d859_tl
private theorem d859_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 2 d859_l2 = true := checkDesubChildren_cons_of d860_ok d859_tl_ok
private def d861 : DesubTree := (DG 0 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 1) d861 = true := rfl
private def d859_l1 : List DesubTree := d861 :: d859_l2
private theorem d859_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 1 d859_l1 = true := checkDesubChildren_cons_of d861_ok d859_l2_ok
private def d862 : DesubTree := (DG 0 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 0) d862 = true := rfl
private def d859_l0 : List DesubTree := d862 :: d859_l1
private theorem d859_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 0 d859_l0 = true := checkDesubChildren_cons_of d862_ok d859_l1_ok
private def d859 : DesubTree := BP 0 d859_l0
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 4) d859 = true := checkDesubTree_branchP_of rfl d859_l0_ok
private def d852_l4 : List DesubTree := d859 :: d852_l5
private theorem d852_l4_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 4 d852_l4 = true := checkDesubChildren_cons_of d859_ok d852_l5_ok
private def d863 : DesubTree := (DG 5 0)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 3) d863 = true := rfl
private def d852_l3 : List DesubTree := d863 :: d852_l4
private theorem d852_l3_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 3 d852_l3 = true := checkDesubChildren_cons_of d863_ok d852_l4_ok
private def d864 : DesubTree := (DG 5 0)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 2) d864 = true := rfl
private def d852_l2 : List DesubTree := d864 :: d852_l3
private theorem d852_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 2 d852_l2 = true := checkDesubChildren_cons_of d864_ok d852_l3_ok
private def d865 : DesubTree := (DG 5 0)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 1) d865 = true := rfl
private def d852_l1 : List DesubTree := d865 :: d852_l2
private theorem d852_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 1 d852_l1 = true := checkDesubChildren_cons_of d865_ok d852_l2_ok
private def d866 : DesubTree := (DG 5 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 7).setP 1 2).setS 2 0) d866 = true := rfl
private def d852_l0 : List DesubTree := d866 :: d852_l1
private theorem d852_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) 2 T 0 d852_l0 = true := checkDesubChildren_cons_of d866_ok d852_l1_ok
private def d852 : DesubTree := BS 2 d852_l0
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 2) d852 = true := checkDesubTree_branchS_of rfl d852_l0_ok
private def d851_l2 : List DesubTree := d852 :: d851_tl
private theorem d851_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 7) 1 F 2 d851_l2 = true := checkDesubChildren_cons_of d852_ok d851_tl_ok
private def d867 : DesubTree := (DG 1 1)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 1) d867 = true := rfl
private def d851_l1 : List DesubTree := d867 :: d851_l2
private theorem d851_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 7) 1 F 1 d851_l1 = true := checkDesubChildren_cons_of d867_ok d851_l2_ok
private def d868 : DesubTree := (DG 1 1)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 7).setP 1 0) d868 = true := rfl
private def d851_l0 : List DesubTree := d868 :: d851_l1
private theorem d851_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 7) 1 F 0 d851_l0 = true := checkDesubChildren_cons_of d868_ok d851_l1_ok
private def d851 : DesubTree := BP 1 d851_l0
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 7) d851 = true := checkDesubTree_branchP_of rfl d851_l0_ok
private def d850_l7 : List DesubTree := d851 :: d850_tl
private theorem d850_l7_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 7 d850_l7 = true := checkDesubChildren_cons_of d851_ok d850_tl_ok
private def d869 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 6) d869 = true := rfl
private def d850_l6 : List DesubTree := d869 :: d850_l7
private theorem d850_l6_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 6 d850_l6 = true := checkDesubChildren_cons_of d869_ok d850_l7_ok
private def d870 : DesubTree := (DL 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 5) d870 = true := rfl
private def d850_l5 : List DesubTree := d870 :: d850_l6
private theorem d850_l5_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 5 d850_l5 = true := checkDesubChildren_cons_of d870_ok d850_l6_ok
private def d871_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d871_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 4) 1 F 3 d871_tl = true := rfl
private def d872_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d872_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 8 d872_tl = true := rfl
private def d873_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d873_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 3 d873_tl = true := rfl
private def d874 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) d874 = true := rfl
private def d873_l2 : List DesubTree := d874 :: d873_tl
private theorem d873_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 2 d873_l2 = true := checkDesubChildren_cons_of d874_ok d873_tl_ok
private def d875 : DesubTree := (DG 0 0)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 1) d875 = true := rfl
private def d873_l1 : List DesubTree := d875 :: d873_l2
private theorem d873_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 1 d873_l1 = true := checkDesubChildren_cons_of d875_ok d873_l2_ok
private def d876 : DesubTree := (DG 0 0)
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 0) d876 = true := rfl
private def d873_l0 : List DesubTree := d876 :: d873_l1
private theorem d873_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 0 d873_l0 = true := checkDesubChildren_cons_of d876_ok d873_l1_ok
private def d873 : DesubTree := BP 0 d873_l0
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 7) d873 = true := checkDesubTree_branchP_of rfl d873_l0_ok
private def d872_l7 : List DesubTree := d873 :: d872_tl
private theorem d872_l7_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 7 d872_l7 = true := checkDesubChildren_cons_of d873_ok d872_tl_ok
private def d877 : DesubTree := (DG 5 0)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 6) d877 = true := rfl
private def d872_l6 : List DesubTree := d877 :: d872_l7
private theorem d872_l6_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 6 d872_l6 = true := checkDesubChildren_cons_of d877_ok d872_l7_ok
private def d878 : DesubTree := (DG 5 0)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 5) d878 = true := rfl
private def d872_l5 : List DesubTree := d878 :: d872_l6
private theorem d872_l5_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 5 d872_l5 = true := checkDesubChildren_cons_of d878_ok d872_l6_ok
private def d879_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 3 d879_tl = true := rfl
private def d880 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) d880 = true := rfl
private def d879_l2 : List DesubTree := d880 :: d879_tl
private theorem d879_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 2 d879_l2 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 0 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 1) d881 = true := rfl
private def d879_l1 : List DesubTree := d881 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 1 d879_l1 = true := checkDesubChildren_cons_of d881_ok d879_l2_ok
private def d882 : DesubTree := (DG 0 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2339 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 0) d882 = true := rfl
private def d879_l0 : List DesubTree := d882 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 0 d879_l0 = true := checkDesubChildren_cons_of d882_ok d879_l1_ok
private def d879 : DesubTree := BP 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 4) d879 = true := checkDesubTree_branchP_of rfl d879_l0_ok
private def d872_l4 : List DesubTree := d879 :: d872_l5
private theorem d872_l4_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 4 d872_l4 = true := checkDesubChildren_cons_of d879_ok d872_l5_ok
private def d883 : DesubTree := (DG 5 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 3) d883 = true := rfl
private def d872_l3 : List DesubTree := d883 :: d872_l4
private theorem d872_l3_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 3 d872_l3 = true := checkDesubChildren_cons_of d883_ok d872_l4_ok
private def d884 : DesubTree := (DG 5 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 2) d884 = true := rfl
private def d872_l2 : List DesubTree := d884 :: d872_l3
private theorem d872_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 2 d872_l2 = true := checkDesubChildren_cons_of d884_ok d872_l3_ok
private def d885 : DesubTree := (DG 5 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 1) d885 = true := rfl
private def d872_l1 : List DesubTree := d885 :: d872_l2
private theorem d872_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 1 d872_l1 = true := checkDesubChildren_cons_of d885_ok d872_l2_ok
private def d886 : DesubTree := (DG 5 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_2339 (((A0.setS 0 4).setP 1 2).setS 2 0) d886 = true := rfl
private def d872_l0 : List DesubTree := d886 :: d872_l1
private theorem d872_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) 2 T 0 d872_l0 = true := checkDesubChildren_cons_of d886_ok d872_l1_ok
private def d872 : DesubTree := BS 2 d872_l0
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 2) d872 = true := checkDesubTree_branchS_of rfl d872_l0_ok
private def d871_l2 : List DesubTree := d872 :: d871_tl
private theorem d871_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 4) 1 F 2 d871_l2 = true := checkDesubChildren_cons_of d872_ok d871_tl_ok
private def d887 : DesubTree := (DG 1 1)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 1) d887 = true := rfl
private def d871_l1 : List DesubTree := d887 :: d871_l2
private theorem d871_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 4) 1 F 1 d871_l1 = true := checkDesubChildren_cons_of d887_ok d871_l2_ok
private def d888 : DesubTree := (DG 1 1)
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 4).setP 1 0) d888 = true := rfl
private def d871_l0 : List DesubTree := d888 :: d871_l1
private theorem d871_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 4) 1 F 0 d871_l0 = true := checkDesubChildren_cons_of d888_ok d871_l1_ok
private def d871 : DesubTree := BP 1 d871_l0
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 4) d871 = true := checkDesubTree_branchP_of rfl d871_l0_ok
private def d850_l4 : List DesubTree := d871 :: d850_l5
private theorem d850_l4_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 4 d850_l4 = true := checkDesubChildren_cons_of d871_ok d850_l5_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 3) d889 = true := rfl
private def d850_l3 : List DesubTree := d889 :: d850_l4
private theorem d850_l3_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 3 d850_l3 = true := checkDesubChildren_cons_of d889_ok d850_l4_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 2) d890 = true := rfl
private def d850_l2 : List DesubTree := d890 :: d850_l3
private theorem d850_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 2 d850_l2 = true := checkDesubChildren_cons_of d890_ok d850_l3_ok
private def d891 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 1) d891 = true := rfl
private def d850_l1 : List DesubTree := d891 :: d850_l2
private theorem d850_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 1 d850_l1 = true := checkDesubChildren_cons_of d891_ok d850_l2_ok
private def d892_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d892_tl_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 0) 1 F 4 d892_tl = true := rfl
private def d893 : DesubTree := (DG 1 1)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 0).setP 1 3) d893 = true := rfl
private def d892_l3 : List DesubTree := d893 :: d892_tl
private theorem d892_l3_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 0) 1 F 3 d892_l3 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d894 : DesubTree := (DG 1 1)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 0).setP 1 2) d894 = true := rfl
private def d892_l2 : List DesubTree := d894 :: d892_l3
private theorem d892_l2_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 0) 1 F 2 d892_l2 = true := checkDesubChildren_cons_of d894_ok d892_l3_ok
private def d895 : DesubTree := (DG 1 1)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 0).setP 1 1) d895 = true := rfl
private def d892_l1 : List DesubTree := d895 :: d892_l2
private theorem d892_l1_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 0) 1 F 1 d892_l1 = true := checkDesubChildren_cons_of d895_ok d892_l2_ok
private def d896 : DesubTree := (DG 1 1)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_2339 ((A0.setS 0 0).setP 1 0) d896 = true := rfl
private def d892_l0 : List DesubTree := d896 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 (A0.setS 0 0) 1 F 0 d892_l0 = true := checkDesubChildren_cons_of d896_ok d892_l1_ok
private def d892 : DesubTree := BP 1 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_2339 (A0.setS 0 0) d892 = true := checkDesubTree_branchP_of rfl d892_l0_ok
private def d850_l0 : List DesubTree := d892 :: d850_l1
private theorem d850_l0_ok : checkDesubChildren certSigmaS1Tbl st_2339 A0 0 T 0 d850_l0 = true := checkDesubChildren_cons_of d892_ok d850_l1_ok
private def d850 : DesubTree := BS 0 d850_l0
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2339 A0 d850 = true := checkDesubTree_branchS_of rfl d850_l0_ok
private theorem st_2339_ok : ∃ st mv, certSigmaS1Tbl.get 2339 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2339) (mv := MD d850) rfl (checkSigmaMove_desub_of rfl d850_ok)

private def st_2340 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d897_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 8 d897_tl = true := rfl
private def d898_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d898_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 7) 1 F 3 d898_tl = true := rfl
private def d899_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 8 d899_tl = true := rfl
private def d900_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 3 d900_tl = true := rfl
private def d901 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 2) d901 = true := rfl
private def d900_l2 : List DesubTree := d901 :: d900_tl
private theorem d900_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 2 d900_l2 = true := checkDesubChildren_cons_of d901_ok d900_tl_ok
private def d902 : DesubTree := (DG 0 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 1) d902 = true := rfl
private def d900_l1 : List DesubTree := d902 :: d900_l2
private theorem d900_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 1 d900_l1 = true := checkDesubChildren_cons_of d902_ok d900_l2_ok
private def d903 : DesubTree := (DG 0 0)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 0 0) d903 = true := rfl
private def d900_l0 : List DesubTree := d903 :: d900_l1
private theorem d900_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 7) 0 F 0 d900_l0 = true := checkDesubChildren_cons_of d903_ok d900_l1_ok
private def d900 : DesubTree := BP 0 d900_l0
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 7) d900 = true := checkDesubTree_branchP_of rfl d900_l0_ok
private def d899_l7 : List DesubTree := d900 :: d899_tl
private theorem d899_l7_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 7 d899_l7 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d904 : DesubTree := (DG 5 0)
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 6) d904 = true := rfl
private def d899_l6 : List DesubTree := d904 :: d899_l7
private theorem d899_l6_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 6 d899_l6 = true := checkDesubChildren_cons_of d904_ok d899_l7_ok
private def d905 : DesubTree := (DG 5 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 5) d905 = true := rfl
private def d899_l5 : List DesubTree := d905 :: d899_l6
private theorem d899_l5_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 5 d899_l5 = true := checkDesubChildren_cons_of d905_ok d899_l6_ok
private def d906_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d906_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 3 d906_tl = true := rfl
private def d907 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 2) d907 = true := rfl
private def d906_l2 : List DesubTree := d907 :: d906_tl
private theorem d906_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 2 d906_l2 = true := checkDesubChildren_cons_of d907_ok d906_tl_ok
private def d908 : DesubTree := (DG 0 0)
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 1) d908 = true := rfl
private def d906_l1 : List DesubTree := d908 :: d906_l2
private theorem d906_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 1 d906_l1 = true := checkDesubChildren_cons_of d908_ok d906_l2_ok
private def d909 : DesubTree := (DG 0 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 0 0) d909 = true := rfl
private def d906_l0 : List DesubTree := d909 :: d906_l1
private theorem d906_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 4) 0 F 0 d906_l0 = true := checkDesubChildren_cons_of d909_ok d906_l1_ok
private def d906 : DesubTree := BP 0 d906_l0
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 4) d906 = true := checkDesubTree_branchP_of rfl d906_l0_ok
private def d899_l4 : List DesubTree := d906 :: d899_l5
private theorem d899_l4_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 4 d899_l4 = true := checkDesubChildren_cons_of d906_ok d899_l5_ok
private def d910 : DesubTree := (DG 5 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 3) d910 = true := rfl
private def d899_l3 : List DesubTree := d910 :: d899_l4
private theorem d899_l3_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 3 d899_l3 = true := checkDesubChildren_cons_of d910_ok d899_l4_ok
private def d911 : DesubTree := (DG 5 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 2) d911 = true := rfl
private def d899_l2 : List DesubTree := d911 :: d899_l3
private theorem d899_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 2 d899_l2 = true := checkDesubChildren_cons_of d911_ok d899_l3_ok
private def d912 : DesubTree := (DG 5 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 1) d912 = true := rfl
private def d899_l1 : List DesubTree := d912 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 1 d899_l1 = true := checkDesubChildren_cons_of d912_ok d899_l2_ok
private def d913 : DesubTree := (DG 5 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 7).setP 1 2).setS 2 0) d913 = true := rfl
private def d899_l0 : List DesubTree := d913 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) 2 T 0 d899_l0 = true := checkDesubChildren_cons_of d913_ok d899_l1_ok
private def d899 : DesubTree := BS 2 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 2) d899 = true := checkDesubTree_branchS_of rfl d899_l0_ok
private def d898_l2 : List DesubTree := d899 :: d898_tl
private theorem d898_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 7) 1 F 2 d898_l2 = true := checkDesubChildren_cons_of d899_ok d898_tl_ok
private def d914 : DesubTree := (DG 1 1)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 1) d914 = true := rfl
private def d898_l1 : List DesubTree := d914 :: d898_l2
private theorem d898_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 7) 1 F 1 d898_l1 = true := checkDesubChildren_cons_of d914_ok d898_l2_ok
private def d915 : DesubTree := (DG 1 1)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 7).setP 1 0) d915 = true := rfl
private def d898_l0 : List DesubTree := d915 :: d898_l1
private theorem d898_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 7) 1 F 0 d898_l0 = true := checkDesubChildren_cons_of d915_ok d898_l1_ok
private def d898 : DesubTree := BP 1 d898_l0
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 7) d898 = true := checkDesubTree_branchP_of rfl d898_l0_ok
private def d897_l7 : List DesubTree := d898 :: d897_tl
private theorem d897_l7_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 7 d897_l7 = true := checkDesubChildren_cons_of d898_ok d897_tl_ok
private def d916 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 6) d916 = true := rfl
private def d897_l6 : List DesubTree := d916 :: d897_l7
private theorem d897_l6_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 6 d897_l6 = true := checkDesubChildren_cons_of d916_ok d897_l7_ok
private def d917 : DesubTree := (DL 0)
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 5) d917 = true := rfl
private def d897_l5 : List DesubTree := d917 :: d897_l6
private theorem d897_l5_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 5 d897_l5 = true := checkDesubChildren_cons_of d917_ok d897_l6_ok
private def d918_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d918_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 4) 1 F 3 d918_tl = true := rfl
private def d919_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d919_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 8 d919_tl = true := rfl
private def d920_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d920_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 3 d920_tl = true := rfl
private def d921 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 2) d921 = true := rfl
private def d920_l2 : List DesubTree := d921 :: d920_tl
private theorem d920_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 2 d920_l2 = true := checkDesubChildren_cons_of d921_ok d920_tl_ok
private def d922 : DesubTree := (DG 0 0)
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 1) d922 = true := rfl
private def d920_l1 : List DesubTree := d922 :: d920_l2
private theorem d920_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 1 d920_l1 = true := checkDesubChildren_cons_of d922_ok d920_l2_ok
private def d923 : DesubTree := (DG 0 0)
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 0 0) d923 = true := rfl
private def d920_l0 : List DesubTree := d923 :: d920_l1
private theorem d920_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 7) 0 F 0 d920_l0 = true := checkDesubChildren_cons_of d923_ok d920_l1_ok
private def d920 : DesubTree := BP 0 d920_l0
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 7) d920 = true := checkDesubTree_branchP_of rfl d920_l0_ok
private def d919_l7 : List DesubTree := d920 :: d919_tl
private theorem d919_l7_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 7 d919_l7 = true := checkDesubChildren_cons_of d920_ok d919_tl_ok
private def d924 : DesubTree := (DG 5 0)
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 6) d924 = true := rfl
private def d919_l6 : List DesubTree := d924 :: d919_l7
private theorem d919_l6_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 6 d919_l6 = true := checkDesubChildren_cons_of d924_ok d919_l7_ok
private def d925 : DesubTree := (DG 5 0)
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 5) d925 = true := rfl
private def d919_l5 : List DesubTree := d925 :: d919_l6
private theorem d919_l5_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 5 d919_l5 = true := checkDesubChildren_cons_of d925_ok d919_l6_ok
private def d926_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d926_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 3 d926_tl = true := rfl
private def d927 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 2) d927 = true := rfl
private def d926_l2 : List DesubTree := d927 :: d926_tl
private theorem d926_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 2 d926_l2 = true := checkDesubChildren_cons_of d927_ok d926_tl_ok
private def d928 : DesubTree := (DG 0 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 1) d928 = true := rfl
private def d926_l1 : List DesubTree := d928 :: d926_l2
private theorem d926_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 1 d926_l1 = true := checkDesubChildren_cons_of d928_ok d926_l2_ok
private def d929 : DesubTree := (DG 0 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_2340 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 0 0) d929 = true := rfl
private def d926_l0 : List DesubTree := d929 :: d926_l1
private theorem d926_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 4) 0 F 0 d926_l0 = true := checkDesubChildren_cons_of d929_ok d926_l1_ok
private def d926 : DesubTree := BP 0 d926_l0
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 4) d926 = true := checkDesubTree_branchP_of rfl d926_l0_ok
private def d919_l4 : List DesubTree := d926 :: d919_l5
private theorem d919_l4_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 4 d919_l4 = true := checkDesubChildren_cons_of d926_ok d919_l5_ok
private def d930 : DesubTree := (DG 5 0)
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 3) d930 = true := rfl
private def d919_l3 : List DesubTree := d930 :: d919_l4
private theorem d919_l3_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 3 d919_l3 = true := checkDesubChildren_cons_of d930_ok d919_l4_ok
private def d931 : DesubTree := (DG 5 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 2) d931 = true := rfl
private def d919_l2 : List DesubTree := d931 :: d919_l3
private theorem d919_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 2 d919_l2 = true := checkDesubChildren_cons_of d931_ok d919_l3_ok
private def d932 : DesubTree := (DG 5 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 1) d932 = true := rfl
private def d919_l1 : List DesubTree := d932 :: d919_l2
private theorem d919_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 1 d919_l1 = true := checkDesubChildren_cons_of d932_ok d919_l2_ok
private def d933 : DesubTree := (DG 5 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_2340 (((A0.setS 0 4).setP 1 2).setS 2 0) d933 = true := rfl
private def d919_l0 : List DesubTree := d933 :: d919_l1
private theorem d919_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) 2 T 0 d919_l0 = true := checkDesubChildren_cons_of d933_ok d919_l1_ok
private def d919 : DesubTree := BS 2 d919_l0
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 2) d919 = true := checkDesubTree_branchS_of rfl d919_l0_ok
private def d918_l2 : List DesubTree := d919 :: d918_tl
private theorem d918_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 4) 1 F 2 d918_l2 = true := checkDesubChildren_cons_of d919_ok d918_tl_ok
private def d934 : DesubTree := (DG 1 1)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 1) d934 = true := rfl
private def d918_l1 : List DesubTree := d934 :: d918_l2
private theorem d918_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 4) 1 F 1 d918_l1 = true := checkDesubChildren_cons_of d934_ok d918_l2_ok
private def d935 : DesubTree := (DG 1 1)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 4).setP 1 0) d935 = true := rfl
private def d918_l0 : List DesubTree := d935 :: d918_l1
private theorem d918_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 4) 1 F 0 d918_l0 = true := checkDesubChildren_cons_of d935_ok d918_l1_ok
private def d918 : DesubTree := BP 1 d918_l0
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 4) d918 = true := checkDesubTree_branchP_of rfl d918_l0_ok
private def d897_l4 : List DesubTree := d918 :: d897_l5
private theorem d897_l4_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 4 d897_l4 = true := checkDesubChildren_cons_of d918_ok d897_l5_ok
private def d936 : DesubTree := (DL 0)
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 3) d936 = true := rfl
private def d897_l3 : List DesubTree := d936 :: d897_l4
private theorem d897_l3_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 3 d897_l3 = true := checkDesubChildren_cons_of d936_ok d897_l4_ok
private def d937 : DesubTree := (DL 0)
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 2) d937 = true := rfl
private def d897_l2 : List DesubTree := d937 :: d897_l3
private theorem d897_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 2 d897_l2 = true := checkDesubChildren_cons_of d937_ok d897_l3_ok
private def d938 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 1) d938 = true := rfl
private def d897_l1 : List DesubTree := d938 :: d897_l2
private theorem d897_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 1 d897_l1 = true := checkDesubChildren_cons_of d938_ok d897_l2_ok
private def d939_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d939_tl_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 0) 1 F 4 d939_tl = true := rfl
private def d940 : DesubTree := (DG 1 1)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 0).setP 1 3) d940 = true := rfl
private def d939_l3 : List DesubTree := d940 :: d939_tl
private theorem d939_l3_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 0) 1 F 3 d939_l3 = true := checkDesubChildren_cons_of d940_ok d939_tl_ok
private def d941 : DesubTree := (DG 1 1)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 0).setP 1 2) d941 = true := rfl
private def d939_l2 : List DesubTree := d941 :: d939_l3
private theorem d939_l2_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 0) 1 F 2 d939_l2 = true := checkDesubChildren_cons_of d941_ok d939_l3_ok
private def d942 : DesubTree := (DG 1 1)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 0).setP 1 1) d942 = true := rfl
private def d939_l1 : List DesubTree := d942 :: d939_l2
private theorem d939_l1_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 0) 1 F 1 d939_l1 = true := checkDesubChildren_cons_of d942_ok d939_l2_ok
private def d943 : DesubTree := (DG 1 1)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl st_2340 ((A0.setS 0 0).setP 1 0) d943 = true := rfl
private def d939_l0 : List DesubTree := d943 :: d939_l1
private theorem d939_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 (A0.setS 0 0) 1 F 0 d939_l0 = true := checkDesubChildren_cons_of d943_ok d939_l1_ok
private def d939 : DesubTree := BP 1 d939_l0
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_2340 (A0.setS 0 0) d939 = true := checkDesubTree_branchP_of rfl d939_l0_ok
private def d897_l0 : List DesubTree := d939 :: d897_l1
private theorem d897_l0_ok : checkDesubChildren certSigmaS1Tbl st_2340 A0 0 T 0 d897_l0 = true := checkDesubChildren_cons_of d939_ok d897_l1_ok
private def d897 : DesubTree := BS 0 d897_l0
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_2340 A0 d897 = true := checkDesubTree_branchS_of rfl d897_l0_ok
private theorem st_2340_ok : ∃ st mv, certSigmaS1Tbl.get 2340 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2340) (mv := MD d897) rfl (checkSigmaMove_desub_of rfl d897_ok)

theorem sigmaS1P33_ok :
    ∀ i, 2287 ≤ i → i < 2341 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2314
  · 
    by_cases h1 : i < 2300
    · 
      by_cases h2 : i < 2293
      · 
        by_cases h3 : i < 2290
        · 
          by_cases h4 : i < 2288
          · exact (by omega : 2287 = i) ▸ st_2287_ok
          · 
            by_cases h5 : i < 2289
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2289; omega)
            · exact (by omega : 2289 = i) ▸ st_2289_ok
        · 
          by_cases h6 : i < 2291
          · exact (by omega : 2290 = i) ▸ st_2290_ok
          · 
            by_cases h7 : i < 2292
            · exact (by omega : 2291 = i) ▸ st_2291_ok
            · exact (by omega : 2292 = i) ▸ st_2292_ok
      · 
        by_cases h8 : i < 2296
        · 
          by_cases h9 : i < 2294
          · exact (by omega : 2293 = i) ▸ st_2293_ok
          · 
            by_cases h10 : i < 2295
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2295; omega)
            · exact (by omega : 2295 = i) ▸ st_2295_ok
        · 
          by_cases h11 : i < 2298
          · 
            by_cases h12 : i < 2297
            · exact (by omega : 2296 = i) ▸ st_2296_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2298; omega)
          · 
            by_cases h13 : i < 2299
            · exact (by omega : 2298 = i) ▸ st_2298_ok
            · exact (by omega : 2299 = i) ▸ st_2299_ok
    · 
      by_cases h14 : i < 2307
      · 
        by_cases h15 : i < 2303
        · 
          by_cases h16 : i < 2301
          · exact (by omega : 2300 = i) ▸ st_2300_ok
          · 
            by_cases h17 : i < 2302
            · exact (by omega : 2301 = i) ▸ st_2301_ok
            · exact (by omega : 2302 = i) ▸ st_2302_ok
        · 
          by_cases h18 : i < 2305
          · 
            by_cases h19 : i < 2304
            · exact (by omega : 2303 = i) ▸ st_2303_ok
            · exact (by omega : 2304 = i) ▸ st_2304_ok
          · 
            by_cases h20 : i < 2306
            · exact (by omega : 2305 = i) ▸ st_2305_ok
            · exact (by omega : 2306 = i) ▸ st_2306_ok
      · 
        by_cases h21 : i < 2310
        · 
          by_cases h22 : i < 2308
          · exact (by omega : 2307 = i) ▸ st_2307_ok
          · 
            by_cases h23 : i < 2309
            · exact (by omega : 2308 = i) ▸ st_2308_ok
            · exact (by omega : 2309 = i) ▸ st_2309_ok
        · 
          by_cases h24 : i < 2312
          · 
            by_cases h25 : i < 2311
            · exact (by omega : 2310 = i) ▸ st_2310_ok
            · exact (by omega : 2311 = i) ▸ st_2311_ok
          · 
            by_cases h26 : i < 2313
            · exact (by omega : 2312 = i) ▸ st_2312_ok
            · exact (by omega : 2313 = i) ▸ st_2313_ok
  · 
    by_cases h27 : i < 2327
    · 
      by_cases h28 : i < 2320
      · 
        by_cases h29 : i < 2317
        · 
          by_cases h30 : i < 2315
          · exact (by omega : 2314 = i) ▸ st_2314_ok
          · 
            by_cases h31 : i < 2316
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2316; omega)
            · exact (by omega : 2316 = i) ▸ st_2316_ok
        · 
          by_cases h32 : i < 2318
          · exact (by omega : 2317 = i) ▸ st_2317_ok
          · 
            by_cases h33 : i < 2319
            · exact (by omega : 2318 = i) ▸ st_2318_ok
            · exact (by omega : 2319 = i) ▸ st_2319_ok
      · 
        by_cases h34 : i < 2323
        · 
          by_cases h35 : i < 2321
          · exact (by omega : 2320 = i) ▸ st_2320_ok
          · 
            by_cases h36 : i < 2322
            · exact (by omega : 2321 = i) ▸ st_2321_ok
            · exact (by omega : 2322 = i) ▸ st_2322_ok
        · 
          by_cases h37 : i < 2325
          · 
            by_cases h38 : i < 2324
            · exact (by omega : 2323 = i) ▸ st_2323_ok
            · exact (by omega : 2324 = i) ▸ st_2324_ok
          · 
            by_cases h39 : i < 2326
            · exact (by omega : 2325 = i) ▸ st_2325_ok
            · exact (by omega : 2326 = i) ▸ st_2326_ok
    · 
      by_cases h40 : i < 2334
      · 
        by_cases h41 : i < 2330
        · 
          by_cases h42 : i < 2328
          · exact (by omega : 2327 = i) ▸ st_2327_ok
          · 
            by_cases h43 : i < 2329
            · exact (by omega : 2328 = i) ▸ st_2328_ok
            · exact (by omega : 2329 = i) ▸ st_2329_ok
        · 
          by_cases h44 : i < 2332
          · 
            by_cases h45 : i < 2331
            · exact (by omega : 2330 = i) ▸ st_2330_ok
            · exact (by omega : 2331 = i) ▸ st_2331_ok
          · 
            by_cases h46 : i < 2333
            · exact (by omega : 2332 = i) ▸ st_2332_ok
            · exact (by omega : 2333 = i) ▸ st_2333_ok
      · 
        by_cases h47 : i < 2337
        · 
          by_cases h48 : i < 2335
          · exact (by omega : 2334 = i) ▸ st_2334_ok
          · 
            by_cases h49 : i < 2336
            · exact (by omega : 2335 = i) ▸ st_2335_ok
            · exact (by omega : 2336 = i) ▸ st_2336_ok
        · 
          by_cases h50 : i < 2339
          · 
            by_cases h51 : i < 2338
            · exact (by omega : 2337 = i) ▸ st_2337_ok
            · exact (by omega : 2338 = i) ▸ st_2338_ok
          · 
            by_cases h52 : i < 2340
            · exact (by omega : 2339 = i) ▸ st_2339_ok
            · exact (by omega : 2340 = i) ▸ st_2340_ok

end SigmaS1P33

end XYXAvoid
