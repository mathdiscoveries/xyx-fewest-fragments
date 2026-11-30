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
# Pure-Kernel `W_sigma` Verification Part 34 for `S1` (states 2341..2415)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P34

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

private def st_2341 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d0_tl : List DesubTree := [(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 7 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 5 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 4) 2 T 0 d2_tl = true := rfl
private def d2 : DesubTree := BS 2 d2_tl
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 4) d2 = true := checkDesubTree_branchS_of rfl d2_tl_ok
private def d1_l4 : List DesubTree := d2 :: d1_tl
private theorem d1_l4_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 4 d1_l4 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 1 1)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 3) d3 = true := rfl
private def d1_l3 : List DesubTree := d3 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 3 d1_l3 = true := checkDesubChildren_cons_of d3_ok d1_l4_ok
private def d4 : DesubTree := (DG 1 1)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 2) d4 = true := rfl
private def d1_l2 : List DesubTree := d4 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 2 d1_l2 = true := checkDesubChildren_cons_of d4_ok d1_l3_ok
private def d5 : DesubTree := (DG 1 1)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 1) d5 = true := rfl
private def d1_l1 : List DesubTree := d5 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 1 d1_l1 = true := checkDesubChildren_cons_of d5_ok d1_l2_ok
private def d6 : DesubTree := (DG 1 1)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 6).setP 1 0) d6 = true := rfl
private def d1_l0 : List DesubTree := d6 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 6) 1 F 0 d1_l0 = true := checkDesubChildren_cons_of d6_ok d1_l1_ok
private def d1 : DesubTree := BP 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 6) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 5) d7 = true := rfl
private def d0_l5 : List DesubTree := d7 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d7_ok d0_l6_ok
private def d8 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 4) d8 = true := rfl
private def d0_l4 : List DesubTree := d8 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d8_ok d0_l5_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 3) d9 = true := rfl
private def d0_l3 : List DesubTree := d9 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d9_ok d0_l4_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 2) d10 = true := rfl
private def d0_l2 : List DesubTree := d10 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d10_ok d0_l3_ok
private def d11 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 5 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 1) d11 = true := rfl
private def d0_l1 : List DesubTree := d11 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d11_ok d0_l2_ok
private def d12_tl : List DesubTree := [(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]
private theorem d12_tl_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 0) 1 F 4 d12_tl = true := rfl
private def d13 : DesubTree := (DG 1 1)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 0).setP 1 3) d13 = true := rfl
private def d12_l3 : List DesubTree := d13 :: d12_tl
private theorem d12_l3_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 0) 1 F 3 d12_l3 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d14 : DesubTree := (DG 1 1)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 0).setP 1 2) d14 = true := rfl
private def d12_l2 : List DesubTree := d14 :: d12_l3
private theorem d12_l2_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 0) 1 F 2 d12_l2 = true := checkDesubChildren_cons_of d14_ok d12_l3_ok
private def d15 : DesubTree := (DG 1 1)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 0).setP 1 1) d15 = true := rfl
private def d12_l1 : List DesubTree := d15 :: d12_l2
private theorem d12_l1_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 0) 1 F 1 d12_l1 = true := checkDesubChildren_cons_of d15_ok d12_l2_ok
private def d16 : DesubTree := (DG 1 1)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2341 ((A0.setS 0 0).setP 1 0) d16 = true := rfl
private def d12_l0 : List DesubTree := d16 :: d12_l1
private theorem d12_l0_ok : checkDesubChildren certSigmaS1Tbl st_2341 (A0.setS 0 0) 1 F 0 d12_l0 = true := checkDesubChildren_cons_of d16_ok d12_l1_ok
private def d12 : DesubTree := BP 1 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2341 (A0.setS 0 0) d12 = true := checkDesubTree_branchP_of rfl d12_l0_ok
private def d0_l0 : List DesubTree := d12 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_2341 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d12_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2341 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_2341_ok : ∃ st mv, certSigmaS1Tbl.get 2341 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2341) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_2342 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T])] 7)
private def d17_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d17_tl_ok : checkDesubChildren certSigmaS1Tbl st_2342 A0 0 T 2 d17_tl = true := rfl
private def d18_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS1Tbl st_2342 (A0.setS 0 1) 1 F 4 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl st_2342 ((A0.setS 0 1).setP 1 3) 1 T 0 d19_tl = true := rfl
private def d19 : DesubTree := BS 1 d19_tl
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2342 ((A0.setS 0 1).setP 1 3) d19 = true := checkDesubTree_branchS_of rfl d19_tl_ok
private def d18_l3 : List DesubTree := d19 :: d18_tl
private theorem d18_l3_ok : checkDesubChildren certSigmaS1Tbl st_2342 (A0.setS 0 1) 1 F 3 d18_l3 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d20 : DesubTree := (DG 2 1)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2342 ((A0.setS 0 1).setP 1 2) d20 = true := rfl
private def d18_l2 : List DesubTree := d20 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS1Tbl st_2342 (A0.setS 0 1) 1 F 2 d18_l2 = true := checkDesubChildren_cons_of d20_ok d18_l3_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2342 ((A0.setS 0 1).setP 1 1) d21 = true := rfl
private def d18_l1 : List DesubTree := d21 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS1Tbl st_2342 (A0.setS 0 1) 1 F 1 d18_l1 = true := checkDesubChildren_cons_of d21_ok d18_l2_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2342 ((A0.setS 0 1).setP 1 0) d22 = true := rfl
private def d18_l0 : List DesubTree := d22 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS1Tbl st_2342 (A0.setS 0 1) 1 F 0 d18_l0 = true := checkDesubChildren_cons_of d22_ok d18_l1_ok
private def d18 : DesubTree := BP 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2342 (A0.setS 0 1) d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def d17_l1 : List DesubTree := d18 :: d17_tl
private theorem d17_l1_ok : checkDesubChildren certSigmaS1Tbl st_2342 A0 0 T 1 d17_l1 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d23 : DesubTree := (DL 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2342 (A0.setS 0 0) d23 = true := rfl
private def d17_l0 : List DesubTree := d23 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS1Tbl st_2342 A0 0 T 0 d17_l0 = true := checkDesubChildren_cons_of d23_ok d17_l1_ok
private def d17 : DesubTree := BS 0 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2342 A0 d17 = true := checkDesubTree_branchS_of rfl d17_l0_ok
private theorem st_2342_ok : ∃ st mv, certSigmaS1Tbl.get 2342 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2342) (mv := MD d17) rfl (checkSigmaMove_desub_of rfl d17_ok)

private def st_2343 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 7)
private def d24_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d24_tl_ok : checkDesubChildren certSigmaS1Tbl st_2343 A0 0 T 2 d24_tl = true := rfl
private def d25_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d25_tl_ok : checkDesubChildren certSigmaS1Tbl st_2343 (A0.setS 0 1) 1 F 4 d25_tl = true := rfl
private def d26_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS1Tbl st_2343 ((A0.setS 0 1).setP 1 3) 1 T 0 d26_tl = true := rfl
private def d26 : DesubTree := BS 1 d26_tl
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2343 ((A0.setS 0 1).setP 1 3) d26 = true := checkDesubTree_branchS_of rfl d26_tl_ok
private def d25_l3 : List DesubTree := d26 :: d25_tl
private theorem d25_l3_ok : checkDesubChildren certSigmaS1Tbl st_2343 (A0.setS 0 1) 1 F 3 d25_l3 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d27 : DesubTree := (DG 2 1)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2343 ((A0.setS 0 1).setP 1 2) d27 = true := rfl
private def d25_l2 : List DesubTree := d27 :: d25_l3
private theorem d25_l2_ok : checkDesubChildren certSigmaS1Tbl st_2343 (A0.setS 0 1) 1 F 2 d25_l2 = true := checkDesubChildren_cons_of d27_ok d25_l3_ok
private def d28 : DesubTree := (DG 2 1)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2343 ((A0.setS 0 1).setP 1 1) d28 = true := rfl
private def d25_l1 : List DesubTree := d28 :: d25_l2
private theorem d25_l1_ok : checkDesubChildren certSigmaS1Tbl st_2343 (A0.setS 0 1) 1 F 1 d25_l1 = true := checkDesubChildren_cons_of d28_ok d25_l2_ok
private def d29 : DesubTree := (DG 2 1)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2343 ((A0.setS 0 1).setP 1 0) d29 = true := rfl
private def d25_l0 : List DesubTree := d29 :: d25_l1
private theorem d25_l0_ok : checkDesubChildren certSigmaS1Tbl st_2343 (A0.setS 0 1) 1 F 0 d25_l0 = true := checkDesubChildren_cons_of d29_ok d25_l1_ok
private def d25 : DesubTree := BP 1 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2343 (A0.setS 0 1) d25 = true := checkDesubTree_branchP_of rfl d25_l0_ok
private def d24_l1 : List DesubTree := d25 :: d24_tl
private theorem d24_l1_ok : checkDesubChildren certSigmaS1Tbl st_2343 A0 0 T 1 d24_l1 = true := checkDesubChildren_cons_of d25_ok d24_tl_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2343 (A0.setS 0 0) d30 = true := rfl
private def d24_l0 : List DesubTree := d30 :: d24_l1
private theorem d24_l0_ok : checkDesubChildren certSigmaS1Tbl st_2343 A0 0 T 0 d24_l0 = true := checkDesubChildren_cons_of d30_ok d24_l1_ok
private def d24 : DesubTree := BS 0 d24_l0
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2343 A0 d24 = true := checkDesubTree_branchS_of rfl d24_l0_ok
private theorem st_2343_ok : ∃ st mv, certSigmaS1Tbl.get 2343 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2343) (mv := MD d24) rfl (checkSigmaMove_desub_of rfl d24_ok)

private def st_2344 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d31_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1166 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS1Tbl st_2344 A0 0 T 0 d31_tl = true := rfl
private def d31 : DesubTree := BS 0 d31_tl
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2344 A0 d31 = true := checkDesubTree_branchS_of rfl d31_tl_ok
private theorem st_2344_ok : ∃ st mv, certSigmaS1Tbl.get 2344 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2344) (mv := MD d31) rfl (checkSigmaMove_desub_of rfl d31_ok)

private def st_2345 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T])] 7)
private def d32_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d32_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 A0 0 T 1 d32_tl = true := rfl
private def d33_tl : List DesubTree := []
private theorem d33_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 9 d33_tl = true := rfl
private def d34_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 8) 1 T 1 d34_tl = true := rfl
private def d35_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 673 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d35_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d35_tl = true := rfl
private def d36 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d36 = true := rfl
private def d35_l5 : List DesubTree := d36 :: d35_tl
private theorem d35_l5_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d35_l5 = true := checkDesubChildren_cons_of d36_ok d35_tl_ok
private def d37 : DesubTree := (DR 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d37 = true := rfl
private def d35_l4 : List DesubTree := d37 :: d35_l5
private theorem d35_l4_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d35_l4 = true := checkDesubChildren_cons_of d37_ok d35_l5_ok
private def d38 : DesubTree := (DR 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d38 = true := rfl
private def d35_l3 : List DesubTree := d38 :: d35_l4
private theorem d35_l3_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d35_l3 = true := checkDesubChildren_cons_of d38_ok d35_l4_ok
private def d39 : DesubTree := (DR 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d39 = true := rfl
private def d35_l2 : List DesubTree := d39 :: d35_l3
private theorem d35_l2_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d35_l2 = true := checkDesubChildren_cons_of d39_ok d35_l3_ok
private def d40 : DesubTree := (DR 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d40 = true := rfl
private def d35_l1 : List DesubTree := d40 :: d35_l2
private theorem d35_l1_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d35_l1 = true := checkDesubChildren_cons_of d40_ok d35_l2_ok
private def d41 : DesubTree := (DR 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d41 = true := rfl
private def d35_l0 : List DesubTree := d41 :: d35_l1
private theorem d35_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d35_l0 = true := checkDesubChildren_cons_of d41_ok d35_l1_ok
private def d35 : DesubTree := BP 0 d35_l0
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 8).setS 1 0) d35 = true := checkDesubTree_branchP_of rfl d35_l0_ok
private def d34_l0 : List DesubTree := d35 :: d34_tl
private theorem d34_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 8) 1 T 0 d34_l0 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d34 : DesubTree := BS 1 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 8) d34 = true := checkDesubTree_branchS_of rfl d34_l0_ok
private def d33_l8 : List DesubTree := d34 :: d33_tl
private theorem d33_l8_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 8 d33_l8 = true := checkDesubChildren_cons_of d34_ok d33_tl_ok
private def d42 : DesubTree := (DG 2 1)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 7) d42 = true := rfl
private def d33_l7 : List DesubTree := d42 :: d33_l8
private theorem d33_l7_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 7 d33_l7 = true := checkDesubChildren_cons_of d42_ok d33_l8_ok
private def d43 : DesubTree := (DG 2 1)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 6) d43 = true := rfl
private def d33_l6 : List DesubTree := d43 :: d33_l7
private theorem d33_l6_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 6 d33_l6 = true := checkDesubChildren_cons_of d43_ok d33_l7_ok
private def d44_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d44_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 5) 1 T 1 d44_tl = true := rfl
private def d45_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 672 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d45_tl_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d45_tl = true := rfl
private def d46 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 670 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d46 = true := rfl
private def d45_l5 : List DesubTree := d46 :: d45_tl
private theorem d45_l5_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d45_l5 = true := checkDesubChildren_cons_of d46_ok d45_tl_ok
private def d47 : DesubTree := (DR 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d47 = true := rfl
private def d45_l4 : List DesubTree := d47 :: d45_l5
private theorem d45_l4_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d45_l4 = true := checkDesubChildren_cons_of d47_ok d45_l5_ok
private def d48 : DesubTree := (DR 0)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d48 = true := rfl
private def d45_l3 : List DesubTree := d48 :: d45_l4
private theorem d45_l3_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d45_l3 = true := checkDesubChildren_cons_of d48_ok d45_l4_ok
private def d49 : DesubTree := (DR 0)
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d49 = true := rfl
private def d45_l2 : List DesubTree := d49 :: d45_l3
private theorem d45_l2_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d45_l2 = true := checkDesubChildren_cons_of d49_ok d45_l3_ok
private def d50 : DesubTree := (DR 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d50 = true := rfl
private def d45_l1 : List DesubTree := d50 :: d45_l2
private theorem d45_l1_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d45_l1 = true := checkDesubChildren_cons_of d50_ok d45_l2_ok
private def d51 : DesubTree := (DR 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2345 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d51 = true := rfl
private def d45_l0 : List DesubTree := d51 :: d45_l1
private theorem d45_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d45_l0 = true := checkDesubChildren_cons_of d51_ok d45_l1_ok
private def d45 : DesubTree := BP 0 d45_l0
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2345 (((A0.setS 0 0).setP 1 5).setS 1 0) d45 = true := checkDesubTree_branchP_of rfl d45_l0_ok
private def d44_l0 : List DesubTree := d45 :: d44_tl
private theorem d44_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 5) 1 T 0 d44_l0 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d44 : DesubTree := BS 1 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 5) d44 = true := checkDesubTree_branchS_of rfl d44_l0_ok
private def d33_l5 : List DesubTree := d44 :: d33_l6
private theorem d33_l5_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 5 d33_l5 = true := checkDesubChildren_cons_of d44_ok d33_l6_ok
private def d52 : DesubTree := (DG 2 1)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 4) d52 = true := rfl
private def d33_l4 : List DesubTree := d52 :: d33_l5
private theorem d33_l4_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 4 d33_l4 = true := checkDesubChildren_cons_of d52_ok d33_l5_ok
private def d53 : DesubTree := (DG 2 1)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 3) d53 = true := rfl
private def d33_l3 : List DesubTree := d53 :: d33_l4
private theorem d33_l3_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 3 d33_l3 = true := checkDesubChildren_cons_of d53_ok d33_l4_ok
private def d54 : DesubTree := (DG 2 1)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 2) d54 = true := rfl
private def d33_l2 : List DesubTree := d54 :: d33_l3
private theorem d33_l2_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 2 d33_l2 = true := checkDesubChildren_cons_of d54_ok d33_l3_ok
private def d55 : DesubTree := (DG 2 1)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 1) d55 = true := rfl
private def d33_l1 : List DesubTree := d55 :: d33_l2
private theorem d33_l1_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 1 d33_l1 = true := checkDesubChildren_cons_of d55_ok d33_l2_ok
private def d56 : DesubTree := (DG 2 1)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2345 ((A0.setS 0 0).setP 1 0) d56 = true := rfl
private def d33_l0 : List DesubTree := d56 :: d33_l1
private theorem d33_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 (A0.setS 0 0) 1 F 0 d33_l0 = true := checkDesubChildren_cons_of d56_ok d33_l1_ok
private def d33 : DesubTree := BP 1 d33_l0
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2345 (A0.setS 0 0) d33 = true := checkDesubTree_branchP_of rfl d33_l0_ok
private def d32_l0 : List DesubTree := d33 :: d32_tl
private theorem d32_l0_ok : checkDesubChildren certSigmaS1Tbl st_2345 A0 0 T 0 d32_l0 = true := checkDesubChildren_cons_of d33_ok d32_tl_ok
private def d32 : DesubTree := BS 0 d32_l0
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2345 A0 d32 = true := checkDesubTree_branchS_of rfl d32_l0_ok
private theorem st_2345_ok : ∃ st mv, certSigmaS1Tbl.get 2345 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2345) (mv := MD d32) rfl (checkSigmaMove_desub_of rfl d32_ok)

private def st_2346 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d57_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d57_tl_ok : checkDesubChildren certSigmaS1Tbl st_2346 A0 0 T 1 d57_tl = true := rfl
private def d58_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2721 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2722 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d58_tl_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 6 d58_tl = true := rfl
private def d59 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2721 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 5) d59 = true := rfl
private def d58_l5 : List DesubTree := d59 :: d58_tl
private theorem d58_l5_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 5 d58_l5 = true := checkDesubChildren_cons_of d59_ok d58_tl_ok
private def d60 : DesubTree := (DR 0)
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 4) d60 = true := rfl
private def d58_l4 : List DesubTree := d60 :: d58_l5
private theorem d58_l4_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 4 d58_l4 = true := checkDesubChildren_cons_of d60_ok d58_l5_ok
private def d61 : DesubTree := (DR 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 3) d61 = true := rfl
private def d58_l3 : List DesubTree := d61 :: d58_l4
private theorem d58_l3_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 3 d58_l3 = true := checkDesubChildren_cons_of d61_ok d58_l4_ok
private def d62 : DesubTree := (DR 0)
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 2) d62 = true := rfl
private def d58_l2 : List DesubTree := d62 :: d58_l3
private theorem d58_l2_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 2 d58_l2 = true := checkDesubChildren_cons_of d62_ok d58_l3_ok
private def d63 : DesubTree := (DR 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 1) d63 = true := rfl
private def d58_l1 : List DesubTree := d63 :: d58_l2
private theorem d58_l1_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 1 d58_l1 = true := checkDesubChildren_cons_of d63_ok d58_l2_ok
private def d64 : DesubTree := (DR 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2346 ((A0.setS 0 0).setP 0 0) d64 = true := rfl
private def d58_l0 : List DesubTree := d64 :: d58_l1
private theorem d58_l0_ok : checkDesubChildren certSigmaS1Tbl st_2346 (A0.setS 0 0) 0 F 0 d58_l0 = true := checkDesubChildren_cons_of d64_ok d58_l1_ok
private def d58 : DesubTree := BP 0 d58_l0
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2346 (A0.setS 0 0) d58 = true := checkDesubTree_branchP_of rfl d58_l0_ok
private def d57_l0 : List DesubTree := d58 :: d57_tl
private theorem d57_l0_ok : checkDesubChildren certSigmaS1Tbl st_2346 A0 0 T 0 d57_l0 = true := checkDesubChildren_cons_of d58_ok d57_tl_ok
private def d57 : DesubTree := BS 0 d57_l0
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2346 A0 d57 = true := checkDesubTree_branchS_of rfl d57_l0_ok
private theorem st_2346_ok : ∃ st mv, certSigmaS1Tbl.get 2346 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2346) (mv := MD d57) rfl (checkSigmaMove_desub_of rfl d57_ok)

private def st_2347 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d65_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d65_tl_ok : checkDesubChildren certSigmaS1Tbl st_2347 A0 0 T 1 d65_tl = true := rfl
private def d66_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 676 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 677 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d66_tl_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 6 d66_tl = true := rfl
private def d67 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 676 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 5) d67 = true := rfl
private def d66_l5 : List DesubTree := d67 :: d66_tl
private theorem d66_l5_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 5 d66_l5 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d68 : DesubTree := (DR 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 4) d68 = true := rfl
private def d66_l4 : List DesubTree := d68 :: d66_l5
private theorem d66_l4_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 4 d66_l4 = true := checkDesubChildren_cons_of d68_ok d66_l5_ok
private def d69 : DesubTree := (DR 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 3) d69 = true := rfl
private def d66_l3 : List DesubTree := d69 :: d66_l4
private theorem d66_l3_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 3 d66_l3 = true := checkDesubChildren_cons_of d69_ok d66_l4_ok
private def d70 : DesubTree := (DR 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 2) d70 = true := rfl
private def d66_l2 : List DesubTree := d70 :: d66_l3
private theorem d66_l2_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 2 d66_l2 = true := checkDesubChildren_cons_of d70_ok d66_l3_ok
private def d71 : DesubTree := (DR 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 1) d71 = true := rfl
private def d66_l1 : List DesubTree := d71 :: d66_l2
private theorem d66_l1_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 1 d66_l1 = true := checkDesubChildren_cons_of d71_ok d66_l2_ok
private def d72 : DesubTree := (DR 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2347 ((A0.setS 0 0).setP 0 0) d72 = true := rfl
private def d66_l0 : List DesubTree := d72 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS1Tbl st_2347 (A0.setS 0 0) 0 F 0 d66_l0 = true := checkDesubChildren_cons_of d72_ok d66_l1_ok
private def d66 : DesubTree := BP 0 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2347 (A0.setS 0 0) d66 = true := checkDesubTree_branchP_of rfl d66_l0_ok
private def d65_l0 : List DesubTree := d66 :: d65_tl
private theorem d65_l0_ok : checkDesubChildren certSigmaS1Tbl st_2347 A0 0 T 0 d65_l0 = true := checkDesubChildren_cons_of d66_ok d65_tl_ok
private def d65 : DesubTree := BS 0 d65_l0
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2347 A0 d65 = true := checkDesubTree_branchS_of rfl d65_l0_ok
private theorem st_2347_ok : ∃ st mv, certSigmaS1Tbl.get 2347 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2347) (mv := MD d65) rfl (checkSigmaMove_desub_of rfl d65_ok)

private def st_2348 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d73_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d73_tl_ok : checkDesubChildren certSigmaS1Tbl st_2348 A0 0 T 1 d73_tl = true := rfl
private def d74_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2724 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2725 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d74_tl_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 6 d74_tl = true := rfl
private def d75 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2724 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 5) d75 = true := rfl
private def d74_l5 : List DesubTree := d75 :: d74_tl
private theorem d74_l5_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 5 d74_l5 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 4) d76 = true := rfl
private def d74_l4 : List DesubTree := d76 :: d74_l5
private theorem d74_l4_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 4 d74_l4 = true := checkDesubChildren_cons_of d76_ok d74_l5_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 3) d77 = true := rfl
private def d74_l3 : List DesubTree := d77 :: d74_l4
private theorem d74_l3_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 3 d74_l3 = true := checkDesubChildren_cons_of d77_ok d74_l4_ok
private def d78 : DesubTree := (DR 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 2) d78 = true := rfl
private def d74_l2 : List DesubTree := d78 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 2 d74_l2 = true := checkDesubChildren_cons_of d78_ok d74_l3_ok
private def d79 : DesubTree := (DR 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 1) d79 = true := rfl
private def d74_l1 : List DesubTree := d79 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 1 d74_l1 = true := checkDesubChildren_cons_of d79_ok d74_l2_ok
private def d80 : DesubTree := (DR 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2348 ((A0.setS 0 0).setP 0 0) d80 = true := rfl
private def d74_l0 : List DesubTree := d80 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS1Tbl st_2348 (A0.setS 0 0) 0 F 0 d74_l0 = true := checkDesubChildren_cons_of d80_ok d74_l1_ok
private def d74 : DesubTree := BP 0 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2348 (A0.setS 0 0) d74 = true := checkDesubTree_branchP_of rfl d74_l0_ok
private def d73_l0 : List DesubTree := d74 :: d73_tl
private theorem d73_l0_ok : checkDesubChildren certSigmaS1Tbl st_2348 A0 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2348 A0 d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private theorem st_2348_ok : ∃ st mv, certSigmaS1Tbl.get 2348 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2348) (mv := MD d73) rfl (checkSigmaMove_desub_of rfl d73_ok)

private def st_2349 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def d81_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS1Tbl st_2349 A0 0 T 1 d81_tl = true := rfl
private def d82_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1274 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 1278 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d82_tl_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 6 d82_tl = true := rfl
private def d83 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2726 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1270 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 5) d83 = true := rfl
private def d82_l5 : List DesubTree := d83 :: d82_tl
private theorem d82_l5_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 5 d82_l5 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d84 : DesubTree := (DR 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 4) d84 = true := rfl
private def d82_l4 : List DesubTree := d84 :: d82_l5
private theorem d82_l4_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 4 d82_l4 = true := checkDesubChildren_cons_of d84_ok d82_l5_ok
private def d85 : DesubTree := (DR 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 3) d85 = true := rfl
private def d82_l3 : List DesubTree := d85 :: d82_l4
private theorem d82_l3_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 3 d82_l3 = true := checkDesubChildren_cons_of d85_ok d82_l4_ok
private def d86 : DesubTree := (DR 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 2) d86 = true := rfl
private def d82_l2 : List DesubTree := d86 :: d82_l3
private theorem d82_l2_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 2 d82_l2 = true := checkDesubChildren_cons_of d86_ok d82_l3_ok
private def d87 : DesubTree := (DR 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 1) d87 = true := rfl
private def d82_l1 : List DesubTree := d87 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 1 d82_l1 = true := checkDesubChildren_cons_of d87_ok d82_l2_ok
private def d88 : DesubTree := (DR 0)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2349 ((A0.setS 0 0).setP 0 0) d88 = true := rfl
private def d82_l0 : List DesubTree := d88 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS1Tbl st_2349 (A0.setS 0 0) 0 F 0 d82_l0 = true := checkDesubChildren_cons_of d88_ok d82_l1_ok
private def d82 : DesubTree := BP 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2349 (A0.setS 0 0) d82 = true := checkDesubTree_branchP_of rfl d82_l0_ok
private def d81_l0 : List DesubTree := d82 :: d81_tl
private theorem d81_l0_ok : checkDesubChildren certSigmaS1Tbl st_2349 A0 0 T 0 d81_l0 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d81 : DesubTree := BS 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2349 A0 d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private theorem st_2349_ok : ∃ st mv, certSigmaS1Tbl.get 2349 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2349) (mv := MD d81) rfl (checkSigmaMove_desub_of rfl d81_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2727 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2728 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2729 0 0 0 0 [0,1,2])),(DR 0),(DR 0),(DN (SW 1925 0 0 0 0 [0,1,2]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2350 sl0 = true := rfl

private def st_2352 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 3)
private def d89_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d89_tl_ok : checkDesubChildren certSigmaS1Tbl st_2352 A0 0 T 1 d89_tl = true := rfl
private def d90_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 680 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 681 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d90_tl_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 6 d90_tl = true := rfl
private def d91 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 678 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 679 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 5) d91 = true := rfl
private def d90_l5 : List DesubTree := d91 :: d90_tl
private theorem d90_l5_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 5 d90_l5 = true := checkDesubChildren_cons_of d91_ok d90_tl_ok
private def d92 : DesubTree := (DR 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 4) d92 = true := rfl
private def d90_l4 : List DesubTree := d92 :: d90_l5
private theorem d90_l4_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 4 d90_l4 = true := checkDesubChildren_cons_of d92_ok d90_l5_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 3) d93 = true := rfl
private def d90_l3 : List DesubTree := d93 :: d90_l4
private theorem d90_l3_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 3 d90_l3 = true := checkDesubChildren_cons_of d93_ok d90_l4_ok
private def d94 : DesubTree := (DR 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 2) d94 = true := rfl
private def d90_l2 : List DesubTree := d94 :: d90_l3
private theorem d90_l2_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 2 d90_l2 = true := checkDesubChildren_cons_of d94_ok d90_l3_ok
private def d95 : DesubTree := (DR 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 1) d95 = true := rfl
private def d90_l1 : List DesubTree := d95 :: d90_l2
private theorem d90_l1_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 1 d90_l1 = true := checkDesubChildren_cons_of d95_ok d90_l2_ok
private def d96 : DesubTree := (DR 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2352 ((A0.setS 0 0).setP 0 0) d96 = true := rfl
private def d90_l0 : List DesubTree := d96 :: d90_l1
private theorem d90_l0_ok : checkDesubChildren certSigmaS1Tbl st_2352 (A0.setS 0 0) 0 F 0 d90_l0 = true := checkDesubChildren_cons_of d96_ok d90_l1_ok
private def d90 : DesubTree := BP 0 d90_l0
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2352 (A0.setS 0 0) d90 = true := checkDesubTree_branchP_of rfl d90_l0_ok
private def d89_l0 : List DesubTree := d90 :: d89_tl
private theorem d89_l0_ok : checkDesubChildren certSigmaS1Tbl st_2352 A0 0 T 0 d89_l0 = true := checkDesubChildren_cons_of d90_ok d89_tl_ok
private def d89 : DesubTree := BS 0 d89_l0
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2352 A0 d89 = true := checkDesubTree_branchS_of rfl d89_l0_ok
private theorem st_2352_ok : ∃ st mv, certSigmaS1Tbl.get 2352 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2352) (mv := MD d89) rfl (checkSigmaMove_desub_of rfl d89_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2730 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2731 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2353 sl1 = true := rfl

private def st_2354 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d97_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS1Tbl st_2354 A0 0 T 1 d97_tl = true := rfl
private def d98_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1266 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 2732 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d98_tl_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 6 d98_tl = true := rfl
private def d99 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1254 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1262 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 5) d99 = true := rfl
private def d98_l5 : List DesubTree := d99 :: d98_tl
private theorem d98_l5_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 5 d98_l5 = true := checkDesubChildren_cons_of d99_ok d98_tl_ok
private def d100 : DesubTree := (DR 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 4) d100 = true := rfl
private def d98_l4 : List DesubTree := d100 :: d98_l5
private theorem d98_l4_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 4 d98_l4 = true := checkDesubChildren_cons_of d100_ok d98_l5_ok
private def d101 : DesubTree := (DR 0)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 3) d101 = true := rfl
private def d98_l3 : List DesubTree := d101 :: d98_l4
private theorem d98_l3_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 3 d98_l3 = true := checkDesubChildren_cons_of d101_ok d98_l4_ok
private def d102 : DesubTree := (DR 0)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 2) d102 = true := rfl
private def d98_l2 : List DesubTree := d102 :: d98_l3
private theorem d98_l2_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 2 d98_l2 = true := checkDesubChildren_cons_of d102_ok d98_l3_ok
private def d103 : DesubTree := (DR 0)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 1) d103 = true := rfl
private def d98_l1 : List DesubTree := d103 :: d98_l2
private theorem d98_l1_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 1 d98_l1 = true := checkDesubChildren_cons_of d103_ok d98_l2_ok
private def d104 : DesubTree := (DR 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2354 ((A0.setS 0 0).setP 0 0) d104 = true := rfl
private def d98_l0 : List DesubTree := d104 :: d98_l1
private theorem d98_l0_ok : checkDesubChildren certSigmaS1Tbl st_2354 (A0.setS 0 0) 0 F 0 d98_l0 = true := checkDesubChildren_cons_of d104_ok d98_l1_ok
private def d98 : DesubTree := BP 0 d98_l0
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2354 (A0.setS 0 0) d98 = true := checkDesubTree_branchP_of rfl d98_l0_ok
private def d97_l0 : List DesubTree := d98 :: d97_tl
private theorem d97_l0_ok : checkDesubChildren certSigmaS1Tbl st_2354 A0 0 T 0 d97_l0 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d97 : DesubTree := BS 0 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2354 A0 d97 = true := checkDesubTree_branchS_of rfl d97_l0_ok
private theorem st_2354_ok : ∃ st mv, certSigmaS1Tbl.get 2354 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2354) (mv := MD d97) rfl (checkSigmaMove_desub_of rfl d97_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1281 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2733 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2734 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2735 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2355 sl2 = true := rfl

private def st_2357 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d105_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d105_tl_ok : checkDesubChildren certSigmaS1Tbl st_2357 A0 0 T 1 d105_tl = true := rfl
private def d106_tl : List DesubTree := []
private theorem d106_tl_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 9 d106_tl = true := rfl
private def d107_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DN (SW 682 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d107_tl_ok : checkDesubChildren certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 8) 1 T 0 d107_tl = true := rfl
private def d107 : DesubTree := BS 1 d107_tl
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 8) d107 = true := checkDesubTree_branchS_of rfl d107_tl_ok
private def d106_l8 : List DesubTree := d107 :: d106_tl
private theorem d106_l8_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 8 d106_l8 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d108 : DesubTree := (DG 2 1)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 7) d108 = true := rfl
private def d106_l7 : List DesubTree := d108 :: d106_l8
private theorem d106_l7_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 7 d106_l7 = true := checkDesubChildren_cons_of d108_ok d106_l8_ok
private def d109 : DesubTree := (DG 2 1)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 6) d109 = true := rfl
private def d106_l6 : List DesubTree := d109 :: d106_l7
private theorem d106_l6_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 6 d106_l6 = true := checkDesubChildren_cons_of d109_ok d106_l7_ok
private def d110 : DesubTree := (DR 4)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 5) d110 = true := rfl
private def d106_l5 : List DesubTree := d110 :: d106_l6
private theorem d106_l5_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 5 d106_l5 = true := checkDesubChildren_cons_of d110_ok d106_l6_ok
private def d111 : DesubTree := (DG 2 1)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 4) d111 = true := rfl
private def d106_l4 : List DesubTree := d111 :: d106_l5
private theorem d106_l4_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 4 d106_l4 = true := checkDesubChildren_cons_of d111_ok d106_l5_ok
private def d112 : DesubTree := (DG 2 1)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 3) d112 = true := rfl
private def d106_l3 : List DesubTree := d112 :: d106_l4
private theorem d106_l3_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 3 d106_l3 = true := checkDesubChildren_cons_of d112_ok d106_l4_ok
private def d113 : DesubTree := (DG 2 1)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 2) d113 = true := rfl
private def d106_l2 : List DesubTree := d113 :: d106_l3
private theorem d106_l2_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 2 d106_l2 = true := checkDesubChildren_cons_of d113_ok d106_l3_ok
private def d114 : DesubTree := (DG 2 1)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 1) d114 = true := rfl
private def d106_l1 : List DesubTree := d114 :: d106_l2
private theorem d106_l1_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 1 d106_l1 = true := checkDesubChildren_cons_of d114_ok d106_l2_ok
private def d115 : DesubTree := (DG 2 1)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2357 ((A0.setS 0 0).setP 1 0) d115 = true := rfl
private def d106_l0 : List DesubTree := d115 :: d106_l1
private theorem d106_l0_ok : checkDesubChildren certSigmaS1Tbl st_2357 (A0.setS 0 0) 1 F 0 d106_l0 = true := checkDesubChildren_cons_of d115_ok d106_l1_ok
private def d106 : DesubTree := BP 1 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2357 (A0.setS 0 0) d106 = true := checkDesubTree_branchP_of rfl d106_l0_ok
private def d105_l0 : List DesubTree := d106 :: d105_tl
private theorem d105_l0_ok : checkDesubChildren certSigmaS1Tbl st_2357 A0 0 T 0 d105_l0 = true := checkDesubChildren_cons_of d106_ok d105_tl_ok
private def d105 : DesubTree := BS 0 d105_l0
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2357 A0 d105 = true := checkDesubTree_branchS_of rfl d105_l0_ok
private theorem st_2357_ok : ∃ st mv, certSigmaS1Tbl.get 2357 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2357) (mv := MD d105) rfl (checkSigmaMove_desub_of rfl d105_ok)

private def st_2358 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d116_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DN (SW 683 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl st_2358 A0 0 T 0 d116_tl = true := rfl
private def d116 : DesubTree := BS 0 d116_tl
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2358 A0 d116 = true := checkDesubTree_branchS_of rfl d116_tl_ok
private theorem st_2358_ok : ∃ st mv, certSigmaS1Tbl.get 2358 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2358) (mv := MD d116) rfl (checkSigmaMove_desub_of rfl d116_ok)

private def st_2359 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 3)
private def d117_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 684 0 1 0 0 [1,0,2,3,4,6,5]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_2359 A0 0 T 0 d117_tl = true := rfl
private def d117 : DesubTree := BS 0 d117_tl
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2359 A0 d117 = true := checkDesubTree_branchS_of rfl d117_tl_ok
private theorem st_2359_ok : ∃ st mv, certSigmaS1Tbl.get 2359 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2359) (mv := MD d117) rfl (checkSigmaMove_desub_of rfl d117_ok)

private def st_2360 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d118_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d118_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 A0 0 T 1 d118_tl = true := rfl
private def d119_tl : List DesubTree := []
private theorem d119_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 9 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 8) 1 T 1 d120_tl = true := rfl
private def d121_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1038 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 1051 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d121_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d121_tl = true := rfl
private def d122 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1012 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 1025 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d122 = true := rfl
private def d121_l5 : List DesubTree := d122 :: d121_tl
private theorem d121_l5_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d121_l5 = true := checkDesubChildren_cons_of d122_ok d121_tl_ok
private def d123 : DesubTree := (DR 0)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d123 = true := rfl
private def d121_l4 : List DesubTree := d123 :: d121_l5
private theorem d121_l4_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d121_l4 = true := checkDesubChildren_cons_of d123_ok d121_l5_ok
private def d124 : DesubTree := (DR 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d124 = true := rfl
private def d121_l3 : List DesubTree := d124 :: d121_l4
private theorem d121_l3_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d121_l3 = true := checkDesubChildren_cons_of d124_ok d121_l4_ok
private def d125 : DesubTree := (DR 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d125 = true := rfl
private def d121_l2 : List DesubTree := d125 :: d121_l3
private theorem d121_l2_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d121_l2 = true := checkDesubChildren_cons_of d125_ok d121_l3_ok
private def d126 : DesubTree := (DR 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d126 = true := rfl
private def d121_l1 : List DesubTree := d126 :: d121_l2
private theorem d121_l1_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d121_l1 = true := checkDesubChildren_cons_of d126_ok d121_l2_ok
private def d127 : DesubTree := (DR 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d127 = true := rfl
private def d121_l0 : List DesubTree := d127 :: d121_l1
private theorem d121_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d121_l0 = true := checkDesubChildren_cons_of d127_ok d121_l1_ok
private def d121 : DesubTree := BP 0 d121_l0
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 8).setS 1 0) d121 = true := checkDesubTree_branchP_of rfl d121_l0_ok
private def d120_l0 : List DesubTree := d121 :: d120_tl
private theorem d120_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 8) 1 T 0 d120_l0 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d120 : DesubTree := BS 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 8) d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def d119_l8 : List DesubTree := d120 :: d119_tl
private theorem d119_l8_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 8 d119_l8 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d128 : DesubTree := (DG 2 1)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 7) d128 = true := rfl
private def d119_l7 : List DesubTree := d128 :: d119_l8
private theorem d119_l7_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 7 d119_l7 = true := checkDesubChildren_cons_of d128_ok d119_l8_ok
private def d129 : DesubTree := (DG 2 1)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 6) d129 = true := rfl
private def d119_l6 : List DesubTree := d129 :: d119_l7
private theorem d119_l6_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 6 d119_l6 = true := checkDesubChildren_cons_of d129_ok d119_l7_ok
private def d130_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d130_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 5) 1 T 1 d130_tl = true := rfl
private def d131_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1012 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 1025 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d131_tl_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d131_tl = true := rfl
private def d132 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2736 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 999 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d132 = true := rfl
private def d131_l5 : List DesubTree := d132 :: d131_tl
private theorem d131_l5_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d131_l5 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d133 : DesubTree := (DR 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d133 = true := rfl
private def d131_l4 : List DesubTree := d133 :: d131_l5
private theorem d131_l4_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d131_l4 = true := checkDesubChildren_cons_of d133_ok d131_l5_ok
private def d134 : DesubTree := (DR 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d134 = true := rfl
private def d131_l3 : List DesubTree := d134 :: d131_l4
private theorem d131_l3_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d131_l3 = true := checkDesubChildren_cons_of d134_ok d131_l4_ok
private def d135 : DesubTree := (DR 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d135 = true := rfl
private def d131_l2 : List DesubTree := d135 :: d131_l3
private theorem d131_l2_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d131_l2 = true := checkDesubChildren_cons_of d135_ok d131_l3_ok
private def d136 : DesubTree := (DR 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d136 = true := rfl
private def d131_l1 : List DesubTree := d136 :: d131_l2
private theorem d131_l1_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d131_l1 = true := checkDesubChildren_cons_of d136_ok d131_l2_ok
private def d137 : DesubTree := (DR 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2360 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d137 = true := rfl
private def d131_l0 : List DesubTree := d137 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d131_l0 = true := checkDesubChildren_cons_of d137_ok d131_l1_ok
private def d131 : DesubTree := BP 0 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2360 (((A0.setS 0 0).setP 1 5).setS 1 0) d131 = true := checkDesubTree_branchP_of rfl d131_l0_ok
private def d130_l0 : List DesubTree := d131 :: d130_tl
private theorem d130_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 5) 1 T 0 d130_l0 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d130 : DesubTree := BS 1 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 5) d130 = true := checkDesubTree_branchS_of rfl d130_l0_ok
private def d119_l5 : List DesubTree := d130 :: d119_l6
private theorem d119_l5_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 5 d119_l5 = true := checkDesubChildren_cons_of d130_ok d119_l6_ok
private def d138 : DesubTree := (DG 2 1)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 4) d138 = true := rfl
private def d119_l4 : List DesubTree := d138 :: d119_l5
private theorem d119_l4_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 4 d119_l4 = true := checkDesubChildren_cons_of d138_ok d119_l5_ok
private def d139 : DesubTree := (DG 2 1)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 3) d139 = true := rfl
private def d119_l3 : List DesubTree := d139 :: d119_l4
private theorem d119_l3_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 3 d119_l3 = true := checkDesubChildren_cons_of d139_ok d119_l4_ok
private def d140 : DesubTree := (DG 2 1)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 2) d140 = true := rfl
private def d119_l2 : List DesubTree := d140 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 2 d119_l2 = true := checkDesubChildren_cons_of d140_ok d119_l3_ok
private def d141 : DesubTree := (DG 2 1)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 1) d141 = true := rfl
private def d119_l1 : List DesubTree := d141 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 1 d119_l1 = true := checkDesubChildren_cons_of d141_ok d119_l2_ok
private def d142 : DesubTree := (DG 2 1)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2360 ((A0.setS 0 0).setP 1 0) d142 = true := rfl
private def d119_l0 : List DesubTree := d142 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 (A0.setS 0 0) 1 F 0 d119_l0 = true := checkDesubChildren_cons_of d142_ok d119_l1_ok
private def d119 : DesubTree := BP 1 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2360 (A0.setS 0 0) d119 = true := checkDesubTree_branchP_of rfl d119_l0_ok
private def d118_l0 : List DesubTree := d119 :: d118_tl
private theorem d118_l0_ok : checkDesubChildren certSigmaS1Tbl st_2360 A0 0 T 0 d118_l0 = true := checkDesubChildren_cons_of d119_ok d118_tl_ok
private def d118 : DesubTree := BS 0 d118_l0
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2360 A0 d118 = true := checkDesubTree_branchS_of rfl d118_l0_ok
private theorem st_2360_ok : ∃ st mv, certSigmaS1Tbl.get 2360 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2360) (mv := MD d118) rfl (checkSigmaMove_desub_of rfl d118_ok)

private def st_2361 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d143_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d143_tl_ok : checkDesubChildren certSigmaS1Tbl st_2361 A0 0 T 1 d143_tl = true := rfl
private def d144_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1183 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 1187 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 6 d144_tl = true := rfl
private def d145 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2737 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1183 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 5) d145 = true := rfl
private def d144_l5 : List DesubTree := d145 :: d144_tl
private theorem d144_l5_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 5 d144_l5 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d146 : DesubTree := (DR 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 4) d146 = true := rfl
private def d144_l4 : List DesubTree := d146 :: d144_l5
private theorem d144_l4_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 4 d144_l4 = true := checkDesubChildren_cons_of d146_ok d144_l5_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 3) d147 = true := rfl
private def d144_l3 : List DesubTree := d147 :: d144_l4
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 3 d144_l3 = true := checkDesubChildren_cons_of d147_ok d144_l4_ok
private def d148 : DesubTree := (DR 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 2) d148 = true := rfl
private def d144_l2 : List DesubTree := d148 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 2 d144_l2 = true := checkDesubChildren_cons_of d148_ok d144_l3_ok
private def d149 : DesubTree := (DR 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 1) d149 = true := rfl
private def d144_l1 : List DesubTree := d149 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 1 d144_l1 = true := checkDesubChildren_cons_of d149_ok d144_l2_ok
private def d150 : DesubTree := (DR 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2361 ((A0.setS 0 0).setP 0 0) d150 = true := rfl
private def d144_l0 : List DesubTree := d150 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl st_2361 (A0.setS 0 0) 0 F 0 d144_l0 = true := checkDesubChildren_cons_of d150_ok d144_l1_ok
private def d144 : DesubTree := BP 0 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2361 (A0.setS 0 0) d144 = true := checkDesubTree_branchP_of rfl d144_l0_ok
private def d143_l0 : List DesubTree := d144 :: d143_tl
private theorem d143_l0_ok : checkDesubChildren certSigmaS1Tbl st_2361 A0 0 T 0 d143_l0 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d143 : DesubTree := BS 0 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2361 A0 d143 = true := checkDesubTree_branchS_of rfl d143_l0_ok
private theorem st_2361_ok : ∃ st mv, certSigmaS1Tbl.get 2361 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2361) (mv := MD d143) rfl (checkSigmaMove_desub_of rfl d143_ok)

private def st_2362 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d151_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d151_tl_ok : checkDesubChildren certSigmaS1Tbl st_2362 A0 0 T 1 d151_tl = true := rfl
private def d152_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2739 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2740 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 6 d152_tl = true := rfl
private def d153 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2738 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2739 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 5) d153 = true := rfl
private def d152_l5 : List DesubTree := d153 :: d152_tl
private theorem d152_l5_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 5 d152_l5 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (DR 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 4) d154 = true := rfl
private def d152_l4 : List DesubTree := d154 :: d152_l5
private theorem d152_l4_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 4 d152_l4 = true := checkDesubChildren_cons_of d154_ok d152_l5_ok
private def d155 : DesubTree := (DR 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 3) d155 = true := rfl
private def d152_l3 : List DesubTree := d155 :: d152_l4
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 3 d152_l3 = true := checkDesubChildren_cons_of d155_ok d152_l4_ok
private def d156 : DesubTree := (DR 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 2) d156 = true := rfl
private def d152_l2 : List DesubTree := d156 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 2 d152_l2 = true := checkDesubChildren_cons_of d156_ok d152_l3_ok
private def d157 : DesubTree := (DR 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 1) d157 = true := rfl
private def d152_l1 : List DesubTree := d157 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 1 d152_l1 = true := checkDesubChildren_cons_of d157_ok d152_l2_ok
private def d158 : DesubTree := (DR 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2362 ((A0.setS 0 0).setP 0 0) d158 = true := rfl
private def d152_l0 : List DesubTree := d158 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl st_2362 (A0.setS 0 0) 0 F 0 d152_l0 = true := checkDesubChildren_cons_of d158_ok d152_l1_ok
private def d152 : DesubTree := BP 0 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2362 (A0.setS 0 0) d152 = true := checkDesubTree_branchP_of rfl d152_l0_ok
private def d151_l0 : List DesubTree := d152 :: d151_tl
private theorem d151_l0_ok : checkDesubChildren certSigmaS1Tbl st_2362 A0 0 T 0 d151_l0 = true := checkDesubChildren_cons_of d152_ok d151_tl_ok
private def d151 : DesubTree := BS 0 d151_l0
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2362 A0 d151 = true := checkDesubTree_branchS_of rfl d151_l0_ok
private theorem st_2362_ok : ∃ st mv, certSigmaS1Tbl.get 2362 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2362) (mv := MD d151) rfl (checkSigmaMove_desub_of rfl d151_ok)

private def st_2363 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d159_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d159_tl_ok : checkDesubChildren certSigmaS1Tbl st_2363 A0 0 T 1 d159_tl = true := rfl
private def d160_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2742 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 2743 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d160_tl_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 6 d160_tl = true := rfl
private def d161 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2741 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1769 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 5) d161 = true := rfl
private def d160_l5 : List DesubTree := d161 :: d160_tl
private theorem d160_l5_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 5 d160_l5 = true := checkDesubChildren_cons_of d161_ok d160_tl_ok
private def d162 : DesubTree := (DR 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 4) d162 = true := rfl
private def d160_l4 : List DesubTree := d162 :: d160_l5
private theorem d160_l4_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 4 d160_l4 = true := checkDesubChildren_cons_of d162_ok d160_l5_ok
private def d163 : DesubTree := (DR 0)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 3) d163 = true := rfl
private def d160_l3 : List DesubTree := d163 :: d160_l4
private theorem d160_l3_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 3 d160_l3 = true := checkDesubChildren_cons_of d163_ok d160_l4_ok
private def d164 : DesubTree := (DR 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 2) d164 = true := rfl
private def d160_l2 : List DesubTree := d164 :: d160_l3
private theorem d160_l2_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 2 d160_l2 = true := checkDesubChildren_cons_of d164_ok d160_l3_ok
private def d165 : DesubTree := (DR 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 1) d165 = true := rfl
private def d160_l1 : List DesubTree := d165 :: d160_l2
private theorem d160_l1_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 1 d160_l1 = true := checkDesubChildren_cons_of d165_ok d160_l2_ok
private def d166 : DesubTree := (DR 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2363 ((A0.setS 0 0).setP 0 0) d166 = true := rfl
private def d160_l0 : List DesubTree := d166 :: d160_l1
private theorem d160_l0_ok : checkDesubChildren certSigmaS1Tbl st_2363 (A0.setS 0 0) 0 F 0 d160_l0 = true := checkDesubChildren_cons_of d166_ok d160_l1_ok
private def d160 : DesubTree := BP 0 d160_l0
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2363 (A0.setS 0 0) d160 = true := checkDesubTree_branchP_of rfl d160_l0_ok
private def d159_l0 : List DesubTree := d160 :: d159_tl
private theorem d159_l0_ok : checkDesubChildren certSigmaS1Tbl st_2363 A0 0 T 0 d159_l0 = true := checkDesubChildren_cons_of d160_ok d159_tl_ok
private def d159 : DesubTree := BS 0 d159_l0
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2363 A0 d159 = true := checkDesubTree_branchS_of rfl d159_l0_ok
private theorem st_2363_ok : ∃ st mv, certSigmaS1Tbl.get 2363 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2363) (mv := MD d159) rfl (checkSigmaMove_desub_of rfl d159_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2744 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2745 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2364 sl3 = true := rfl

private def st_2365 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F])] 7)
private def d167_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 A0 0 T 1 d167_tl = true := rfl
private def d168_tl : List DesubTree := []
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 9 d168_tl = true := rfl
private def d169_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 8) 1 T 1 d169_tl = true := rfl
private def d170_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 689 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 690 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d170_tl = true := rfl
private def d171 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 688 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d171 = true := rfl
private def d170_l5 : List DesubTree := d171 :: d170_tl
private theorem d170_l5_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d170_l5 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d172 : DesubTree := (DR 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d172 = true := rfl
private def d170_l4 : List DesubTree := d172 :: d170_l5
private theorem d170_l4_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d170_l4 = true := checkDesubChildren_cons_of d172_ok d170_l5_ok
private def d173 : DesubTree := (DR 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d173 = true := rfl
private def d170_l3 : List DesubTree := d173 :: d170_l4
private theorem d170_l3_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d170_l3 = true := checkDesubChildren_cons_of d173_ok d170_l4_ok
private def d174 : DesubTree := (DR 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d174 = true := rfl
private def d170_l2 : List DesubTree := d174 :: d170_l3
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d170_l2 = true := checkDesubChildren_cons_of d174_ok d170_l3_ok
private def d175 : DesubTree := (DR 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d175 = true := rfl
private def d170_l1 : List DesubTree := d175 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d170_l1 = true := checkDesubChildren_cons_of d175_ok d170_l2_ok
private def d176 : DesubTree := (DR 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d176 = true := rfl
private def d170_l0 : List DesubTree := d176 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d170_l0 = true := checkDesubChildren_cons_of d176_ok d170_l1_ok
private def d170 : DesubTree := BP 0 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 8).setS 1 0) d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private def d169_l0 : List DesubTree := d170 :: d169_tl
private theorem d169_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 8) 1 T 0 d169_l0 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d169 : DesubTree := BS 1 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 8) d169 = true := checkDesubTree_branchS_of rfl d169_l0_ok
private def d168_l8 : List DesubTree := d169 :: d168_tl
private theorem d168_l8_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 8 d168_l8 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d177 : DesubTree := (DG 2 1)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 7) d177 = true := rfl
private def d168_l7 : List DesubTree := d177 :: d168_l8
private theorem d168_l7_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 7 d168_l7 = true := checkDesubChildren_cons_of d177_ok d168_l8_ok
private def d178 : DesubTree := (DG 2 1)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 6) d178 = true := rfl
private def d168_l6 : List DesubTree := d178 :: d168_l7
private theorem d168_l6_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 6 d168_l6 = true := checkDesubChildren_cons_of d178_ok d168_l7_ok
private def d179_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d179_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 5) 1 T 1 d179_tl = true := rfl
private def d180_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 688 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d180_tl_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d180_tl = true := rfl
private def d181 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 685 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d181 = true := rfl
private def d180_l5 : List DesubTree := d181 :: d180_tl
private theorem d180_l5_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d180_l5 = true := checkDesubChildren_cons_of d181_ok d180_tl_ok
private def d182 : DesubTree := (DR 0)
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d182 = true := rfl
private def d180_l4 : List DesubTree := d182 :: d180_l5
private theorem d180_l4_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d180_l4 = true := checkDesubChildren_cons_of d182_ok d180_l5_ok
private def d183 : DesubTree := (DR 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d183 = true := rfl
private def d180_l3 : List DesubTree := d183 :: d180_l4
private theorem d180_l3_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d180_l3 = true := checkDesubChildren_cons_of d183_ok d180_l4_ok
private def d184 : DesubTree := (DR 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d184 = true := rfl
private def d180_l2 : List DesubTree := d184 :: d180_l3
private theorem d180_l2_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d180_l2 = true := checkDesubChildren_cons_of d184_ok d180_l3_ok
private def d185 : DesubTree := (DR 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d185 = true := rfl
private def d180_l1 : List DesubTree := d185 :: d180_l2
private theorem d180_l1_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d180_l1 = true := checkDesubChildren_cons_of d185_ok d180_l2_ok
private def d186 : DesubTree := (DR 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2365 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d186 = true := rfl
private def d180_l0 : List DesubTree := d186 :: d180_l1
private theorem d180_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d180_l0 = true := checkDesubChildren_cons_of d186_ok d180_l1_ok
private def d180 : DesubTree := BP 0 d180_l0
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2365 (((A0.setS 0 0).setP 1 5).setS 1 0) d180 = true := checkDesubTree_branchP_of rfl d180_l0_ok
private def d179_l0 : List DesubTree := d180 :: d179_tl
private theorem d179_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 5) 1 T 0 d179_l0 = true := checkDesubChildren_cons_of d180_ok d179_tl_ok
private def d179 : DesubTree := BS 1 d179_l0
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 5) d179 = true := checkDesubTree_branchS_of rfl d179_l0_ok
private def d168_l5 : List DesubTree := d179 :: d168_l6
private theorem d168_l5_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 5 d168_l5 = true := checkDesubChildren_cons_of d179_ok d168_l6_ok
private def d187 : DesubTree := (DG 2 1)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 4) d187 = true := rfl
private def d168_l4 : List DesubTree := d187 :: d168_l5
private theorem d168_l4_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 4 d168_l4 = true := checkDesubChildren_cons_of d187_ok d168_l5_ok
private def d188 : DesubTree := (DG 2 1)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 3) d188 = true := rfl
private def d168_l3 : List DesubTree := d188 :: d168_l4
private theorem d168_l3_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 3 d168_l3 = true := checkDesubChildren_cons_of d188_ok d168_l4_ok
private def d189 : DesubTree := (DG 2 1)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 2) d189 = true := rfl
private def d168_l2 : List DesubTree := d189 :: d168_l3
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 2 d168_l2 = true := checkDesubChildren_cons_of d189_ok d168_l3_ok
private def d190 : DesubTree := (DG 2 1)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 1) d190 = true := rfl
private def d168_l1 : List DesubTree := d190 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 1 d168_l1 = true := checkDesubChildren_cons_of d190_ok d168_l2_ok
private def d191 : DesubTree := (DG 2 1)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2365 ((A0.setS 0 0).setP 1 0) d191 = true := rfl
private def d168_l0 : List DesubTree := d191 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 (A0.setS 0 0) 1 F 0 d168_l0 = true := checkDesubChildren_cons_of d191_ok d168_l1_ok
private def d168 : DesubTree := BP 1 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2365 (A0.setS 0 0) d168 = true := checkDesubTree_branchP_of rfl d168_l0_ok
private def d167_l0 : List DesubTree := d168 :: d167_tl
private theorem d167_l0_ok : checkDesubChildren certSigmaS1Tbl st_2365 A0 0 T 0 d167_l0 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d167 : DesubTree := BS 0 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2365 A0 d167 = true := checkDesubTree_branchS_of rfl d167_l0_ok
private theorem st_2365_ok : ∃ st mv, certSigmaS1Tbl.get 2365 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2365) (mv := MD d167) rfl (checkSigmaMove_desub_of rfl d167_ok)

private def st_2366 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d192_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d192_tl_ok : checkDesubChildren certSigmaS1Tbl st_2366 A0 0 T 1 d192_tl = true := rfl
private def d193_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 692 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 693 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d193_tl_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 6 d193_tl = true := rfl
private def d194 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 691 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 692 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 5) d194 = true := rfl
private def d193_l5 : List DesubTree := d194 :: d193_tl
private theorem d193_l5_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 5 d193_l5 = true := checkDesubChildren_cons_of d194_ok d193_tl_ok
private def d195 : DesubTree := (DR 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 4) d195 = true := rfl
private def d193_l4 : List DesubTree := d195 :: d193_l5
private theorem d193_l4_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 4 d193_l4 = true := checkDesubChildren_cons_of d195_ok d193_l5_ok
private def d196 : DesubTree := (DR 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 3) d196 = true := rfl
private def d193_l3 : List DesubTree := d196 :: d193_l4
private theorem d193_l3_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 3 d193_l3 = true := checkDesubChildren_cons_of d196_ok d193_l4_ok
private def d197 : DesubTree := (DR 0)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 2) d197 = true := rfl
private def d193_l2 : List DesubTree := d197 :: d193_l3
private theorem d193_l2_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 2 d193_l2 = true := checkDesubChildren_cons_of d197_ok d193_l3_ok
private def d198 : DesubTree := (DR 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 1) d198 = true := rfl
private def d193_l1 : List DesubTree := d198 :: d193_l2
private theorem d193_l1_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 1 d193_l1 = true := checkDesubChildren_cons_of d198_ok d193_l2_ok
private def d199 : DesubTree := (DR 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2366 ((A0.setS 0 0).setP 0 0) d199 = true := rfl
private def d193_l0 : List DesubTree := d199 :: d193_l1
private theorem d193_l0_ok : checkDesubChildren certSigmaS1Tbl st_2366 (A0.setS 0 0) 0 F 0 d193_l0 = true := checkDesubChildren_cons_of d199_ok d193_l1_ok
private def d193 : DesubTree := BP 0 d193_l0
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2366 (A0.setS 0 0) d193 = true := checkDesubTree_branchP_of rfl d193_l0_ok
private def d192_l0 : List DesubTree := d193 :: d192_tl
private theorem d192_l0_ok : checkDesubChildren certSigmaS1Tbl st_2366 A0 0 T 0 d192_l0 = true := checkDesubChildren_cons_of d193_ok d192_tl_ok
private def d192 : DesubTree := BS 0 d192_l0
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2366 A0 d192 = true := checkDesubTree_branchS_of rfl d192_l0_ok
private theorem st_2366_ok : ∃ st mv, certSigmaS1Tbl.get 2366 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2366) (mv := MD d192) rfl (checkSigmaMove_desub_of rfl d192_ok)

private def st_2367 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d200_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS1Tbl st_2367 A0 0 T 0 d200_tl = true := rfl
private def d200 : DesubTree := BS 0 d200_tl
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2367 A0 d200 = true := checkDesubTree_branchS_of rfl d200_tl_ok
private theorem st_2367_ok : ∃ st mv, certSigmaS1Tbl.get 2367 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2367) (mv := MD d200) rfl (checkSigmaMove_desub_of rfl d200_ok)

private def st_2368 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d201_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS1Tbl st_2368 A0 0 T 1 d201_tl = true := rfl
private def d202_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2747 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2748 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 6 d202_tl = true := rfl
private def d203 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2747 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 5) d203 = true := rfl
private def d202_l5 : List DesubTree := d203 :: d202_tl
private theorem d202_l5_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 5 d202_l5 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d204 : DesubTree := (DR 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 4) d204 = true := rfl
private def d202_l4 : List DesubTree := d204 :: d202_l5
private theorem d202_l4_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 4 d202_l4 = true := checkDesubChildren_cons_of d204_ok d202_l5_ok
private def d205 : DesubTree := (DR 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 3) d205 = true := rfl
private def d202_l3 : List DesubTree := d205 :: d202_l4
private theorem d202_l3_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 3 d202_l3 = true := checkDesubChildren_cons_of d205_ok d202_l4_ok
private def d206 : DesubTree := (DR 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 2) d206 = true := rfl
private def d202_l2 : List DesubTree := d206 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 2 d202_l2 = true := checkDesubChildren_cons_of d206_ok d202_l3_ok
private def d207 : DesubTree := (DR 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 1) d207 = true := rfl
private def d202_l1 : List DesubTree := d207 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 1 d202_l1 = true := checkDesubChildren_cons_of d207_ok d202_l2_ok
private def d208 : DesubTree := (DR 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2368 ((A0.setS 0 0).setP 0 0) d208 = true := rfl
private def d202_l0 : List DesubTree := d208 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl st_2368 (A0.setS 0 0) 0 F 0 d202_l0 = true := checkDesubChildren_cons_of d208_ok d202_l1_ok
private def d202 : DesubTree := BP 0 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2368 (A0.setS 0 0) d202 = true := checkDesubTree_branchP_of rfl d202_l0_ok
private def d201_l0 : List DesubTree := d202 :: d201_tl
private theorem d201_l0_ok : checkDesubChildren certSigmaS1Tbl st_2368 A0 0 T 0 d201_l0 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d201 : DesubTree := BS 0 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2368 A0 d201 = true := checkDesubTree_branchS_of rfl d201_l0_ok
private theorem st_2368_ok : ∃ st mv, certSigmaS1Tbl.get 2368 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2368) (mv := MD d201) rfl (checkSigmaMove_desub_of rfl d201_ok)

private def st_2369 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d209_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d209_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 A0 0 T 1 d209_tl = true := rfl
private def d210_tl : List DesubTree := []
private theorem d210_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 9 d210_tl = true := rfl
private def d211_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d211_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 8) 1 T 1 d211_tl = true := rfl
private def d212_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2750 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 2751 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d212_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d212_tl = true := rfl
private def d213 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 986 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 2749 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d213 = true := rfl
private def d212_l5 : List DesubTree := d213 :: d212_tl
private theorem d212_l5_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d212_l5 = true := checkDesubChildren_cons_of d213_ok d212_tl_ok
private def d214 : DesubTree := (DR 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d214 = true := rfl
private def d212_l4 : List DesubTree := d214 :: d212_l5
private theorem d212_l4_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d212_l4 = true := checkDesubChildren_cons_of d214_ok d212_l5_ok
private def d215 : DesubTree := (DR 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d215 = true := rfl
private def d212_l3 : List DesubTree := d215 :: d212_l4
private theorem d212_l3_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d212_l3 = true := checkDesubChildren_cons_of d215_ok d212_l4_ok
private def d216 : DesubTree := (DR 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d216 = true := rfl
private def d212_l2 : List DesubTree := d216 :: d212_l3
private theorem d212_l2_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d212_l2 = true := checkDesubChildren_cons_of d216_ok d212_l3_ok
private def d217 : DesubTree := (DR 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d217 = true := rfl
private def d212_l1 : List DesubTree := d217 :: d212_l2
private theorem d212_l1_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d212_l1 = true := checkDesubChildren_cons_of d217_ok d212_l2_ok
private def d218 : DesubTree := (DR 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d218 = true := rfl
private def d212_l0 : List DesubTree := d218 :: d212_l1
private theorem d212_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d212_l0 = true := checkDesubChildren_cons_of d218_ok d212_l1_ok
private def d212 : DesubTree := BP 0 d212_l0
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 8).setS 1 0) d212 = true := checkDesubTree_branchP_of rfl d212_l0_ok
private def d211_l0 : List DesubTree := d212 :: d211_tl
private theorem d211_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 8) 1 T 0 d211_l0 = true := checkDesubChildren_cons_of d212_ok d211_tl_ok
private def d211 : DesubTree := BS 1 d211_l0
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 8) d211 = true := checkDesubTree_branchS_of rfl d211_l0_ok
private def d210_l8 : List DesubTree := d211 :: d210_tl
private theorem d210_l8_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 8 d210_l8 = true := checkDesubChildren_cons_of d211_ok d210_tl_ok
private def d219 : DesubTree := (DG 2 1)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 7) d219 = true := rfl
private def d210_l7 : List DesubTree := d219 :: d210_l8
private theorem d210_l7_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 7 d210_l7 = true := checkDesubChildren_cons_of d219_ok d210_l8_ok
private def d220 : DesubTree := (DG 2 1)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 6) d220 = true := rfl
private def d210_l6 : List DesubTree := d220 :: d210_l7
private theorem d210_l6_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 6 d210_l6 = true := checkDesubChildren_cons_of d220_ok d210_l7_ok
private def d221_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d221_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 5) 1 T 1 d221_tl = true := rfl
private def d222_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 986 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 2749 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d222_tl_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d222_tl = true := rfl
private def d223 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 924 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 970 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d223 = true := rfl
private def d222_l5 : List DesubTree := d223 :: d222_tl
private theorem d222_l5_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d222_l5 = true := checkDesubChildren_cons_of d223_ok d222_tl_ok
private def d224 : DesubTree := (DR 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d224 = true := rfl
private def d222_l4 : List DesubTree := d224 :: d222_l5
private theorem d222_l4_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d222_l4 = true := checkDesubChildren_cons_of d224_ok d222_l5_ok
private def d225 : DesubTree := (DR 0)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d225 = true := rfl
private def d222_l3 : List DesubTree := d225 :: d222_l4
private theorem d222_l3_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d222_l3 = true := checkDesubChildren_cons_of d225_ok d222_l4_ok
private def d226 : DesubTree := (DR 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d226 = true := rfl
private def d222_l2 : List DesubTree := d226 :: d222_l3
private theorem d222_l2_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d222_l2 = true := checkDesubChildren_cons_of d226_ok d222_l3_ok
private def d227 : DesubTree := (DR 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d227 = true := rfl
private def d222_l1 : List DesubTree := d227 :: d222_l2
private theorem d222_l1_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d222_l1 = true := checkDesubChildren_cons_of d227_ok d222_l2_ok
private def d228 : DesubTree := (DR 0)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2369 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d228 = true := rfl
private def d222_l0 : List DesubTree := d228 :: d222_l1
private theorem d222_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d222_l0 = true := checkDesubChildren_cons_of d228_ok d222_l1_ok
private def d222 : DesubTree := BP 0 d222_l0
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2369 (((A0.setS 0 0).setP 1 5).setS 1 0) d222 = true := checkDesubTree_branchP_of rfl d222_l0_ok
private def d221_l0 : List DesubTree := d222 :: d221_tl
private theorem d221_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 5) 1 T 0 d221_l0 = true := checkDesubChildren_cons_of d222_ok d221_tl_ok
private def d221 : DesubTree := BS 1 d221_l0
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 5) d221 = true := checkDesubTree_branchS_of rfl d221_l0_ok
private def d210_l5 : List DesubTree := d221 :: d210_l6
private theorem d210_l5_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 5 d210_l5 = true := checkDesubChildren_cons_of d221_ok d210_l6_ok
private def d229 : DesubTree := (DG 2 1)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 4) d229 = true := rfl
private def d210_l4 : List DesubTree := d229 :: d210_l5
private theorem d210_l4_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 4 d210_l4 = true := checkDesubChildren_cons_of d229_ok d210_l5_ok
private def d230 : DesubTree := (DG 2 1)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 3) d230 = true := rfl
private def d210_l3 : List DesubTree := d230 :: d210_l4
private theorem d210_l3_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 3 d210_l3 = true := checkDesubChildren_cons_of d230_ok d210_l4_ok
private def d231 : DesubTree := (DG 2 1)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 2) d231 = true := rfl
private def d210_l2 : List DesubTree := d231 :: d210_l3
private theorem d210_l2_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 2 d210_l2 = true := checkDesubChildren_cons_of d231_ok d210_l3_ok
private def d232 : DesubTree := (DG 2 1)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 1) d232 = true := rfl
private def d210_l1 : List DesubTree := d232 :: d210_l2
private theorem d210_l1_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 1 d210_l1 = true := checkDesubChildren_cons_of d232_ok d210_l2_ok
private def d233 : DesubTree := (DG 2 1)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2369 ((A0.setS 0 0).setP 1 0) d233 = true := rfl
private def d210_l0 : List DesubTree := d233 :: d210_l1
private theorem d210_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 (A0.setS 0 0) 1 F 0 d210_l0 = true := checkDesubChildren_cons_of d233_ok d210_l1_ok
private def d210 : DesubTree := BP 1 d210_l0
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2369 (A0.setS 0 0) d210 = true := checkDesubTree_branchP_of rfl d210_l0_ok
private def d209_l0 : List DesubTree := d210 :: d209_tl
private theorem d209_l0_ok : checkDesubChildren certSigmaS1Tbl st_2369 A0 0 T 0 d209_l0 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d209 : DesubTree := BS 0 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2369 A0 d209 = true := checkDesubTree_branchS_of rfl d209_l0_ok
private theorem st_2369_ok : ∃ st mv, certSigmaS1Tbl.get 2369 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2369) (mv := MD d209) rfl (checkSigmaMove_desub_of rfl d209_ok)

private def st_2370 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d234_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d234_tl_ok : checkDesubChildren certSigmaS1Tbl st_2370 A0 0 T 1 d234_tl = true := rfl
private def d235_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1179 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2752 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d235_tl_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 6 d235_tl = true := rfl
private def d236 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1171 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1179 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 5) d236 = true := rfl
private def d235_l5 : List DesubTree := d236 :: d235_tl
private theorem d235_l5_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 5 d235_l5 = true := checkDesubChildren_cons_of d236_ok d235_tl_ok
private def d237 : DesubTree := (DR 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 4) d237 = true := rfl
private def d235_l4 : List DesubTree := d237 :: d235_l5
private theorem d235_l4_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 4 d235_l4 = true := checkDesubChildren_cons_of d237_ok d235_l5_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 3) d238 = true := rfl
private def d235_l3 : List DesubTree := d238 :: d235_l4
private theorem d235_l3_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 3 d235_l3 = true := checkDesubChildren_cons_of d238_ok d235_l4_ok
private def d239 : DesubTree := (DR 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 2) d239 = true := rfl
private def d235_l2 : List DesubTree := d239 :: d235_l3
private theorem d235_l2_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 2 d235_l2 = true := checkDesubChildren_cons_of d239_ok d235_l3_ok
private def d240 : DesubTree := (DR 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 1) d240 = true := rfl
private def d235_l1 : List DesubTree := d240 :: d235_l2
private theorem d235_l1_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 1 d235_l1 = true := checkDesubChildren_cons_of d240_ok d235_l2_ok
private def d241 : DesubTree := (DR 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2370 ((A0.setS 0 0).setP 0 0) d241 = true := rfl
private def d235_l0 : List DesubTree := d241 :: d235_l1
private theorem d235_l0_ok : checkDesubChildren certSigmaS1Tbl st_2370 (A0.setS 0 0) 0 F 0 d235_l0 = true := checkDesubChildren_cons_of d241_ok d235_l1_ok
private def d235 : DesubTree := BP 0 d235_l0
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2370 (A0.setS 0 0) d235 = true := checkDesubTree_branchP_of rfl d235_l0_ok
private def d234_l0 : List DesubTree := d235 :: d234_tl
private theorem d234_l0_ok : checkDesubChildren certSigmaS1Tbl st_2370 A0 0 T 0 d234_l0 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d234 : DesubTree := BS 0 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2370 A0 d234 = true := checkDesubTree_branchS_of rfl d234_l0_ok
private theorem st_2370_ok : ∃ st mv, certSigmaS1Tbl.get 2370 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2370) (mv := MD d234) rfl (checkSigmaMove_desub_of rfl d234_ok)

private def st_2371 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d242_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl st_2371 A0 0 T 1 d242_tl = true := rfl
private def d243_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2754 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2755 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d243_tl_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 6 d243_tl = true := rfl
private def d244 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2754 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 5) d244 = true := rfl
private def d243_l5 : List DesubTree := d244 :: d243_tl
private theorem d243_l5_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 5 d243_l5 = true := checkDesubChildren_cons_of d244_ok d243_tl_ok
private def d245 : DesubTree := (DR 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 4) d245 = true := rfl
private def d243_l4 : List DesubTree := d245 :: d243_l5
private theorem d243_l4_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 4 d243_l4 = true := checkDesubChildren_cons_of d245_ok d243_l5_ok
private def d246 : DesubTree := (DR 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 3) d246 = true := rfl
private def d243_l3 : List DesubTree := d246 :: d243_l4
private theorem d243_l3_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 3 d243_l3 = true := checkDesubChildren_cons_of d246_ok d243_l4_ok
private def d247 : DesubTree := (DR 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 2) d247 = true := rfl
private def d243_l2 : List DesubTree := d247 :: d243_l3
private theorem d243_l2_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 2 d243_l2 = true := checkDesubChildren_cons_of d247_ok d243_l3_ok
private def d248 : DesubTree := (DR 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 1) d248 = true := rfl
private def d243_l1 : List DesubTree := d248 :: d243_l2
private theorem d243_l1_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 1 d243_l1 = true := checkDesubChildren_cons_of d248_ok d243_l2_ok
private def d249 : DesubTree := (DR 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2371 ((A0.setS 0 0).setP 0 0) d249 = true := rfl
private def d243_l0 : List DesubTree := d249 :: d243_l1
private theorem d243_l0_ok : checkDesubChildren certSigmaS1Tbl st_2371 (A0.setS 0 0) 0 F 0 d243_l0 = true := checkDesubChildren_cons_of d249_ok d243_l1_ok
private def d243 : DesubTree := BP 0 d243_l0
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2371 (A0.setS 0 0) d243 = true := checkDesubTree_branchP_of rfl d243_l0_ok
private def d242_l0 : List DesubTree := d243 :: d242_tl
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl st_2371 A0 0 T 0 d242_l0 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d242 : DesubTree := BS 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2371 A0 d242 = true := checkDesubTree_branchS_of rfl d242_l0_ok
private theorem st_2371_ok : ∃ st mv, certSigmaS1Tbl.get 2371 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2371) (mv := MD d242) rfl (checkSigmaMove_desub_of rfl d242_ok)

private def st_2372 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d250_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS1Tbl st_2372 A0 0 T 1 d250_tl = true := rfl
private def d251_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2756 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2757 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d251_tl_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 6 d251_tl = true := rfl
private def d252 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1195 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2756 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 5) d252 = true := rfl
private def d251_l5 : List DesubTree := d252 :: d251_tl
private theorem d251_l5_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 5 d251_l5 = true := checkDesubChildren_cons_of d252_ok d251_tl_ok
private def d253 : DesubTree := (DR 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 4) d253 = true := rfl
private def d251_l4 : List DesubTree := d253 :: d251_l5
private theorem d251_l4_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 4 d251_l4 = true := checkDesubChildren_cons_of d253_ok d251_l5_ok
private def d254 : DesubTree := (DR 0)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 3) d254 = true := rfl
private def d251_l3 : List DesubTree := d254 :: d251_l4
private theorem d251_l3_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 3 d251_l3 = true := checkDesubChildren_cons_of d254_ok d251_l4_ok
private def d255 : DesubTree := (DR 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 2) d255 = true := rfl
private def d251_l2 : List DesubTree := d255 :: d251_l3
private theorem d251_l2_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 2 d251_l2 = true := checkDesubChildren_cons_of d255_ok d251_l3_ok
private def d256 : DesubTree := (DR 0)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 1) d256 = true := rfl
private def d251_l1 : List DesubTree := d256 :: d251_l2
private theorem d251_l1_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 1 d251_l1 = true := checkDesubChildren_cons_of d256_ok d251_l2_ok
private def d257 : DesubTree := (DR 0)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2372 ((A0.setS 0 0).setP 0 0) d257 = true := rfl
private def d251_l0 : List DesubTree := d257 :: d251_l1
private theorem d251_l0_ok : checkDesubChildren certSigmaS1Tbl st_2372 (A0.setS 0 0) 0 F 0 d251_l0 = true := checkDesubChildren_cons_of d257_ok d251_l1_ok
private def d251 : DesubTree := BP 0 d251_l0
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2372 (A0.setS 0 0) d251 = true := checkDesubTree_branchP_of rfl d251_l0_ok
private def d250_l0 : List DesubTree := d251 :: d250_tl
private theorem d250_l0_ok : checkDesubChildren certSigmaS1Tbl st_2372 A0 0 T 0 d250_l0 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d250 : DesubTree := BS 0 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2372 A0 d250 = true := checkDesubTree_branchS_of rfl d250_l0_ok
private theorem st_2372_ok : ∃ st mv, certSigmaS1Tbl.get 2372 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2372) (mv := MD d250) rfl (checkSigmaMove_desub_of rfl d250_ok)

private def st_2373 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F])] 7)
private def d258_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 A0 0 F 3 d258_tl = true := rfl
private def d259_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 8 d259_tl = true := rfl
private def d260_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 7) 1 F 3 d260_tl = true := rfl
private def d261_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d261_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d261_tl = true := rfl
private def d262 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d262 = true := rfl
private def d261_l4 : List DesubTree := d262 :: d261_tl
private theorem d261_l4_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d261_l4 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d263 = true := rfl
private def d261_l3 : List DesubTree := d263 :: d261_l4
private theorem d261_l3_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d261_l3 = true := checkDesubChildren_cons_of d263_ok d261_l4_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d264 = true := rfl
private def d261_l2 : List DesubTree := d264 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d261_l2 = true := checkDesubChildren_cons_of d264_ok d261_l3_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d265 = true := rfl
private def d261_l1 : List DesubTree := d265 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d261_l1 = true := checkDesubChildren_cons_of d265_ok d261_l2_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d266 = true := rfl
private def d261_l0 : List DesubTree := d266 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d261_l0 = true := checkDesubChildren_cons_of d266_ok d261_l1_ok
private def d261 : DesubTree := BS 0 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 2) d261 = true := checkDesubTree_branchS_of rfl d261_l0_ok
private def d260_l2 : List DesubTree := d261 :: d260_tl
private theorem d260_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 7) 1 F 2 d260_l2 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d267 : DesubTree := (DR 4)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 1) d267 = true := rfl
private def d260_l1 : List DesubTree := d267 :: d260_l2
private theorem d260_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 7) 1 F 1 d260_l1 = true := checkDesubChildren_cons_of d267_ok d260_l2_ok
private def d268 : DesubTree := (DR 4)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 7).setP 1 0) d268 = true := rfl
private def d260_l0 : List DesubTree := d268 :: d260_l1
private theorem d260_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 7) 1 F 0 d260_l0 = true := checkDesubChildren_cons_of d268_ok d260_l1_ok
private def d260 : DesubTree := BP 1 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 7) d260 = true := checkDesubTree_branchP_of rfl d260_l0_ok
private def d259_l7 : List DesubTree := d260 :: d259_tl
private theorem d259_l7_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 7 d259_l7 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d269 : DesubTree := (DG 2 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 6) d269 = true := rfl
private def d259_l6 : List DesubTree := d269 :: d259_l7
private theorem d259_l6_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 6 d259_l6 = true := checkDesubChildren_cons_of d269_ok d259_l7_ok
private def d270 : DesubTree := (DG 2 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 5) d270 = true := rfl
private def d259_l5 : List DesubTree := d270 :: d259_l6
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 5 d259_l5 = true := checkDesubChildren_cons_of d270_ok d259_l6_ok
private def d271_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 4) 1 F 3 d271_tl = true := rfl
private def d272_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d272_tl_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d272_tl = true := rfl
private def d273 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d273 = true := rfl
private def d272_l4 : List DesubTree := d273 :: d272_tl
private theorem d272_l4_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d272_l4 = true := checkDesubChildren_cons_of d273_ok d272_tl_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d274 = true := rfl
private def d272_l3 : List DesubTree := d274 :: d272_l4
private theorem d272_l3_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d272_l3 = true := checkDesubChildren_cons_of d274_ok d272_l4_ok
private def d275 : DesubTree := (DL 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d275 = true := rfl
private def d272_l2 : List DesubTree := d275 :: d272_l3
private theorem d272_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d272_l2 = true := checkDesubChildren_cons_of d275_ok d272_l3_ok
private def d276 : DesubTree := (DL 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d276 = true := rfl
private def d272_l1 : List DesubTree := d276 :: d272_l2
private theorem d272_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d272_l1 = true := checkDesubChildren_cons_of d276_ok d272_l2_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2373 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d277 = true := rfl
private def d272_l0 : List DesubTree := d277 :: d272_l1
private theorem d272_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d272_l0 = true := checkDesubChildren_cons_of d277_ok d272_l1_ok
private def d272 : DesubTree := BS 0 d272_l0
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 2) d272 = true := checkDesubTree_branchS_of rfl d272_l0_ok
private def d271_l2 : List DesubTree := d272 :: d271_tl
private theorem d271_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 4) 1 F 2 d271_l2 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d278 : DesubTree := (DR 4)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 1) d278 = true := rfl
private def d271_l1 : List DesubTree := d278 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 4) 1 F 1 d271_l1 = true := checkDesubChildren_cons_of d278_ok d271_l2_ok
private def d279 : DesubTree := (DR 4)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2373 (((A0.setP 0 2).setS 1 4).setP 1 0) d279 = true := rfl
private def d271_l0 : List DesubTree := d279 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 4) 1 F 0 d271_l0 = true := checkDesubChildren_cons_of d279_ok d271_l1_ok
private def d271 : DesubTree := BP 1 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 4) d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def d259_l4 : List DesubTree := d271 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 4 d259_l4 = true := checkDesubChildren_cons_of d271_ok d259_l5_ok
private def d280 : DesubTree := (DG 2 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 3) d280 = true := rfl
private def d259_l3 : List DesubTree := d280 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 3 d259_l3 = true := checkDesubChildren_cons_of d280_ok d259_l4_ok
private def d281 : DesubTree := (DG 2 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 2) d281 = true := rfl
private def d259_l2 : List DesubTree := d281 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 2 d259_l2 = true := checkDesubChildren_cons_of d281_ok d259_l3_ok
private def d282 : DesubTree := (DG 2 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 1) d282 = true := rfl
private def d259_l1 : List DesubTree := d282 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 1 d259_l1 = true := checkDesubChildren_cons_of d282_ok d259_l2_ok
private def d283 : DesubTree := (DG 2 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2373 ((A0.setP 0 2).setS 1 0) d283 = true := rfl
private def d259_l0 : List DesubTree := d283 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 (A0.setP 0 2) 1 T 0 d259_l0 = true := checkDesubChildren_cons_of d283_ok d259_l1_ok
private def d259 : DesubTree := BS 1 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2373 (A0.setP 0 2) d259 = true := checkDesubTree_branchS_of rfl d259_l0_ok
private def d258_l2 : List DesubTree := d259 :: d258_tl
private theorem d258_l2_ok : checkDesubChildren certSigmaS1Tbl st_2373 A0 0 F 2 d258_l2 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d284 : DesubTree := (DR 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2373 (A0.setP 0 1) d284 = true := rfl
private def d258_l1 : List DesubTree := d284 :: d258_l2
private theorem d258_l1_ok : checkDesubChildren certSigmaS1Tbl st_2373 A0 0 F 1 d258_l1 = true := checkDesubChildren_cons_of d284_ok d258_l2_ok
private def d285 : DesubTree := (DR 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2373 (A0.setP 0 0) d285 = true := rfl
private def d258_l0 : List DesubTree := d285 :: d258_l1
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl st_2373 A0 0 F 0 d258_l0 = true := checkDesubChildren_cons_of d285_ok d258_l1_ok
private def d258 : DesubTree := BP 0 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2373 A0 d258 = true := checkDesubTree_branchP_of rfl d258_l0_ok
private theorem st_2373_ok : ∃ st mv, certSigmaS1Tbl.get 2373 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2373) (mv := MD d258) rfl (checkSigmaMove_desub_of rfl d258_ok)

private def st_2374 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d286_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl st_2374 A0 0 F 3 d286_tl = true := rfl
private def d287_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 5 d287_tl = true := rfl
private def d288 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2374 ((A0.setP 0 2).setS 0 4) d288 = true := rfl
private def d287_l4 : List DesubTree := d288 :: d287_tl
private theorem d287_l4_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 4 d287_l4 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DL 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2374 ((A0.setP 0 2).setS 0 3) d289 = true := rfl
private def d287_l3 : List DesubTree := d289 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 3 d287_l3 = true := checkDesubChildren_cons_of d289_ok d287_l4_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2374 ((A0.setP 0 2).setS 0 2) d290 = true := rfl
private def d287_l2 : List DesubTree := d290 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 2 d287_l2 = true := checkDesubChildren_cons_of d290_ok d287_l3_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2374 ((A0.setP 0 2).setS 0 1) d291 = true := rfl
private def d287_l1 : List DesubTree := d291 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 1 d287_l1 = true := checkDesubChildren_cons_of d291_ok d287_l2_ok
private def d292 : DesubTree := (DL 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2374 ((A0.setP 0 2).setS 0 0) d292 = true := rfl
private def d287_l0 : List DesubTree := d292 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl st_2374 (A0.setP 0 2) 0 T 0 d287_l0 = true := checkDesubChildren_cons_of d292_ok d287_l1_ok
private def d287 : DesubTree := BS 0 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2374 (A0.setP 0 2) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d286_l2 : List DesubTree := d287 :: d286_tl
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl st_2374 A0 0 F 2 d286_l2 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d293 : DesubTree := (DR 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2374 (A0.setP 0 1) d293 = true := rfl
private def d286_l1 : List DesubTree := d293 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl st_2374 A0 0 F 1 d286_l1 = true := checkDesubChildren_cons_of d293_ok d286_l2_ok
private def d294 : DesubTree := (DR 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2374 (A0.setP 0 0) d294 = true := rfl
private def d286_l0 : List DesubTree := d294 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl st_2374 A0 0 F 0 d286_l0 = true := checkDesubChildren_cons_of d294_ok d286_l1_ok
private def d286 : DesubTree := BP 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2374 A0 d286 = true := checkDesubTree_branchP_of rfl d286_l0_ok
private theorem st_2374_ok : ∃ st mv, certSigmaS1Tbl.get 2374 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2374) (mv := MD d286) rfl (checkSigmaMove_desub_of rfl d286_ok)

private def st_2375 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d295_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl st_2375 A0 0 F 3 d295_tl = true := rfl
private def d296_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 5 d296_tl = true := rfl
private def d297 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2375 ((A0.setP 0 2).setS 0 4) d297 = true := rfl
private def d296_l4 : List DesubTree := d297 :: d296_tl
private theorem d296_l4_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 4 d296_l4 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d298 : DesubTree := (DL 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2375 ((A0.setP 0 2).setS 0 3) d298 = true := rfl
private def d296_l3 : List DesubTree := d298 :: d296_l4
private theorem d296_l3_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 3 d296_l3 = true := checkDesubChildren_cons_of d298_ok d296_l4_ok
private def d299 : DesubTree := (DL 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2375 ((A0.setP 0 2).setS 0 2) d299 = true := rfl
private def d296_l2 : List DesubTree := d299 :: d296_l3
private theorem d296_l2_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 2 d296_l2 = true := checkDesubChildren_cons_of d299_ok d296_l3_ok
private def d300 : DesubTree := (DL 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2375 ((A0.setP 0 2).setS 0 1) d300 = true := rfl
private def d296_l1 : List DesubTree := d300 :: d296_l2
private theorem d296_l1_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 1 d296_l1 = true := checkDesubChildren_cons_of d300_ok d296_l2_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2375 ((A0.setP 0 2).setS 0 0) d301 = true := rfl
private def d296_l0 : List DesubTree := d301 :: d296_l1
private theorem d296_l0_ok : checkDesubChildren certSigmaS1Tbl st_2375 (A0.setP 0 2) 0 T 0 d296_l0 = true := checkDesubChildren_cons_of d301_ok d296_l1_ok
private def d296 : DesubTree := BS 0 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2375 (A0.setP 0 2) d296 = true := checkDesubTree_branchS_of rfl d296_l0_ok
private def d295_l2 : List DesubTree := d296 :: d295_tl
private theorem d295_l2_ok : checkDesubChildren certSigmaS1Tbl st_2375 A0 0 F 2 d295_l2 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d302 : DesubTree := (DR 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2375 (A0.setP 0 1) d302 = true := rfl
private def d295_l1 : List DesubTree := d302 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS1Tbl st_2375 A0 0 F 1 d295_l1 = true := checkDesubChildren_cons_of d302_ok d295_l2_ok
private def d303 : DesubTree := (DR 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2375 (A0.setP 0 0) d303 = true := rfl
private def d295_l0 : List DesubTree := d303 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl st_2375 A0 0 F 0 d295_l0 = true := checkDesubChildren_cons_of d303_ok d295_l1_ok
private def d295 : DesubTree := BP 0 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2375 A0 d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private theorem st_2375_ok : ∃ st mv, certSigmaS1Tbl.get 2375 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2375) (mv := MD d295) rfl (checkSigmaMove_desub_of rfl d295_ok)

private def st_2376 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d304_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d304_tl_ok : checkDesubChildren certSigmaS1Tbl st_2376 A0 0 F 3 d304_tl = true := rfl
private def d305_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d305_tl_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 5 d305_tl = true := rfl
private def d306 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2376 ((A0.setP 0 2).setS 0 4) d306 = true := rfl
private def d305_l4 : List DesubTree := d306 :: d305_tl
private theorem d305_l4_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 4 d305_l4 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2376 ((A0.setP 0 2).setS 0 3) d307 = true := rfl
private def d305_l3 : List DesubTree := d307 :: d305_l4
private theorem d305_l3_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 3 d305_l3 = true := checkDesubChildren_cons_of d307_ok d305_l4_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2376 ((A0.setP 0 2).setS 0 2) d308 = true := rfl
private def d305_l2 : List DesubTree := d308 :: d305_l3
private theorem d305_l2_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 2 d305_l2 = true := checkDesubChildren_cons_of d308_ok d305_l3_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2376 ((A0.setP 0 2).setS 0 1) d309 = true := rfl
private def d305_l1 : List DesubTree := d309 :: d305_l2
private theorem d305_l1_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 1 d305_l1 = true := checkDesubChildren_cons_of d309_ok d305_l2_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2376 ((A0.setP 0 2).setS 0 0) d310 = true := rfl
private def d305_l0 : List DesubTree := d310 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS1Tbl st_2376 (A0.setP 0 2) 0 T 0 d305_l0 = true := checkDesubChildren_cons_of d310_ok d305_l1_ok
private def d305 : DesubTree := BS 0 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2376 (A0.setP 0 2) d305 = true := checkDesubTree_branchS_of rfl d305_l0_ok
private def d304_l2 : List DesubTree := d305 :: d304_tl
private theorem d304_l2_ok : checkDesubChildren certSigmaS1Tbl st_2376 A0 0 F 2 d304_l2 = true := checkDesubChildren_cons_of d305_ok d304_tl_ok
private def d311 : DesubTree := (DR 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2376 (A0.setP 0 1) d311 = true := rfl
private def d304_l1 : List DesubTree := d311 :: d304_l2
private theorem d304_l1_ok : checkDesubChildren certSigmaS1Tbl st_2376 A0 0 F 1 d304_l1 = true := checkDesubChildren_cons_of d311_ok d304_l2_ok
private def d312 : DesubTree := (DR 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2376 (A0.setP 0 0) d312 = true := rfl
private def d304_l0 : List DesubTree := d312 :: d304_l1
private theorem d304_l0_ok : checkDesubChildren certSigmaS1Tbl st_2376 A0 0 F 0 d304_l0 = true := checkDesubChildren_cons_of d312_ok d304_l1_ok
private def d304 : DesubTree := BP 0 d304_l0
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2376 A0 d304 = true := checkDesubTree_branchP_of rfl d304_l0_ok
private theorem st_2376_ok : ∃ st mv, certSigmaS1Tbl.get 2376 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2376) (mv := MD d304) rfl (checkSigmaMove_desub_of rfl d304_ok)

private def st_2377 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 3)
private def d313_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS1Tbl st_2377 A0 0 F 3 d313_tl = true := rfl
private def d314_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 5 d314_tl = true := rfl
private def d315 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2377 ((A0.setP 0 2).setS 0 4) d315 = true := rfl
private def d314_l4 : List DesubTree := d315 :: d314_tl
private theorem d314_l4_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (DL 0)
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2377 ((A0.setP 0 2).setS 0 3) d316 = true := rfl
private def d314_l3 : List DesubTree := d316 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d316_ok d314_l4_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2377 ((A0.setP 0 2).setS 0 2) d317 = true := rfl
private def d314_l2 : List DesubTree := d317 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d317_ok d314_l3_ok
private def d318 : DesubTree := (DL 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2377 ((A0.setP 0 2).setS 0 1) d318 = true := rfl
private def d314_l1 : List DesubTree := d318 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d318_ok d314_l2_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2377 ((A0.setP 0 2).setS 0 0) d319 = true := rfl
private def d314_l0 : List DesubTree := d319 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS1Tbl st_2377 (A0.setP 0 2) 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d319_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2377 (A0.setP 0 2) d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def d313_l2 : List DesubTree := d314 :: d313_tl
private theorem d313_l2_ok : checkDesubChildren certSigmaS1Tbl st_2377 A0 0 F 2 d313_l2 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d320 : DesubTree := (DR 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2377 (A0.setP 0 1) d320 = true := rfl
private def d313_l1 : List DesubTree := d320 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS1Tbl st_2377 A0 0 F 1 d313_l1 = true := checkDesubChildren_cons_of d320_ok d313_l2_ok
private def d321 : DesubTree := (DR 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2377 (A0.setP 0 0) d321 = true := rfl
private def d313_l0 : List DesubTree := d321 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS1Tbl st_2377 A0 0 F 0 d313_l0 = true := checkDesubChildren_cons_of d321_ok d313_l1_ok
private def d313 : DesubTree := BP 0 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2377 A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private theorem st_2377_ok : ∃ st mv, certSigmaS1Tbl.get 2377 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2377) (mv := MD d313) rfl (checkSigmaMove_desub_of rfl d313_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2378 sl4 = true := rfl

private def st_2379 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 3)
private def d322_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d322_tl_ok : checkDesubChildren certSigmaS1Tbl st_2379 A0 0 F 3 d322_tl = true := rfl
private def d323_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d323_tl_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 5 d323_tl = true := rfl
private def d324 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2379 ((A0.setP 0 2).setS 0 4) d324 = true := rfl
private def d323_l4 : List DesubTree := d324 :: d323_tl
private theorem d323_l4_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 4 d323_l4 = true := checkDesubChildren_cons_of d324_ok d323_tl_ok
private def d325 : DesubTree := (DL 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2379 ((A0.setP 0 2).setS 0 3) d325 = true := rfl
private def d323_l3 : List DesubTree := d325 :: d323_l4
private theorem d323_l3_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 3 d323_l3 = true := checkDesubChildren_cons_of d325_ok d323_l4_ok
private def d326 : DesubTree := (DL 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2379 ((A0.setP 0 2).setS 0 2) d326 = true := rfl
private def d323_l2 : List DesubTree := d326 :: d323_l3
private theorem d323_l2_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 2 d323_l2 = true := checkDesubChildren_cons_of d326_ok d323_l3_ok
private def d327 : DesubTree := (DL 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2379 ((A0.setP 0 2).setS 0 1) d327 = true := rfl
private def d323_l1 : List DesubTree := d327 :: d323_l2
private theorem d323_l1_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 1 d323_l1 = true := checkDesubChildren_cons_of d327_ok d323_l2_ok
private def d328 : DesubTree := (DL 0)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2379 ((A0.setP 0 2).setS 0 0) d328 = true := rfl
private def d323_l0 : List DesubTree := d328 :: d323_l1
private theorem d323_l0_ok : checkDesubChildren certSigmaS1Tbl st_2379 (A0.setP 0 2) 0 T 0 d323_l0 = true := checkDesubChildren_cons_of d328_ok d323_l1_ok
private def d323 : DesubTree := BS 0 d323_l0
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2379 (A0.setP 0 2) d323 = true := checkDesubTree_branchS_of rfl d323_l0_ok
private def d322_l2 : List DesubTree := d323 :: d322_tl
private theorem d322_l2_ok : checkDesubChildren certSigmaS1Tbl st_2379 A0 0 F 2 d322_l2 = true := checkDesubChildren_cons_of d323_ok d322_tl_ok
private def d329 : DesubTree := (DR 0)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2379 (A0.setP 0 1) d329 = true := rfl
private def d322_l1 : List DesubTree := d329 :: d322_l2
private theorem d322_l1_ok : checkDesubChildren certSigmaS1Tbl st_2379 A0 0 F 1 d322_l1 = true := checkDesubChildren_cons_of d329_ok d322_l2_ok
private def d330 : DesubTree := (DR 0)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2379 (A0.setP 0 0) d330 = true := rfl
private def d322_l0 : List DesubTree := d330 :: d322_l1
private theorem d322_l0_ok : checkDesubChildren certSigmaS1Tbl st_2379 A0 0 F 0 d322_l0 = true := checkDesubChildren_cons_of d330_ok d322_l1_ok
private def d322 : DesubTree := BP 0 d322_l0
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2379 A0 d322 = true := checkDesubTree_branchP_of rfl d322_l0_ok
private theorem st_2379_ok : ∃ st mv, certSigmaS1Tbl.get 2379 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2379) (mv := MD d322) rfl (checkSigmaMove_desub_of rfl d322_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2380 sl5 = true := rfl

private def st_2382 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def d331_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl st_2382 A0 0 F 3 d331_tl = true := rfl
private def d332_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d332_tl_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 5 d332_tl = true := rfl
private def d333 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2382 ((A0.setP 0 2).setS 0 4) d333 = true := rfl
private def d332_l4 : List DesubTree := d333 :: d332_tl
private theorem d332_l4_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 4 d332_l4 = true := checkDesubChildren_cons_of d333_ok d332_tl_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2382 ((A0.setP 0 2).setS 0 3) d334 = true := rfl
private def d332_l3 : List DesubTree := d334 :: d332_l4
private theorem d332_l3_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 3 d332_l3 = true := checkDesubChildren_cons_of d334_ok d332_l4_ok
private def d335 : DesubTree := (DL 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2382 ((A0.setP 0 2).setS 0 2) d335 = true := rfl
private def d332_l2 : List DesubTree := d335 :: d332_l3
private theorem d332_l2_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 2 d332_l2 = true := checkDesubChildren_cons_of d335_ok d332_l3_ok
private def d336 : DesubTree := (DL 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2382 ((A0.setP 0 2).setS 0 1) d336 = true := rfl
private def d332_l1 : List DesubTree := d336 :: d332_l2
private theorem d332_l1_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 1 d332_l1 = true := checkDesubChildren_cons_of d336_ok d332_l2_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2382 ((A0.setP 0 2).setS 0 0) d337 = true := rfl
private def d332_l0 : List DesubTree := d337 :: d332_l1
private theorem d332_l0_ok : checkDesubChildren certSigmaS1Tbl st_2382 (A0.setP 0 2) 0 T 0 d332_l0 = true := checkDesubChildren_cons_of d337_ok d332_l1_ok
private def d332 : DesubTree := BS 0 d332_l0
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2382 (A0.setP 0 2) d332 = true := checkDesubTree_branchS_of rfl d332_l0_ok
private def d331_l2 : List DesubTree := d332 :: d331_tl
private theorem d331_l2_ok : checkDesubChildren certSigmaS1Tbl st_2382 A0 0 F 2 d331_l2 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d338 : DesubTree := (DR 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2382 (A0.setP 0 1) d338 = true := rfl
private def d331_l1 : List DesubTree := d338 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS1Tbl st_2382 A0 0 F 1 d331_l1 = true := checkDesubChildren_cons_of d338_ok d331_l2_ok
private def d339 : DesubTree := (DR 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2382 (A0.setP 0 0) d339 = true := rfl
private def d331_l0 : List DesubTree := d339 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS1Tbl st_2382 A0 0 F 0 d331_l0 = true := checkDesubChildren_cons_of d339_ok d331_l1_ok
private def d331 : DesubTree := BP 0 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2382 A0 d331 = true := checkDesubTree_branchP_of rfl d331_l0_ok
private theorem st_2382_ok : ∃ st mv, certSigmaS1Tbl.get 2382 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2382) (mv := MD d331) rfl (checkSigmaMove_desub_of rfl d331_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2383 sl6 = true := rfl

private def st_2385 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F])] 7)
private def d340_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d340_tl_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 8 d340_tl = true := rfl
private def d341_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d341_tl_ok : checkDesubChildren certSigmaS1Tbl st_2385 (A0.setS 0 7) 1 F 3 d341_tl = true := rfl
private def d342_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS1Tbl st_2385 ((A0.setS 0 7).setP 1 2) 1 T 0 d342_tl = true := rfl
private def d342 : DesubTree := BS 1 d342_tl
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2385 ((A0.setS 0 7).setP 1 2) d342 = true := checkDesubTree_branchS_of rfl d342_tl_ok
private def d341_l2 : List DesubTree := d342 :: d341_tl
private theorem d341_l2_ok : checkDesubChildren certSigmaS1Tbl st_2385 (A0.setS 0 7) 1 F 2 d341_l2 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d343 : DesubTree := (DG 2 1)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2385 ((A0.setS 0 7).setP 1 1) d343 = true := rfl
private def d341_l1 : List DesubTree := d343 :: d341_l2
private theorem d341_l1_ok : checkDesubChildren certSigmaS1Tbl st_2385 (A0.setS 0 7) 1 F 1 d341_l1 = true := checkDesubChildren_cons_of d343_ok d341_l2_ok
private def d344 : DesubTree := (DG 2 1)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2385 ((A0.setS 0 7).setP 1 0) d344 = true := rfl
private def d341_l0 : List DesubTree := d344 :: d341_l1
private theorem d341_l0_ok : checkDesubChildren certSigmaS1Tbl st_2385 (A0.setS 0 7) 1 F 0 d341_l0 = true := checkDesubChildren_cons_of d344_ok d341_l1_ok
private def d341 : DesubTree := BP 1 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 7) d341 = true := checkDesubTree_branchP_of rfl d341_l0_ok
private def d340_l7 : List DesubTree := d341 :: d340_tl
private theorem d340_l7_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 7 d340_l7 = true := checkDesubChildren_cons_of d341_ok d340_tl_ok
private def d345 : DesubTree := (DL 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 6) d345 = true := rfl
private def d340_l6 : List DesubTree := d345 :: d340_l7
private theorem d340_l6_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 6 d340_l6 = true := checkDesubChildren_cons_of d345_ok d340_l7_ok
private def d346 : DesubTree := (DL 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 5) d346 = true := rfl
private def d340_l5 : List DesubTree := d346 :: d340_l6
private theorem d340_l5_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 5 d340_l5 = true := checkDesubChildren_cons_of d346_ok d340_l6_ok
private def d347 : DesubTree := (DL 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 4) d347 = true := rfl
private def d340_l4 : List DesubTree := d347 :: d340_l5
private theorem d340_l4_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 4 d340_l4 = true := checkDesubChildren_cons_of d347_ok d340_l5_ok
private def d348 : DesubTree := (DL 0)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 3) d348 = true := rfl
private def d340_l3 : List DesubTree := d348 :: d340_l4
private theorem d340_l3_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 3 d340_l3 = true := checkDesubChildren_cons_of d348_ok d340_l4_ok
private def d349 : DesubTree := (DL 0)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 2) d349 = true := rfl
private def d340_l2 : List DesubTree := d349 :: d340_l3
private theorem d340_l2_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 2 d340_l2 = true := checkDesubChildren_cons_of d349_ok d340_l3_ok
private def d350 : DesubTree := (DL 0)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 1) d350 = true := rfl
private def d340_l1 : List DesubTree := d350 :: d340_l2
private theorem d340_l1_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 1 d340_l1 = true := checkDesubChildren_cons_of d350_ok d340_l2_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2385 (A0.setS 0 0) d351 = true := rfl
private def d340_l0 : List DesubTree := d351 :: d340_l1
private theorem d340_l0_ok : checkDesubChildren certSigmaS1Tbl st_2385 A0 0 T 0 d340_l0 = true := checkDesubChildren_cons_of d351_ok d340_l1_ok
private def d340 : DesubTree := BS 0 d340_l0
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2385 A0 d340 = true := checkDesubTree_branchS_of rfl d340_l0_ok
private theorem st_2385_ok : ∃ st mv, certSigmaS1Tbl.get 2385 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2385) (mv := MD d340) rfl (checkSigmaMove_desub_of rfl d340_ok)

private def st_2386 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d352_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d352_tl_ok : checkDesubChildren certSigmaS1Tbl st_2386 A0 0 T 0 d352_tl = true := rfl
private def d352 : DesubTree := BS 0 d352_tl
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2386 A0 d352 = true := checkDesubTree_branchS_of rfl d352_tl_ok
private theorem st_2386_ok : ∃ st mv, certSigmaS1Tbl.get 2386 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2386) (mv := MD d352) rfl (checkSigmaMove_desub_of rfl d352_ok)

private def st_2387 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 3)
private def d353_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d353_tl_ok : checkDesubChildren certSigmaS1Tbl st_2387 A0 0 T 0 d353_tl = true := rfl
private def d353 : DesubTree := BS 0 d353_tl
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2387 A0 d353 = true := checkDesubTree_branchS_of rfl d353_tl_ok
private theorem st_2387_ok : ∃ st mv, certSigmaS1Tbl.get 2387 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2387) (mv := MD d353) rfl (checkSigmaMove_desub_of rfl d353_ok)

private def st_2388 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F])] 7)
private def d354_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d354_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 A0 0 F 3 d354_tl = true := rfl
private def d355_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d355_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 8 d355_tl = true := rfl
private def d356_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d356_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 7) 1 F 3 d356_tl = true := rfl
private def d357_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d357_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d357_tl = true := rfl
private def d358 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d358 = true := rfl
private def d357_l4 : List DesubTree := d358 :: d357_tl
private theorem d357_l4_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d357_l4 = true := checkDesubChildren_cons_of d358_ok d357_tl_ok
private def d359 : DesubTree := (DL 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d359 = true := rfl
private def d357_l3 : List DesubTree := d359 :: d357_l4
private theorem d357_l3_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d357_l3 = true := checkDesubChildren_cons_of d359_ok d357_l4_ok
private def d360 : DesubTree := (DL 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d360 = true := rfl
private def d357_l2 : List DesubTree := d360 :: d357_l3
private theorem d357_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d357_l2 = true := checkDesubChildren_cons_of d360_ok d357_l3_ok
private def d361 : DesubTree := (DL 0)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d361 = true := rfl
private def d357_l1 : List DesubTree := d361 :: d357_l2
private theorem d357_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d357_l1 = true := checkDesubChildren_cons_of d361_ok d357_l2_ok
private def d362 : DesubTree := (DL 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d362 = true := rfl
private def d357_l0 : List DesubTree := d362 :: d357_l1
private theorem d357_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d357_l0 = true := checkDesubChildren_cons_of d362_ok d357_l1_ok
private def d357 : DesubTree := BS 0 d357_l0
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 2) d357 = true := checkDesubTree_branchS_of rfl d357_l0_ok
private def d356_l2 : List DesubTree := d357 :: d356_tl
private theorem d356_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 7) 1 F 2 d356_l2 = true := checkDesubChildren_cons_of d357_ok d356_tl_ok
private def d363 : DesubTree := (DR 4)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 1) d363 = true := rfl
private def d356_l1 : List DesubTree := d363 :: d356_l2
private theorem d356_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 7) 1 F 1 d356_l1 = true := checkDesubChildren_cons_of d363_ok d356_l2_ok
private def d364 : DesubTree := (DR 4)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 7).setP 1 0) d364 = true := rfl
private def d356_l0 : List DesubTree := d364 :: d356_l1
private theorem d356_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 7) 1 F 0 d356_l0 = true := checkDesubChildren_cons_of d364_ok d356_l1_ok
private def d356 : DesubTree := BP 1 d356_l0
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 7) d356 = true := checkDesubTree_branchP_of rfl d356_l0_ok
private def d355_l7 : List DesubTree := d356 :: d355_tl
private theorem d355_l7_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 7 d355_l7 = true := checkDesubChildren_cons_of d356_ok d355_tl_ok
private def d365 : DesubTree := (DG 2 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 6) d365 = true := rfl
private def d355_l6 : List DesubTree := d365 :: d355_l7
private theorem d355_l6_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 6 d355_l6 = true := checkDesubChildren_cons_of d365_ok d355_l7_ok
private def d366 : DesubTree := (DG 2 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 5) d366 = true := rfl
private def d355_l5 : List DesubTree := d366 :: d355_l6
private theorem d355_l5_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 5 d355_l5 = true := checkDesubChildren_cons_of d366_ok d355_l6_ok
private def d367_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d367_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 4) 1 F 3 d367_tl = true := rfl
private def d368_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d368_tl_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d368_tl = true := rfl
private def d369 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d369 = true := rfl
private def d368_l4 : List DesubTree := d369 :: d368_tl
private theorem d368_l4_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d368_l4 = true := checkDesubChildren_cons_of d369_ok d368_tl_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d370 = true := rfl
private def d368_l3 : List DesubTree := d370 :: d368_l4
private theorem d368_l3_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d368_l3 = true := checkDesubChildren_cons_of d370_ok d368_l4_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d371 = true := rfl
private def d368_l2 : List DesubTree := d371 :: d368_l3
private theorem d368_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d368_l2 = true := checkDesubChildren_cons_of d371_ok d368_l3_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d372 = true := rfl
private def d368_l1 : List DesubTree := d372 :: d368_l2
private theorem d368_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d368_l1 = true := checkDesubChildren_cons_of d372_ok d368_l2_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2388 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d373 = true := rfl
private def d368_l0 : List DesubTree := d373 :: d368_l1
private theorem d368_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d368_l0 = true := checkDesubChildren_cons_of d373_ok d368_l1_ok
private def d368 : DesubTree := BS 0 d368_l0
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 2) d368 = true := checkDesubTree_branchS_of rfl d368_l0_ok
private def d367_l2 : List DesubTree := d368 :: d367_tl
private theorem d367_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 4) 1 F 2 d367_l2 = true := checkDesubChildren_cons_of d368_ok d367_tl_ok
private def d374 : DesubTree := (DR 4)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 1) d374 = true := rfl
private def d367_l1 : List DesubTree := d374 :: d367_l2
private theorem d367_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 4) 1 F 1 d367_l1 = true := checkDesubChildren_cons_of d374_ok d367_l2_ok
private def d375 : DesubTree := (DR 4)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2388 (((A0.setP 0 2).setS 1 4).setP 1 0) d375 = true := rfl
private def d367_l0 : List DesubTree := d375 :: d367_l1
private theorem d367_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 4) 1 F 0 d367_l0 = true := checkDesubChildren_cons_of d375_ok d367_l1_ok
private def d367 : DesubTree := BP 1 d367_l0
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 4) d367 = true := checkDesubTree_branchP_of rfl d367_l0_ok
private def d355_l4 : List DesubTree := d367 :: d355_l5
private theorem d355_l4_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 4 d355_l4 = true := checkDesubChildren_cons_of d367_ok d355_l5_ok
private def d376 : DesubTree := (DG 2 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 3) d376 = true := rfl
private def d355_l3 : List DesubTree := d376 :: d355_l4
private theorem d355_l3_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 3 d355_l3 = true := checkDesubChildren_cons_of d376_ok d355_l4_ok
private def d377 : DesubTree := (DG 2 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 2) d377 = true := rfl
private def d355_l2 : List DesubTree := d377 :: d355_l3
private theorem d355_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 2 d355_l2 = true := checkDesubChildren_cons_of d377_ok d355_l3_ok
private def d378 : DesubTree := (DG 2 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 1) d378 = true := rfl
private def d355_l1 : List DesubTree := d378 :: d355_l2
private theorem d355_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 1 d355_l1 = true := checkDesubChildren_cons_of d378_ok d355_l2_ok
private def d379 : DesubTree := (DG 2 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2388 ((A0.setP 0 2).setS 1 0) d379 = true := rfl
private def d355_l0 : List DesubTree := d379 :: d355_l1
private theorem d355_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 (A0.setP 0 2) 1 T 0 d355_l0 = true := checkDesubChildren_cons_of d379_ok d355_l1_ok
private def d355 : DesubTree := BS 1 d355_l0
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2388 (A0.setP 0 2) d355 = true := checkDesubTree_branchS_of rfl d355_l0_ok
private def d354_l2 : List DesubTree := d355 :: d354_tl
private theorem d354_l2_ok : checkDesubChildren certSigmaS1Tbl st_2388 A0 0 F 2 d354_l2 = true := checkDesubChildren_cons_of d355_ok d354_tl_ok
private def d380 : DesubTree := (DR 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2388 (A0.setP 0 1) d380 = true := rfl
private def d354_l1 : List DesubTree := d380 :: d354_l2
private theorem d354_l1_ok : checkDesubChildren certSigmaS1Tbl st_2388 A0 0 F 1 d354_l1 = true := checkDesubChildren_cons_of d380_ok d354_l2_ok
private def d381 : DesubTree := (DR 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2388 (A0.setP 0 0) d381 = true := rfl
private def d354_l0 : List DesubTree := d381 :: d354_l1
private theorem d354_l0_ok : checkDesubChildren certSigmaS1Tbl st_2388 A0 0 F 0 d354_l0 = true := checkDesubChildren_cons_of d381_ok d354_l1_ok
private def d354 : DesubTree := BP 0 d354_l0
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2388 A0 d354 = true := checkDesubTree_branchP_of rfl d354_l0_ok
private theorem st_2388_ok : ∃ st mv, certSigmaS1Tbl.get 2388 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2388) (mv := MD d354) rfl (checkSigmaMove_desub_of rfl d354_ok)

private def st_2389 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d382_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl st_2389 A0 0 F 3 d382_tl = true := rfl
private def d383_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 5 d383_tl = true := rfl
private def d384 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2389 ((A0.setP 0 2).setS 0 4) d384 = true := rfl
private def d383_l4 : List DesubTree := d384 :: d383_tl
private theorem d383_l4_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 4 d383_l4 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DL 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2389 ((A0.setP 0 2).setS 0 3) d385 = true := rfl
private def d383_l3 : List DesubTree := d385 :: d383_l4
private theorem d383_l3_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 3 d383_l3 = true := checkDesubChildren_cons_of d385_ok d383_l4_ok
private def d386 : DesubTree := (DL 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2389 ((A0.setP 0 2).setS 0 2) d386 = true := rfl
private def d383_l2 : List DesubTree := d386 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 2 d383_l2 = true := checkDesubChildren_cons_of d386_ok d383_l3_ok
private def d387 : DesubTree := (DL 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2389 ((A0.setP 0 2).setS 0 1) d387 = true := rfl
private def d383_l1 : List DesubTree := d387 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 1 d383_l1 = true := checkDesubChildren_cons_of d387_ok d383_l2_ok
private def d388 : DesubTree := (DL 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2389 ((A0.setP 0 2).setS 0 0) d388 = true := rfl
private def d383_l0 : List DesubTree := d388 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS1Tbl st_2389 (A0.setP 0 2) 0 T 0 d383_l0 = true := checkDesubChildren_cons_of d388_ok d383_l1_ok
private def d383 : DesubTree := BS 0 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2389 (A0.setP 0 2) d383 = true := checkDesubTree_branchS_of rfl d383_l0_ok
private def d382_l2 : List DesubTree := d383 :: d382_tl
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl st_2389 A0 0 F 2 d382_l2 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d389 : DesubTree := (DR 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2389 (A0.setP 0 1) d389 = true := rfl
private def d382_l1 : List DesubTree := d389 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl st_2389 A0 0 F 1 d382_l1 = true := checkDesubChildren_cons_of d389_ok d382_l2_ok
private def d390 : DesubTree := (DR 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2389 (A0.setP 0 0) d390 = true := rfl
private def d382_l0 : List DesubTree := d390 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl st_2389 A0 0 F 0 d382_l0 = true := checkDesubChildren_cons_of d390_ok d382_l1_ok
private def d382 : DesubTree := BP 0 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2389 A0 d382 = true := checkDesubTree_branchP_of rfl d382_l0_ok
private theorem st_2389_ok : ∃ st mv, certSigmaS1Tbl.get 2389 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2389) (mv := MD d382) rfl (checkSigmaMove_desub_of rfl d382_ok)

private def st_2390 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d391_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS1Tbl st_2390 A0 0 F 3 d391_tl = true := rfl
private def d392_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 5 d392_tl = true := rfl
private def d393 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2390 ((A0.setP 0 2).setS 0 4) d393 = true := rfl
private def d392_l4 : List DesubTree := d393 :: d392_tl
private theorem d392_l4_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 4 d392_l4 = true := checkDesubChildren_cons_of d393_ok d392_tl_ok
private def d394 : DesubTree := (DL 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2390 ((A0.setP 0 2).setS 0 3) d394 = true := rfl
private def d392_l3 : List DesubTree := d394 :: d392_l4
private theorem d392_l3_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 3 d392_l3 = true := checkDesubChildren_cons_of d394_ok d392_l4_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2390 ((A0.setP 0 2).setS 0 2) d395 = true := rfl
private def d392_l2 : List DesubTree := d395 :: d392_l3
private theorem d392_l2_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 2 d392_l2 = true := checkDesubChildren_cons_of d395_ok d392_l3_ok
private def d396 : DesubTree := (DL 0)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2390 ((A0.setP 0 2).setS 0 1) d396 = true := rfl
private def d392_l1 : List DesubTree := d396 :: d392_l2
private theorem d392_l1_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 1 d392_l1 = true := checkDesubChildren_cons_of d396_ok d392_l2_ok
private def d397 : DesubTree := (DL 0)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2390 ((A0.setP 0 2).setS 0 0) d397 = true := rfl
private def d392_l0 : List DesubTree := d397 :: d392_l1
private theorem d392_l0_ok : checkDesubChildren certSigmaS1Tbl st_2390 (A0.setP 0 2) 0 T 0 d392_l0 = true := checkDesubChildren_cons_of d397_ok d392_l1_ok
private def d392 : DesubTree := BS 0 d392_l0
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2390 (A0.setP 0 2) d392 = true := checkDesubTree_branchS_of rfl d392_l0_ok
private def d391_l2 : List DesubTree := d392 :: d391_tl
private theorem d391_l2_ok : checkDesubChildren certSigmaS1Tbl st_2390 A0 0 F 2 d391_l2 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d398 : DesubTree := (DR 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2390 (A0.setP 0 1) d398 = true := rfl
private def d391_l1 : List DesubTree := d398 :: d391_l2
private theorem d391_l1_ok : checkDesubChildren certSigmaS1Tbl st_2390 A0 0 F 1 d391_l1 = true := checkDesubChildren_cons_of d398_ok d391_l2_ok
private def d399 : DesubTree := (DR 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2390 (A0.setP 0 0) d399 = true := rfl
private def d391_l0 : List DesubTree := d399 :: d391_l1
private theorem d391_l0_ok : checkDesubChildren certSigmaS1Tbl st_2390 A0 0 F 0 d391_l0 = true := checkDesubChildren_cons_of d399_ok d391_l1_ok
private def d391 : DesubTree := BP 0 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2390 A0 d391 = true := checkDesubTree_branchP_of rfl d391_l0_ok
private theorem st_2390_ok : ∃ st mv, certSigmaS1Tbl.get 2390 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2390) (mv := MD d391) rfl (checkSigmaMove_desub_of rfl d391_ok)

private def st_2391 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def d400_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d400_tl_ok : checkDesubChildren certSigmaS1Tbl st_2391 A0 0 F 3 d400_tl = true := rfl
private def d401_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d401_tl_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 5 d401_tl = true := rfl
private def d402 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2391 ((A0.setP 0 2).setS 0 4) d402 = true := rfl
private def d401_l4 : List DesubTree := d402 :: d401_tl
private theorem d401_l4_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 4 d401_l4 = true := checkDesubChildren_cons_of d402_ok d401_tl_ok
private def d403 : DesubTree := (DL 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2391 ((A0.setP 0 2).setS 0 3) d403 = true := rfl
private def d401_l3 : List DesubTree := d403 :: d401_l4
private theorem d401_l3_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 3 d401_l3 = true := checkDesubChildren_cons_of d403_ok d401_l4_ok
private def d404 : DesubTree := (DL 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2391 ((A0.setP 0 2).setS 0 2) d404 = true := rfl
private def d401_l2 : List DesubTree := d404 :: d401_l3
private theorem d401_l2_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 2 d401_l2 = true := checkDesubChildren_cons_of d404_ok d401_l3_ok
private def d405 : DesubTree := (DL 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2391 ((A0.setP 0 2).setS 0 1) d405 = true := rfl
private def d401_l1 : List DesubTree := d405 :: d401_l2
private theorem d401_l1_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 1 d401_l1 = true := checkDesubChildren_cons_of d405_ok d401_l2_ok
private def d406 : DesubTree := (DL 0)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2391 ((A0.setP 0 2).setS 0 0) d406 = true := rfl
private def d401_l0 : List DesubTree := d406 :: d401_l1
private theorem d401_l0_ok : checkDesubChildren certSigmaS1Tbl st_2391 (A0.setP 0 2) 0 T 0 d401_l0 = true := checkDesubChildren_cons_of d406_ok d401_l1_ok
private def d401 : DesubTree := BS 0 d401_l0
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2391 (A0.setP 0 2) d401 = true := checkDesubTree_branchS_of rfl d401_l0_ok
private def d400_l2 : List DesubTree := d401 :: d400_tl
private theorem d400_l2_ok : checkDesubChildren certSigmaS1Tbl st_2391 A0 0 F 2 d400_l2 = true := checkDesubChildren_cons_of d401_ok d400_tl_ok
private def d407 : DesubTree := (DR 0)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2391 (A0.setP 0 1) d407 = true := rfl
private def d400_l1 : List DesubTree := d407 :: d400_l2
private theorem d400_l1_ok : checkDesubChildren certSigmaS1Tbl st_2391 A0 0 F 1 d400_l1 = true := checkDesubChildren_cons_of d407_ok d400_l2_ok
private def d408 : DesubTree := (DR 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2391 (A0.setP 0 0) d408 = true := rfl
private def d400_l0 : List DesubTree := d408 :: d400_l1
private theorem d400_l0_ok : checkDesubChildren certSigmaS1Tbl st_2391 A0 0 F 0 d400_l0 = true := checkDesubChildren_cons_of d408_ok d400_l1_ok
private def d400 : DesubTree := BP 0 d400_l0
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2391 A0 d400 = true := checkDesubTree_branchP_of rfl d400_l0_ok
private theorem st_2391_ok : ∃ st mv, certSigmaS1Tbl.get 2391 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2391) (mv := MD d400) rfl (checkSigmaMove_desub_of rfl d400_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2392 sl7 = true := rfl

private def st_2393 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F])] 7)
private def d409_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d409_tl_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 7 d409_tl = true := rfl
private def d410_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d410_tl_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 5 d410_tl = true := rfl
private def d411_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 4) 1 T 0 d411_tl = true := rfl
private def d411 : DesubTree := BS 1 d411_tl
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 4) d411 = true := checkDesubTree_branchS_of rfl d411_tl_ok
private def d410_l4 : List DesubTree := d411 :: d410_tl
private theorem d410_l4_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 4 d410_l4 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d412 : DesubTree := (DG 2 1)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 3) d412 = true := rfl
private def d410_l3 : List DesubTree := d412 :: d410_l4
private theorem d410_l3_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 3 d410_l3 = true := checkDesubChildren_cons_of d412_ok d410_l4_ok
private def d413 : DesubTree := (DG 2 1)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 2) d413 = true := rfl
private def d410_l2 : List DesubTree := d413 :: d410_l3
private theorem d410_l2_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 2 d410_l2 = true := checkDesubChildren_cons_of d413_ok d410_l3_ok
private def d414 : DesubTree := (DG 2 1)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 1) d414 = true := rfl
private def d410_l1 : List DesubTree := d414 :: d410_l2
private theorem d410_l1_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 1 d410_l1 = true := checkDesubChildren_cons_of d414_ok d410_l2_ok
private def d415 : DesubTree := (DG 2 1)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2393 ((A0.setS 0 6).setP 1 0) d415 = true := rfl
private def d410_l0 : List DesubTree := d415 :: d410_l1
private theorem d410_l0_ok : checkDesubChildren certSigmaS1Tbl st_2393 (A0.setS 0 6) 1 F 0 d410_l0 = true := checkDesubChildren_cons_of d415_ok d410_l1_ok
private def d410 : DesubTree := BP 1 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 6) d410 = true := checkDesubTree_branchP_of rfl d410_l0_ok
private def d409_l6 : List DesubTree := d410 :: d409_tl
private theorem d409_l6_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 6 d409_l6 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 5) d416 = true := rfl
private def d409_l5 : List DesubTree := d416 :: d409_l6
private theorem d409_l5_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 5 d409_l5 = true := checkDesubChildren_cons_of d416_ok d409_l6_ok
private def d417 : DesubTree := (DL 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 4) d417 = true := rfl
private def d409_l4 : List DesubTree := d417 :: d409_l5
private theorem d409_l4_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 4 d409_l4 = true := checkDesubChildren_cons_of d417_ok d409_l5_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 3) d418 = true := rfl
private def d409_l3 : List DesubTree := d418 :: d409_l4
private theorem d409_l3_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 3 d409_l3 = true := checkDesubChildren_cons_of d418_ok d409_l4_ok
private def d419 : DesubTree := (DL 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 2) d419 = true := rfl
private def d409_l2 : List DesubTree := d419 :: d409_l3
private theorem d409_l2_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 2 d409_l2 = true := checkDesubChildren_cons_of d419_ok d409_l3_ok
private def d420 : DesubTree := (DL 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 1) d420 = true := rfl
private def d409_l1 : List DesubTree := d420 :: d409_l2
private theorem d409_l1_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 1 d409_l1 = true := checkDesubChildren_cons_of d420_ok d409_l2_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2393 (A0.setS 0 0) d421 = true := rfl
private def d409_l0 : List DesubTree := d421 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS1Tbl st_2393 A0 0 T 0 d409_l0 = true := checkDesubChildren_cons_of d421_ok d409_l1_ok
private def d409 : DesubTree := BS 0 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2393 A0 d409 = true := checkDesubTree_branchS_of rfl d409_l0_ok
private theorem st_2393_ok : ∃ st mv, certSigmaS1Tbl.get 2393 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2393) (mv := MD d409) rfl (checkSigmaMove_desub_of rfl d409_ok)

private def st_2394 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d422_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d422_tl_ok : checkDesubChildren certSigmaS1Tbl st_2394 A0 0 T 0 d422_tl = true := rfl
private def d422 : DesubTree := BS 0 d422_tl
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2394 A0 d422 = true := checkDesubTree_branchS_of rfl d422_tl_ok
private theorem st_2394_ok : ∃ st mv, certSigmaS1Tbl.get 2394 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2394) (mv := MD d422) rfl (checkSigmaMove_desub_of rfl d422_ok)

private def st_2395 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F])] 3)
private def d423_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d423_tl_ok : checkDesubChildren certSigmaS1Tbl st_2395 A0 0 T 0 d423_tl = true := rfl
private def d423 : DesubTree := BS 0 d423_tl
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2395 A0 d423 = true := checkDesubTree_branchS_of rfl d423_tl_ok
private theorem st_2395_ok : ∃ st mv, certSigmaS1Tbl.get 2395 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2395) (mv := MD d423) rfl (checkSigmaMove_desub_of rfl d423_ok)

private def st_2396 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F])] 7)
private def d424_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d424_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 A0 0 F 3 d424_tl = true := rfl
private def d425_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d425_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 8 d425_tl = true := rfl
private def d426_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d426_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 7) 1 F 3 d426_tl = true := rfl
private def d427_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d427_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d427_tl = true := rfl
private def d428 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d428 = true := rfl
private def d427_l4 : List DesubTree := d428 :: d427_tl
private theorem d427_l4_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d427_l4 = true := checkDesubChildren_cons_of d428_ok d427_tl_ok
private def d429 : DesubTree := (DL 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d429 = true := rfl
private def d427_l3 : List DesubTree := d429 :: d427_l4
private theorem d427_l3_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d427_l3 = true := checkDesubChildren_cons_of d429_ok d427_l4_ok
private def d430 : DesubTree := (DL 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d430 = true := rfl
private def d427_l2 : List DesubTree := d430 :: d427_l3
private theorem d427_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d427_l2 = true := checkDesubChildren_cons_of d430_ok d427_l3_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d431 = true := rfl
private def d427_l1 : List DesubTree := d431 :: d427_l2
private theorem d427_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d427_l1 = true := checkDesubChildren_cons_of d431_ok d427_l2_ok
private def d432 : DesubTree := (DL 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d432 = true := rfl
private def d427_l0 : List DesubTree := d432 :: d427_l1
private theorem d427_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d427_l0 = true := checkDesubChildren_cons_of d432_ok d427_l1_ok
private def d427 : DesubTree := BS 0 d427_l0
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 2) d427 = true := checkDesubTree_branchS_of rfl d427_l0_ok
private def d426_l2 : List DesubTree := d427 :: d426_tl
private theorem d426_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 7) 1 F 2 d426_l2 = true := checkDesubChildren_cons_of d427_ok d426_tl_ok
private def d433 : DesubTree := (DR 4)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 1) d433 = true := rfl
private def d426_l1 : List DesubTree := d433 :: d426_l2
private theorem d426_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 7) 1 F 1 d426_l1 = true := checkDesubChildren_cons_of d433_ok d426_l2_ok
private def d434 : DesubTree := (DR 4)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 7).setP 1 0) d434 = true := rfl
private def d426_l0 : List DesubTree := d434 :: d426_l1
private theorem d426_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 7) 1 F 0 d426_l0 = true := checkDesubChildren_cons_of d434_ok d426_l1_ok
private def d426 : DesubTree := BP 1 d426_l0
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 7) d426 = true := checkDesubTree_branchP_of rfl d426_l0_ok
private def d425_l7 : List DesubTree := d426 :: d425_tl
private theorem d425_l7_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 7 d425_l7 = true := checkDesubChildren_cons_of d426_ok d425_tl_ok
private def d435 : DesubTree := (DG 2 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 6) d435 = true := rfl
private def d425_l6 : List DesubTree := d435 :: d425_l7
private theorem d425_l6_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 6 d425_l6 = true := checkDesubChildren_cons_of d435_ok d425_l7_ok
private def d436 : DesubTree := (DG 2 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 5) d436 = true := rfl
private def d425_l5 : List DesubTree := d436 :: d425_l6
private theorem d425_l5_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 5 d425_l5 = true := checkDesubChildren_cons_of d436_ok d425_l6_ok
private def d437_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d437_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 4) 1 F 3 d437_tl = true := rfl
private def d438_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d438_tl_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d438_tl = true := rfl
private def d439 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d439 = true := rfl
private def d438_l4 : List DesubTree := d439 :: d438_tl
private theorem d438_l4_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d438_l4 = true := checkDesubChildren_cons_of d439_ok d438_tl_ok
private def d440 : DesubTree := (DL 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d440 = true := rfl
private def d438_l3 : List DesubTree := d440 :: d438_l4
private theorem d438_l3_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d438_l3 = true := checkDesubChildren_cons_of d440_ok d438_l4_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d441 = true := rfl
private def d438_l2 : List DesubTree := d441 :: d438_l3
private theorem d438_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d438_l2 = true := checkDesubChildren_cons_of d441_ok d438_l3_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d442 = true := rfl
private def d438_l1 : List DesubTree := d442 :: d438_l2
private theorem d438_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d438_l1 = true := checkDesubChildren_cons_of d442_ok d438_l2_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2396 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d443 = true := rfl
private def d438_l0 : List DesubTree := d443 :: d438_l1
private theorem d438_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d438_l0 = true := checkDesubChildren_cons_of d443_ok d438_l1_ok
private def d438 : DesubTree := BS 0 d438_l0
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 2) d438 = true := checkDesubTree_branchS_of rfl d438_l0_ok
private def d437_l2 : List DesubTree := d438 :: d437_tl
private theorem d437_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 4) 1 F 2 d437_l2 = true := checkDesubChildren_cons_of d438_ok d437_tl_ok
private def d444 : DesubTree := (DR 4)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 1) d444 = true := rfl
private def d437_l1 : List DesubTree := d444 :: d437_l2
private theorem d437_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 4) 1 F 1 d437_l1 = true := checkDesubChildren_cons_of d444_ok d437_l2_ok
private def d445 : DesubTree := (DR 4)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2396 (((A0.setP 0 2).setS 1 4).setP 1 0) d445 = true := rfl
private def d437_l0 : List DesubTree := d445 :: d437_l1
private theorem d437_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 4) 1 F 0 d437_l0 = true := checkDesubChildren_cons_of d445_ok d437_l1_ok
private def d437 : DesubTree := BP 1 d437_l0
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 4) d437 = true := checkDesubTree_branchP_of rfl d437_l0_ok
private def d425_l4 : List DesubTree := d437 :: d425_l5
private theorem d425_l4_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 4 d425_l4 = true := checkDesubChildren_cons_of d437_ok d425_l5_ok
private def d446 : DesubTree := (DG 2 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 3) d446 = true := rfl
private def d425_l3 : List DesubTree := d446 :: d425_l4
private theorem d425_l3_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 3 d425_l3 = true := checkDesubChildren_cons_of d446_ok d425_l4_ok
private def d447 : DesubTree := (DG 2 0)
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 2) d447 = true := rfl
private def d425_l2 : List DesubTree := d447 :: d425_l3
private theorem d425_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 2 d425_l2 = true := checkDesubChildren_cons_of d447_ok d425_l3_ok
private def d448 : DesubTree := (DG 2 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 1) d448 = true := rfl
private def d425_l1 : List DesubTree := d448 :: d425_l2
private theorem d425_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 1 d425_l1 = true := checkDesubChildren_cons_of d448_ok d425_l2_ok
private def d449 : DesubTree := (DG 2 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2396 ((A0.setP 0 2).setS 1 0) d449 = true := rfl
private def d425_l0 : List DesubTree := d449 :: d425_l1
private theorem d425_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 (A0.setP 0 2) 1 T 0 d425_l0 = true := checkDesubChildren_cons_of d449_ok d425_l1_ok
private def d425 : DesubTree := BS 1 d425_l0
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2396 (A0.setP 0 2) d425 = true := checkDesubTree_branchS_of rfl d425_l0_ok
private def d424_l2 : List DesubTree := d425 :: d424_tl
private theorem d424_l2_ok : checkDesubChildren certSigmaS1Tbl st_2396 A0 0 F 2 d424_l2 = true := checkDesubChildren_cons_of d425_ok d424_tl_ok
private def d450 : DesubTree := (DR 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2396 (A0.setP 0 1) d450 = true := rfl
private def d424_l1 : List DesubTree := d450 :: d424_l2
private theorem d424_l1_ok : checkDesubChildren certSigmaS1Tbl st_2396 A0 0 F 1 d424_l1 = true := checkDesubChildren_cons_of d450_ok d424_l2_ok
private def d451 : DesubTree := (DR 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2396 (A0.setP 0 0) d451 = true := rfl
private def d424_l0 : List DesubTree := d451 :: d424_l1
private theorem d424_l0_ok : checkDesubChildren certSigmaS1Tbl st_2396 A0 0 F 0 d424_l0 = true := checkDesubChildren_cons_of d451_ok d424_l1_ok
private def d424 : DesubTree := BP 0 d424_l0
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2396 A0 d424 = true := checkDesubTree_branchP_of rfl d424_l0_ok
private theorem st_2396_ok : ∃ st mv, certSigmaS1Tbl.get 2396 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2396) (mv := MD d424) rfl (checkSigmaMove_desub_of rfl d424_ok)

private def st_2397 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d452_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d452_tl_ok : checkDesubChildren certSigmaS1Tbl st_2397 A0 0 F 3 d452_tl = true := rfl
private def d453_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 5 d453_tl = true := rfl
private def d454 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2397 ((A0.setP 0 2).setS 0 4) d454 = true := rfl
private def d453_l4 : List DesubTree := d454 :: d453_tl
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 4 d453_l4 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2397 ((A0.setP 0 2).setS 0 3) d455 = true := rfl
private def d453_l3 : List DesubTree := d455 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 3 d453_l3 = true := checkDesubChildren_cons_of d455_ok d453_l4_ok
private def d456 : DesubTree := (DL 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2397 ((A0.setP 0 2).setS 0 2) d456 = true := rfl
private def d453_l2 : List DesubTree := d456 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 2 d453_l2 = true := checkDesubChildren_cons_of d456_ok d453_l3_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2397 ((A0.setP 0 2).setS 0 1) d457 = true := rfl
private def d453_l1 : List DesubTree := d457 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 1 d453_l1 = true := checkDesubChildren_cons_of d457_ok d453_l2_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2397 ((A0.setP 0 2).setS 0 0) d458 = true := rfl
private def d453_l0 : List DesubTree := d458 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl st_2397 (A0.setP 0 2) 0 T 0 d453_l0 = true := checkDesubChildren_cons_of d458_ok d453_l1_ok
private def d453 : DesubTree := BS 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2397 (A0.setP 0 2) d453 = true := checkDesubTree_branchS_of rfl d453_l0_ok
private def d452_l2 : List DesubTree := d453 :: d452_tl
private theorem d452_l2_ok : checkDesubChildren certSigmaS1Tbl st_2397 A0 0 F 2 d452_l2 = true := checkDesubChildren_cons_of d453_ok d452_tl_ok
private def d459 : DesubTree := (DR 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2397 (A0.setP 0 1) d459 = true := rfl
private def d452_l1 : List DesubTree := d459 :: d452_l2
private theorem d452_l1_ok : checkDesubChildren certSigmaS1Tbl st_2397 A0 0 F 1 d452_l1 = true := checkDesubChildren_cons_of d459_ok d452_l2_ok
private def d460 : DesubTree := (DR 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2397 (A0.setP 0 0) d460 = true := rfl
private def d452_l0 : List DesubTree := d460 :: d452_l1
private theorem d452_l0_ok : checkDesubChildren certSigmaS1Tbl st_2397 A0 0 F 0 d452_l0 = true := checkDesubChildren_cons_of d460_ok d452_l1_ok
private def d452 : DesubTree := BP 0 d452_l0
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2397 A0 d452 = true := checkDesubTree_branchP_of rfl d452_l0_ok
private theorem st_2397_ok : ∃ st mv, certSigmaS1Tbl.get 2397 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2397) (mv := MD d452) rfl (checkSigmaMove_desub_of rfl d452_ok)

private def st_2398 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d461_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d461_tl_ok : checkDesubChildren certSigmaS1Tbl st_2398 A0 0 F 3 d461_tl = true := rfl
private def d462_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 5 d462_tl = true := rfl
private def d463 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2398 ((A0.setP 0 2).setS 0 4) d463 = true := rfl
private def d462_l4 : List DesubTree := d463 :: d462_tl
private theorem d462_l4_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 4 d462_l4 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2398 ((A0.setP 0 2).setS 0 3) d464 = true := rfl
private def d462_l3 : List DesubTree := d464 :: d462_l4
private theorem d462_l3_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 3 d462_l3 = true := checkDesubChildren_cons_of d464_ok d462_l4_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2398 ((A0.setP 0 2).setS 0 2) d465 = true := rfl
private def d462_l2 : List DesubTree := d465 :: d462_l3
private theorem d462_l2_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 2 d462_l2 = true := checkDesubChildren_cons_of d465_ok d462_l3_ok
private def d466 : DesubTree := (DL 0)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2398 ((A0.setP 0 2).setS 0 1) d466 = true := rfl
private def d462_l1 : List DesubTree := d466 :: d462_l2
private theorem d462_l1_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 1 d462_l1 = true := checkDesubChildren_cons_of d466_ok d462_l2_ok
private def d467 : DesubTree := (DL 0)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2398 ((A0.setP 0 2).setS 0 0) d467 = true := rfl
private def d462_l0 : List DesubTree := d467 :: d462_l1
private theorem d462_l0_ok : checkDesubChildren certSigmaS1Tbl st_2398 (A0.setP 0 2) 0 T 0 d462_l0 = true := checkDesubChildren_cons_of d467_ok d462_l1_ok
private def d462 : DesubTree := BS 0 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2398 (A0.setP 0 2) d462 = true := checkDesubTree_branchS_of rfl d462_l0_ok
private def d461_l2 : List DesubTree := d462 :: d461_tl
private theorem d461_l2_ok : checkDesubChildren certSigmaS1Tbl st_2398 A0 0 F 2 d461_l2 = true := checkDesubChildren_cons_of d462_ok d461_tl_ok
private def d468 : DesubTree := (DR 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2398 (A0.setP 0 1) d468 = true := rfl
private def d461_l1 : List DesubTree := d468 :: d461_l2
private theorem d461_l1_ok : checkDesubChildren certSigmaS1Tbl st_2398 A0 0 F 1 d461_l1 = true := checkDesubChildren_cons_of d468_ok d461_l2_ok
private def d469 : DesubTree := (DR 0)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2398 (A0.setP 0 0) d469 = true := rfl
private def d461_l0 : List DesubTree := d469 :: d461_l1
private theorem d461_l0_ok : checkDesubChildren certSigmaS1Tbl st_2398 A0 0 F 0 d461_l0 = true := checkDesubChildren_cons_of d469_ok d461_l1_ok
private def d461 : DesubTree := BP 0 d461_l0
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2398 A0 d461 = true := checkDesubTree_branchP_of rfl d461_l0_ok
private theorem st_2398_ok : ∃ st mv, certSigmaS1Tbl.get 2398 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2398) (mv := MD d461) rfl (checkSigmaMove_desub_of rfl d461_ok)

private def st_2399 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d470_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl st_2399 A0 0 F 0 d470_tl = true := rfl
private def d470 : DesubTree := BP 0 d470_tl
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2399 A0 d470 = true := checkDesubTree_branchP_of rfl d470_tl_ok
private theorem st_2399_ok : ∃ st mv, certSigmaS1Tbl.get 2399 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2399) (mv := MD d470) rfl (checkSigmaMove_desub_of rfl d470_ok)

private def st_2400 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F])] 7)
private def d471_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d471_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 A0 0 F 3 d471_tl = true := rfl
private def d472_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d472_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 8 d472_tl = true := rfl
private def d473_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d473_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 7) 1 F 3 d473_tl = true := rfl
private def d474_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d474_tl = true := rfl
private def d475 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d475 = true := rfl
private def d474_l4 : List DesubTree := d475 :: d474_tl
private theorem d474_l4_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d474_l4 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (DL 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d476 = true := rfl
private def d474_l3 : List DesubTree := d476 :: d474_l4
private theorem d474_l3_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d474_l3 = true := checkDesubChildren_cons_of d476_ok d474_l4_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d477 = true := rfl
private def d474_l2 : List DesubTree := d477 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d474_l2 = true := checkDesubChildren_cons_of d477_ok d474_l3_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d478 = true := rfl
private def d474_l1 : List DesubTree := d478 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d474_l1 = true := checkDesubChildren_cons_of d478_ok d474_l2_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d479 = true := rfl
private def d474_l0 : List DesubTree := d479 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d474_l0 = true := checkDesubChildren_cons_of d479_ok d474_l1_ok
private def d474 : DesubTree := BS 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 2) d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private def d473_l2 : List DesubTree := d474 :: d473_tl
private theorem d473_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 7) 1 F 2 d473_l2 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d480 : DesubTree := (DR 4)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 1) d480 = true := rfl
private def d473_l1 : List DesubTree := d480 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 7) 1 F 1 d473_l1 = true := checkDesubChildren_cons_of d480_ok d473_l2_ok
private def d481 : DesubTree := (DR 4)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 7).setP 1 0) d481 = true := rfl
private def d473_l0 : List DesubTree := d481 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 7) 1 F 0 d473_l0 = true := checkDesubChildren_cons_of d481_ok d473_l1_ok
private def d473 : DesubTree := BP 1 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 7) d473 = true := checkDesubTree_branchP_of rfl d473_l0_ok
private def d472_l7 : List DesubTree := d473 :: d472_tl
private theorem d472_l7_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 7 d472_l7 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d482 : DesubTree := (DG 2 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 6) d482 = true := rfl
private def d472_l6 : List DesubTree := d482 :: d472_l7
private theorem d472_l6_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 6 d472_l6 = true := checkDesubChildren_cons_of d482_ok d472_l7_ok
private def d483 : DesubTree := (DG 2 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 5) d483 = true := rfl
private def d472_l5 : List DesubTree := d483 :: d472_l6
private theorem d472_l5_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 5 d472_l5 = true := checkDesubChildren_cons_of d483_ok d472_l6_ok
private def d484_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 4) 1 F 3 d484_tl = true := rfl
private def d485_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d485_tl = true := rfl
private def d486 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d486 = true := rfl
private def d485_l4 : List DesubTree := d486 :: d485_tl
private theorem d485_l4_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d485_l4 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d487 : DesubTree := (DL 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d487 = true := rfl
private def d485_l3 : List DesubTree := d487 :: d485_l4
private theorem d485_l3_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d485_l3 = true := checkDesubChildren_cons_of d487_ok d485_l4_ok
private def d488 : DesubTree := (DL 0)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d488 = true := rfl
private def d485_l2 : List DesubTree := d488 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d485_l2 = true := checkDesubChildren_cons_of d488_ok d485_l3_ok
private def d489 : DesubTree := (DL 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d489 = true := rfl
private def d485_l1 : List DesubTree := d489 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d485_l1 = true := checkDesubChildren_cons_of d489_ok d485_l2_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2400 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d490 = true := rfl
private def d485_l0 : List DesubTree := d490 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d485_l0 = true := checkDesubChildren_cons_of d490_ok d485_l1_ok
private def d485 : DesubTree := BS 0 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 2) d485 = true := checkDesubTree_branchS_of rfl d485_l0_ok
private def d484_l2 : List DesubTree := d485 :: d484_tl
private theorem d484_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 4) 1 F 2 d484_l2 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d491 : DesubTree := (DR 4)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 1) d491 = true := rfl
private def d484_l1 : List DesubTree := d491 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 4) 1 F 1 d484_l1 = true := checkDesubChildren_cons_of d491_ok d484_l2_ok
private def d492 : DesubTree := (DR 4)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2400 (((A0.setP 0 2).setS 1 4).setP 1 0) d492 = true := rfl
private def d484_l0 : List DesubTree := d492 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 4) 1 F 0 d484_l0 = true := checkDesubChildren_cons_of d492_ok d484_l1_ok
private def d484 : DesubTree := BP 1 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 4) d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private def d472_l4 : List DesubTree := d484 :: d472_l5
private theorem d472_l4_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 4 d472_l4 = true := checkDesubChildren_cons_of d484_ok d472_l5_ok
private def d493 : DesubTree := (DG 2 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 3) d493 = true := rfl
private def d472_l3 : List DesubTree := d493 :: d472_l4
private theorem d472_l3_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 3 d472_l3 = true := checkDesubChildren_cons_of d493_ok d472_l4_ok
private def d494 : DesubTree := (DG 2 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 2) d494 = true := rfl
private def d472_l2 : List DesubTree := d494 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 2 d472_l2 = true := checkDesubChildren_cons_of d494_ok d472_l3_ok
private def d495 : DesubTree := (DG 2 0)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 1) d495 = true := rfl
private def d472_l1 : List DesubTree := d495 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 1 d472_l1 = true := checkDesubChildren_cons_of d495_ok d472_l2_ok
private def d496 : DesubTree := (DG 2 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2400 ((A0.setP 0 2).setS 1 0) d496 = true := rfl
private def d472_l0 : List DesubTree := d496 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 (A0.setP 0 2) 1 T 0 d472_l0 = true := checkDesubChildren_cons_of d496_ok d472_l1_ok
private def d472 : DesubTree := BS 1 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2400 (A0.setP 0 2) d472 = true := checkDesubTree_branchS_of rfl d472_l0_ok
private def d471_l2 : List DesubTree := d472 :: d471_tl
private theorem d471_l2_ok : checkDesubChildren certSigmaS1Tbl st_2400 A0 0 F 2 d471_l2 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d497 : DesubTree := (DR 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2400 (A0.setP 0 1) d497 = true := rfl
private def d471_l1 : List DesubTree := d497 :: d471_l2
private theorem d471_l1_ok : checkDesubChildren certSigmaS1Tbl st_2400 A0 0 F 1 d471_l1 = true := checkDesubChildren_cons_of d497_ok d471_l2_ok
private def d498 : DesubTree := (DR 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2400 (A0.setP 0 0) d498 = true := rfl
private def d471_l0 : List DesubTree := d498 :: d471_l1
private theorem d471_l0_ok : checkDesubChildren certSigmaS1Tbl st_2400 A0 0 F 0 d471_l0 = true := checkDesubChildren_cons_of d498_ok d471_l1_ok
private def d471 : DesubTree := BP 0 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2400 A0 d471 = true := checkDesubTree_branchP_of rfl d471_l0_ok
private theorem st_2400_ok : ∃ st mv, certSigmaS1Tbl.get 2400 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2400) (mv := MD d471) rfl (checkSigmaMove_desub_of rfl d471_ok)

private def st_2401 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d499_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS1Tbl st_2401 A0 0 F 3 d499_tl = true := rfl
private def d500_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 5 d500_tl = true := rfl
private def d501 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2401 ((A0.setP 0 2).setS 0 4) d501 = true := rfl
private def d500_l4 : List DesubTree := d501 :: d500_tl
private theorem d500_l4_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 4 d500_l4 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2401 ((A0.setP 0 2).setS 0 3) d502 = true := rfl
private def d500_l3 : List DesubTree := d502 :: d500_l4
private theorem d500_l3_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 3 d500_l3 = true := checkDesubChildren_cons_of d502_ok d500_l4_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2401 ((A0.setP 0 2).setS 0 2) d503 = true := rfl
private def d500_l2 : List DesubTree := d503 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 2 d500_l2 = true := checkDesubChildren_cons_of d503_ok d500_l3_ok
private def d504 : DesubTree := (DL 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2401 ((A0.setP 0 2).setS 0 1) d504 = true := rfl
private def d500_l1 : List DesubTree := d504 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 1 d500_l1 = true := checkDesubChildren_cons_of d504_ok d500_l2_ok
private def d505 : DesubTree := (DL 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2401 ((A0.setP 0 2).setS 0 0) d505 = true := rfl
private def d500_l0 : List DesubTree := d505 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS1Tbl st_2401 (A0.setP 0 2) 0 T 0 d500_l0 = true := checkDesubChildren_cons_of d505_ok d500_l1_ok
private def d500 : DesubTree := BS 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2401 (A0.setP 0 2) d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def d499_l2 : List DesubTree := d500 :: d499_tl
private theorem d499_l2_ok : checkDesubChildren certSigmaS1Tbl st_2401 A0 0 F 2 d499_l2 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d506 : DesubTree := (DR 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2401 (A0.setP 0 1) d506 = true := rfl
private def d499_l1 : List DesubTree := d506 :: d499_l2
private theorem d499_l1_ok : checkDesubChildren certSigmaS1Tbl st_2401 A0 0 F 1 d499_l1 = true := checkDesubChildren_cons_of d506_ok d499_l2_ok
private def d507 : DesubTree := (DR 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2401 (A0.setP 0 0) d507 = true := rfl
private def d499_l0 : List DesubTree := d507 :: d499_l1
private theorem d499_l0_ok : checkDesubChildren certSigmaS1Tbl st_2401 A0 0 F 0 d499_l0 = true := checkDesubChildren_cons_of d507_ok d499_l1_ok
private def d499 : DesubTree := BP 0 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2401 A0 d499 = true := checkDesubTree_branchP_of rfl d499_l0_ok
private theorem st_2401_ok : ∃ st mv, certSigmaS1Tbl.get 2401 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2401) (mv := MD d499) rfl (checkSigmaMove_desub_of rfl d499_ok)

private def st_2402 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d508_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS1Tbl st_2402 A0 0 F 3 d508_tl = true := rfl
private def d509_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d509_tl_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 5 d509_tl = true := rfl
private def d510 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2402 ((A0.setP 0 2).setS 0 4) d510 = true := rfl
private def d509_l4 : List DesubTree := d510 :: d509_tl
private theorem d509_l4_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 4 d509_l4 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2402 ((A0.setP 0 2).setS 0 3) d511 = true := rfl
private def d509_l3 : List DesubTree := d511 :: d509_l4
private theorem d509_l3_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 3 d509_l3 = true := checkDesubChildren_cons_of d511_ok d509_l4_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2402 ((A0.setP 0 2).setS 0 2) d512 = true := rfl
private def d509_l2 : List DesubTree := d512 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 2 d509_l2 = true := checkDesubChildren_cons_of d512_ok d509_l3_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2402 ((A0.setP 0 2).setS 0 1) d513 = true := rfl
private def d509_l1 : List DesubTree := d513 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 1 d509_l1 = true := checkDesubChildren_cons_of d513_ok d509_l2_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2402 ((A0.setP 0 2).setS 0 0) d514 = true := rfl
private def d509_l0 : List DesubTree := d514 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS1Tbl st_2402 (A0.setP 0 2) 0 T 0 d509_l0 = true := checkDesubChildren_cons_of d514_ok d509_l1_ok
private def d509 : DesubTree := BS 0 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2402 (A0.setP 0 2) d509 = true := checkDesubTree_branchS_of rfl d509_l0_ok
private def d508_l2 : List DesubTree := d509 :: d508_tl
private theorem d508_l2_ok : checkDesubChildren certSigmaS1Tbl st_2402 A0 0 F 2 d508_l2 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d515 : DesubTree := (DR 0)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2402 (A0.setP 0 1) d515 = true := rfl
private def d508_l1 : List DesubTree := d515 :: d508_l2
private theorem d508_l1_ok : checkDesubChildren certSigmaS1Tbl st_2402 A0 0 F 1 d508_l1 = true := checkDesubChildren_cons_of d515_ok d508_l2_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2402 (A0.setP 0 0) d516 = true := rfl
private def d508_l0 : List DesubTree := d516 :: d508_l1
private theorem d508_l0_ok : checkDesubChildren certSigmaS1Tbl st_2402 A0 0 F 0 d508_l0 = true := checkDesubChildren_cons_of d516_ok d508_l1_ok
private def d508 : DesubTree := BP 0 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2402 A0 d508 = true := checkDesubTree_branchP_of rfl d508_l0_ok
private theorem st_2402_ok : ∃ st mv, certSigmaS1Tbl.get 2402 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2402) (mv := MD d508) rfl (checkSigmaMove_desub_of rfl d508_ok)

private def st_2403 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d517_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS1Tbl st_2403 A0 0 F 3 d517_tl = true := rfl
private def d518_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d518_tl_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 5 d518_tl = true := rfl
private def d519 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2403 ((A0.setP 0 2).setS 0 4) d519 = true := rfl
private def d518_l4 : List DesubTree := d519 :: d518_tl
private theorem d518_l4_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 4 d518_l4 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d520 : DesubTree := (DL 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2403 ((A0.setP 0 2).setS 0 3) d520 = true := rfl
private def d518_l3 : List DesubTree := d520 :: d518_l4
private theorem d518_l3_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 3 d518_l3 = true := checkDesubChildren_cons_of d520_ok d518_l4_ok
private def d521 : DesubTree := (DL 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2403 ((A0.setP 0 2).setS 0 2) d521 = true := rfl
private def d518_l2 : List DesubTree := d521 :: d518_l3
private theorem d518_l2_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 2 d518_l2 = true := checkDesubChildren_cons_of d521_ok d518_l3_ok
private def d522 : DesubTree := (DL 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2403 ((A0.setP 0 2).setS 0 1) d522 = true := rfl
private def d518_l1 : List DesubTree := d522 :: d518_l2
private theorem d518_l1_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 1 d518_l1 = true := checkDesubChildren_cons_of d522_ok d518_l2_ok
private def d523 : DesubTree := (DL 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2403 ((A0.setP 0 2).setS 0 0) d523 = true := rfl
private def d518_l0 : List DesubTree := d523 :: d518_l1
private theorem d518_l0_ok : checkDesubChildren certSigmaS1Tbl st_2403 (A0.setP 0 2) 0 T 0 d518_l0 = true := checkDesubChildren_cons_of d523_ok d518_l1_ok
private def d518 : DesubTree := BS 0 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2403 (A0.setP 0 2) d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private def d517_l2 : List DesubTree := d518 :: d517_tl
private theorem d517_l2_ok : checkDesubChildren certSigmaS1Tbl st_2403 A0 0 F 2 d517_l2 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d524 : DesubTree := (DR 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2403 (A0.setP 0 1) d524 = true := rfl
private def d517_l1 : List DesubTree := d524 :: d517_l2
private theorem d517_l1_ok : checkDesubChildren certSigmaS1Tbl st_2403 A0 0 F 1 d517_l1 = true := checkDesubChildren_cons_of d524_ok d517_l2_ok
private def d525 : DesubTree := (DR 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2403 (A0.setP 0 0) d525 = true := rfl
private def d517_l0 : List DesubTree := d525 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS1Tbl st_2403 A0 0 F 0 d517_l0 = true := checkDesubChildren_cons_of d525_ok d517_l1_ok
private def d517 : DesubTree := BP 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2403 A0 d517 = true := checkDesubTree_branchP_of rfl d517_l0_ok
private theorem st_2403_ok : ∃ st mv, certSigmaS1Tbl.get 2403 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2403) (mv := MD d517) rfl (checkSigmaMove_desub_of rfl d517_ok)

private def st_2404 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F])] 7)
private def d526_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 7 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 5 d527_tl = true := rfl
private def d528_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d528_tl_ok : checkDesubChildren certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 4) 1 T 0 d528_tl = true := rfl
private def d528 : DesubTree := BS 1 d528_tl
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 4) d528 = true := checkDesubTree_branchS_of rfl d528_tl_ok
private def d527_l4 : List DesubTree := d528 :: d527_tl
private theorem d527_l4_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 4 d527_l4 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DG 2 1)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 3) d529 = true := rfl
private def d527_l3 : List DesubTree := d529 :: d527_l4
private theorem d527_l3_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 3 d527_l3 = true := checkDesubChildren_cons_of d529_ok d527_l4_ok
private def d530 : DesubTree := (DG 2 1)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 2) d530 = true := rfl
private def d527_l2 : List DesubTree := d530 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 2 d527_l2 = true := checkDesubChildren_cons_of d530_ok d527_l3_ok
private def d531 : DesubTree := (DG 2 1)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 1) d531 = true := rfl
private def d527_l1 : List DesubTree := d531 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 1 d527_l1 = true := checkDesubChildren_cons_of d531_ok d527_l2_ok
private def d532 : DesubTree := (DG 2 1)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2404 ((A0.setS 0 6).setP 1 0) d532 = true := rfl
private def d527_l0 : List DesubTree := d532 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS1Tbl st_2404 (A0.setS 0 6) 1 F 0 d527_l0 = true := checkDesubChildren_cons_of d532_ok d527_l1_ok
private def d527 : DesubTree := BP 1 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 6) d527 = true := checkDesubTree_branchP_of rfl d527_l0_ok
private def d526_l6 : List DesubTree := d527 :: d526_tl
private theorem d526_l6_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 6 d526_l6 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d533 : DesubTree := (DL 0)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 5) d533 = true := rfl
private def d526_l5 : List DesubTree := d533 :: d526_l6
private theorem d526_l5_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 5 d526_l5 = true := checkDesubChildren_cons_of d533_ok d526_l6_ok
private def d534 : DesubTree := (DL 0)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 4) d534 = true := rfl
private def d526_l4 : List DesubTree := d534 :: d526_l5
private theorem d526_l4_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 4 d526_l4 = true := checkDesubChildren_cons_of d534_ok d526_l5_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 3) d535 = true := rfl
private def d526_l3 : List DesubTree := d535 :: d526_l4
private theorem d526_l3_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 3 d526_l3 = true := checkDesubChildren_cons_of d535_ok d526_l4_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 2) d536 = true := rfl
private def d526_l2 : List DesubTree := d536 :: d526_l3
private theorem d526_l2_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 2 d526_l2 = true := checkDesubChildren_cons_of d536_ok d526_l3_ok
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 1) d537 = true := rfl
private def d526_l1 : List DesubTree := d537 :: d526_l2
private theorem d526_l1_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 1 d526_l1 = true := checkDesubChildren_cons_of d537_ok d526_l2_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2404 (A0.setS 0 0) d538 = true := rfl
private def d526_l0 : List DesubTree := d538 :: d526_l1
private theorem d526_l0_ok : checkDesubChildren certSigmaS1Tbl st_2404 A0 0 T 0 d526_l0 = true := checkDesubChildren_cons_of d538_ok d526_l1_ok
private def d526 : DesubTree := BS 0 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2404 A0 d526 = true := checkDesubTree_branchS_of rfl d526_l0_ok
private theorem st_2404_ok : ∃ st mv, certSigmaS1Tbl.get 2404 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2404) (mv := MD d526) rfl (checkSigmaMove_desub_of rfl d526_ok)

private def st_2405 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d539_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS1Tbl st_2405 A0 0 T 0 d539_tl = true := rfl
private def d539 : DesubTree := BS 0 d539_tl
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2405 A0 d539 = true := checkDesubTree_branchS_of rfl d539_tl_ok
private theorem st_2405_ok : ∃ st mv, certSigmaS1Tbl.get 2405 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2405) (mv := MD d539) rfl (checkSigmaMove_desub_of rfl d539_ok)

private def st_2406 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 15)
private def d540_tl : List DesubTree := [(DR 0)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 8 d540_tl = true := rfl
private def d541_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d541_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 7 d541_tl = true := rfl
private def d542_tl : List DesubTree := [(DG 4 1)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 8 d542_tl = true := rfl
private def d543_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d543_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 7 d543_tl = true := rfl
private def d544_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 615 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 6) 1 F 0 d544_tl = true := rfl
private def d544 : DesubTree := BP 1 d544_tl
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 6) d544 = true := checkDesubTree_branchP_of rfl d544_tl_ok
private def d543_l6 : List DesubTree := d544 :: d543_tl
private theorem d543_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 6 d543_l6 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d545 : DesubTree := (DG 1 1)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 5) d545 = true := rfl
private def d543_l5 : List DesubTree := d545 :: d543_l6
private theorem d543_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 5 d543_l5 = true := checkDesubChildren_cons_of d545_ok d543_l6_ok
private def d546 : DesubTree := (DG 1 1)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 4) d546 = true := rfl
private def d543_l4 : List DesubTree := d546 :: d543_l5
private theorem d543_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 4 d543_l4 = true := checkDesubChildren_cons_of d546_ok d543_l5_ok
private def d547 : DesubTree := (DG 1 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 3) d547 = true := rfl
private def d543_l3 : List DesubTree := d547 :: d543_l4
private theorem d543_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 3 d543_l3 = true := checkDesubChildren_cons_of d547_ok d543_l4_ok
private def d548 : DesubTree := (DG 1 1)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 2) d548 = true := rfl
private def d543_l2 : List DesubTree := d548 :: d543_l3
private theorem d543_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 2 d543_l2 = true := checkDesubChildren_cons_of d548_ok d543_l3_ok
private def d549 : DesubTree := (DG 1 1)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 1) d549 = true := rfl
private def d543_l1 : List DesubTree := d549 :: d543_l2
private theorem d543_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 1 d543_l1 = true := checkDesubChildren_cons_of d549_ok d543_l2_ok
private def d550 : DesubTree := (DG 1 1)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 0) d550 = true := rfl
private def d543_l0 : List DesubTree := d550 :: d543_l1
private theorem d543_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 0 d543_l0 = true := checkDesubChildren_cons_of d550_ok d543_l1_ok
private def d543 : DesubTree := BS 0 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 7) d543 = true := checkDesubTree_branchS_of rfl d543_l0_ok
private def d542_l7 : List DesubTree := d543 :: d542_tl
private theorem d542_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 7 d542_l7 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d551 : DesubTree := (DG 4 1)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 6) d551 = true := rfl
private def d542_l6 : List DesubTree := d551 :: d542_l7
private theorem d542_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 6 d542_l6 = true := checkDesubChildren_cons_of d551_ok d542_l7_ok
private def d552 : DesubTree := (DG 4 1)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 5) d552 = true := rfl
private def d542_l5 : List DesubTree := d552 :: d542_l6
private theorem d542_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 5 d542_l5 = true := checkDesubChildren_cons_of d552_ok d542_l6_ok
private def d553 : DesubTree := (DG 4 1)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 4) d553 = true := rfl
private def d542_l4 : List DesubTree := d553 :: d542_l5
private theorem d542_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 4 d542_l4 = true := checkDesubChildren_cons_of d553_ok d542_l5_ok
private def d554 : DesubTree := (DG 4 1)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 3) d554 = true := rfl
private def d542_l3 : List DesubTree := d554 :: d542_l4
private theorem d542_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 3 d542_l3 = true := checkDesubChildren_cons_of d554_ok d542_l4_ok
private def d555 : DesubTree := (DG 4 1)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 2) d555 = true := rfl
private def d542_l2 : List DesubTree := d555 :: d542_l3
private theorem d542_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 2 d542_l2 = true := checkDesubChildren_cons_of d555_ok d542_l3_ok
private def d556 : DesubTree := (DG 4 1)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 1) d556 = true := rfl
private def d542_l1 : List DesubTree := d556 :: d542_l2
private theorem d542_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 1 d542_l1 = true := checkDesubChildren_cons_of d556_ok d542_l2_ok
private def d557 : DesubTree := (DG 4 1)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 7).setS 1 6).setP 2 0) d557 = true := rfl
private def d542_l0 : List DesubTree := d557 :: d542_l1
private theorem d542_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) 2 F 0 d542_l0 = true := checkDesubChildren_cons_of d557_ok d542_l1_ok
private def d542 : DesubTree := BP 2 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 6) d542 = true := checkDesubTree_branchP_of rfl d542_l0_ok
private def d541_l6 : List DesubTree := d542 :: d541_tl
private theorem d541_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 6 d541_l6 = true := checkDesubChildren_cons_of d542_ok d541_tl_ok
private def d558 : DesubTree := (DG 0 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 5) d558 = true := rfl
private def d541_l5 : List DesubTree := d558 :: d541_l6
private theorem d541_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 5 d541_l5 = true := checkDesubChildren_cons_of d558_ok d541_l6_ok
private def d559 : DesubTree := (DG 0 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 4) d559 = true := rfl
private def d541_l4 : List DesubTree := d559 :: d541_l5
private theorem d541_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 4 d541_l4 = true := checkDesubChildren_cons_of d559_ok d541_l5_ok
private def d560 : DesubTree := (DG 0 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 3) d560 = true := rfl
private def d541_l3 : List DesubTree := d560 :: d541_l4
private theorem d541_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 3 d541_l3 = true := checkDesubChildren_cons_of d560_ok d541_l4_ok
private def d561 : DesubTree := (DG 0 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 2) d561 = true := rfl
private def d541_l2 : List DesubTree := d561 :: d541_l3
private theorem d541_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 2 d541_l2 = true := checkDesubChildren_cons_of d561_ok d541_l3_ok
private def d562 : DesubTree := (DG 0 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 1) d562 = true := rfl
private def d541_l1 : List DesubTree := d562 :: d541_l2
private theorem d541_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 1 d541_l1 = true := checkDesubChildren_cons_of d562_ok d541_l2_ok
private def d563 : DesubTree := (DG 0 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 7).setS 1 0) d563 = true := rfl
private def d541_l0 : List DesubTree := d563 :: d541_l1
private theorem d541_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 7) 1 T 0 d541_l0 = true := checkDesubChildren_cons_of d563_ok d541_l1_ok
private def d541 : DesubTree := BS 1 d541_l0
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 7) d541 = true := checkDesubTree_branchS_of rfl d541_l0_ok
private def d540_l7 : List DesubTree := d541 :: d540_tl
private theorem d540_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 7 d540_l7 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d564_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d564_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 6) 1 T 3 d564_tl = true := rfl
private def d565_tl : List DesubTree := [(DG 4 1),(DG 4 1)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 7 d565_tl = true := rfl
private def d566_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 6) 0 T 3 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 6).setS 1 2).setP 2 6).setS 0 2) 1 F 0 d567_tl = true := rfl
private def d567 : DesubTree := BP 1 d567_tl
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 6).setS 1 2).setP 2 6).setS 0 2) d567 = true := checkDesubTree_branchP_of rfl d567_tl_ok
private def d566_l2 : List DesubTree := d567 :: d566_tl
private theorem d566_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 6) 0 T 2 d566_l2 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d568 : DesubTree := (DG 1 1)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 6).setS 1 2).setP 2 6).setS 0 1) d568 = true := rfl
private def d566_l1 : List DesubTree := d568 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 6) 0 T 1 d566_l1 = true := checkDesubChildren_cons_of d568_ok d566_l2_ok
private def d569 : DesubTree := (DG 1 1)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 6).setS 1 2).setP 2 6).setS 0 0) d569 = true := rfl
private def d566_l0 : List DesubTree := d569 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 6) 0 T 0 d566_l0 = true := checkDesubChildren_cons_of d569_ok d566_l1_ok
private def d566 : DesubTree := BS 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 6) d566 = true := checkDesubTree_branchS_of rfl d566_l0_ok
private def d565_l6 : List DesubTree := d566 :: d565_tl
private theorem d565_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 6 d565_l6 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d570 : DesubTree := (DG 4 1)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 5) d570 = true := rfl
private def d565_l5 : List DesubTree := d570 :: d565_l6
private theorem d565_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 5 d565_l5 = true := checkDesubChildren_cons_of d570_ok d565_l6_ok
private def d571 : DesubTree := (DG 4 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 4) d571 = true := rfl
private def d565_l4 : List DesubTree := d571 :: d565_l5
private theorem d565_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 4 d565_l4 = true := checkDesubChildren_cons_of d571_ok d565_l5_ok
private def d572 : DesubTree := (DG 4 1)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 3) d572 = true := rfl
private def d565_l3 : List DesubTree := d572 :: d565_l4
private theorem d565_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 3 d565_l3 = true := checkDesubChildren_cons_of d572_ok d565_l4_ok
private def d573 : DesubTree := (DG 4 1)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 2) d573 = true := rfl
private def d565_l2 : List DesubTree := d573 :: d565_l3
private theorem d565_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 2 d565_l2 = true := checkDesubChildren_cons_of d573_ok d565_l3_ok
private def d574 : DesubTree := (DG 4 1)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 1) d574 = true := rfl
private def d565_l1 : List DesubTree := d574 :: d565_l2
private theorem d565_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 1 d565_l1 = true := checkDesubChildren_cons_of d574_ok d565_l2_ok
private def d575 : DesubTree := (DG 4 1)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 6).setS 1 2).setP 2 0) d575 = true := rfl
private def d565_l0 : List DesubTree := d575 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) 2 F 0 d565_l0 = true := checkDesubChildren_cons_of d575_ok d565_l1_ok
private def d565 : DesubTree := BP 2 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 2) d565 = true := checkDesubTree_branchP_of rfl d565_l0_ok
private def d564_l2 : List DesubTree := d565 :: d564_tl
private theorem d564_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 6) 1 T 2 d564_l2 = true := checkDesubChildren_cons_of d565_ok d564_tl_ok
private def d576 : DesubTree := (DG 0 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 1) d576 = true := rfl
private def d564_l1 : List DesubTree := d576 :: d564_l2
private theorem d564_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 6) 1 T 1 d564_l1 = true := checkDesubChildren_cons_of d576_ok d564_l2_ok
private def d577 : DesubTree := (DG 0 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 6).setS 1 0) d577 = true := rfl
private def d564_l0 : List DesubTree := d577 :: d564_l1
private theorem d564_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 6) 1 T 0 d564_l0 = true := checkDesubChildren_cons_of d577_ok d564_l1_ok
private def d564 : DesubTree := BS 1 d564_l0
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 6) d564 = true := checkDesubTree_branchS_of rfl d564_l0_ok
private def d540_l6 : List DesubTree := d564 :: d540_l7
private theorem d540_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 6 d540_l6 = true := checkDesubChildren_cons_of d564_ok d540_l7_ok
private def d578 : DesubTree := (DR 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 5) d578 = true := rfl
private def d540_l5 : List DesubTree := d578 :: d540_l6
private theorem d540_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 5 d540_l5 = true := checkDesubChildren_cons_of d578_ok d540_l6_ok
private def d579 : DesubTree := (DR 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 4) d579 = true := rfl
private def d540_l4 : List DesubTree := d579 :: d540_l5
private theorem d540_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 4 d540_l4 = true := checkDesubChildren_cons_of d579_ok d540_l5_ok
private def d580_tl : List DesubTree := [(DG 0 0)]
private theorem d580_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 10 d580_tl = true := rfl
private def d581_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) 2 F 4 d581_tl = true := rfl
private def d582_tl : List DesubTree := [(DG 1 1)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 10 d582_tl = true := rfl
private def d583_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 9) 1 F 0 d583_tl = true := rfl
private def d583 : DesubTree := BP 1 d583_tl
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 9) d583 = true := checkDesubTree_branchP_of rfl d583_tl_ok
private def d582_l9 : List DesubTree := d583 :: d582_tl
private theorem d582_l9_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 9 d582_l9 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d584 : DesubTree := (DG 1 1)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 8) d584 = true := rfl
private def d582_l8 : List DesubTree := d584 :: d582_l9
private theorem d582_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 8 d582_l8 = true := checkDesubChildren_cons_of d584_ok d582_l9_ok
private def d585 : DesubTree := (DG 1 1)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 7) d585 = true := rfl
private def d582_l7 : List DesubTree := d585 :: d582_l8
private theorem d582_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 7 d582_l7 = true := checkDesubChildren_cons_of d585_ok d582_l8_ok
private def d586 : DesubTree := (DG 1 1)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 6) d586 = true := rfl
private def d582_l6 : List DesubTree := d586 :: d582_l7
private theorem d582_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 6 d582_l6 = true := checkDesubChildren_cons_of d586_ok d582_l7_ok
private def d587 : DesubTree := (DG 1 1)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 5) d587 = true := rfl
private def d582_l5 : List DesubTree := d587 :: d582_l6
private theorem d582_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 5 d582_l5 = true := checkDesubChildren_cons_of d587_ok d582_l6_ok
private def d588 : DesubTree := (DG 1 1)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 4) d588 = true := rfl
private def d582_l4 : List DesubTree := d588 :: d582_l5
private theorem d582_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 4 d582_l4 = true := checkDesubChildren_cons_of d588_ok d582_l5_ok
private def d589 : DesubTree := (DG 1 1)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 3) d589 = true := rfl
private def d582_l3 : List DesubTree := d589 :: d582_l4
private theorem d582_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 3 d582_l3 = true := checkDesubChildren_cons_of d589_ok d582_l4_ok
private def d590 : DesubTree := (DG 1 1)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 2) d590 = true := rfl
private def d582_l2 : List DesubTree := d590 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 2 d582_l2 = true := checkDesubChildren_cons_of d590_ok d582_l3_ok
private def d591 : DesubTree := (DG 1 1)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 1) d591 = true := rfl
private def d582_l1 : List DesubTree := d591 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 1 d582_l1 = true := checkDesubChildren_cons_of d591_ok d582_l2_ok
private def d592 : DesubTree := (DG 1 1)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 3).setS 1 9).setP 2 3).setS 0 0) d592 = true := rfl
private def d582_l0 : List DesubTree := d592 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) 0 T 0 d582_l0 = true := checkDesubChildren_cons_of d592_ok d582_l1_ok
private def d582 : DesubTree := BS 0 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 3) d582 = true := checkDesubTree_branchS_of rfl d582_l0_ok
private def d581_l3 : List DesubTree := d582 :: d581_tl
private theorem d581_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) 2 F 3 d581_l3 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d593 : DesubTree := (DG 4 1)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 2) d593 = true := rfl
private def d581_l2 : List DesubTree := d593 :: d581_l3
private theorem d581_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) 2 F 2 d581_l2 = true := checkDesubChildren_cons_of d593_ok d581_l3_ok
private def d594 : DesubTree := (DG 4 1)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 1) d594 = true := rfl
private def d581_l1 : List DesubTree := d594 :: d581_l2
private theorem d581_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) 2 F 1 d581_l1 = true := checkDesubChildren_cons_of d594_ok d581_l2_ok
private def d595 : DesubTree := (DG 4 1)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 3).setS 1 9).setP 2 0) d595 = true := rfl
private def d581_l0 : List DesubTree := d595 :: d581_l1
private theorem d581_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) 2 F 0 d581_l0 = true := checkDesubChildren_cons_of d595_ok d581_l1_ok
private def d581 : DesubTree := BP 2 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 9) d581 = true := checkDesubTree_branchP_of rfl d581_l0_ok
private def d580_l9 : List DesubTree := d581 :: d580_tl
private theorem d580_l9_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 9 d580_l9 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d596 : DesubTree := (DG 0 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 8) d596 = true := rfl
private def d580_l8 : List DesubTree := d596 :: d580_l9
private theorem d580_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 8 d580_l8 = true := checkDesubChildren_cons_of d596_ok d580_l9_ok
private def d597 : DesubTree := (DG 0 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 7) d597 = true := rfl
private def d580_l7 : List DesubTree := d597 :: d580_l8
private theorem d580_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 7 d580_l7 = true := checkDesubChildren_cons_of d597_ok d580_l8_ok
private def d598 : DesubTree := (DG 0 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 6) d598 = true := rfl
private def d580_l6 : List DesubTree := d598 :: d580_l7
private theorem d580_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 6 d580_l6 = true := checkDesubChildren_cons_of d598_ok d580_l7_ok
private def d599 : DesubTree := (DG 0 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 5) d599 = true := rfl
private def d580_l5 : List DesubTree := d599 :: d580_l6
private theorem d580_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 5 d580_l5 = true := checkDesubChildren_cons_of d599_ok d580_l6_ok
private def d600 : DesubTree := (DG 0 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 4) d600 = true := rfl
private def d580_l4 : List DesubTree := d600 :: d580_l5
private theorem d580_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 4 d580_l4 = true := checkDesubChildren_cons_of d600_ok d580_l5_ok
private def d601 : DesubTree := (DG 0 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 3) d601 = true := rfl
private def d580_l3 : List DesubTree := d601 :: d580_l4
private theorem d580_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 3 d580_l3 = true := checkDesubChildren_cons_of d601_ok d580_l4_ok
private def d602 : DesubTree := (DG 0 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 2) d602 = true := rfl
private def d580_l2 : List DesubTree := d602 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 2 d580_l2 = true := checkDesubChildren_cons_of d602_ok d580_l3_ok
private def d603 : DesubTree := (DG 0 0)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 1) d603 = true := rfl
private def d580_l1 : List DesubTree := d603 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 1 d580_l1 = true := checkDesubChildren_cons_of d603_ok d580_l2_ok
private def d604 : DesubTree := (DG 0 0)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 3).setS 1 0) d604 = true := rfl
private def d580_l0 : List DesubTree := d604 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 3) 1 T 0 d580_l0 = true := checkDesubChildren_cons_of d604_ok d580_l1_ok
private def d580 : DesubTree := BS 1 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 3) d580 = true := checkDesubTree_branchS_of rfl d580_l0_ok
private def d540_l3 : List DesubTree := d580 :: d540_l4
private theorem d540_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 3 d540_l3 = true := checkDesubChildren_cons_of d580_ok d540_l4_ok
private def d605 : DesubTree := (DR 0)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 2) d605 = true := rfl
private def d540_l2 : List DesubTree := d605 :: d540_l3
private theorem d540_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 2 d540_l2 = true := checkDesubChildren_cons_of d605_ok d540_l3_ok
private def d606_tl : List DesubTree := []
private theorem d606_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 11 d606_tl = true := rfl
private def d607_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 10) 2 F 2 d607_tl = true := rfl
private def d608_tl : List DesubTree := []
private theorem d608_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 11 d608_tl = true := rfl
private def d609_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10) 1 F 2 d609_tl = true := rfl
private def d610_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 9 d610_tl = true := rfl
private def d611 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 8) d611 = true := rfl
private def d610_l8 : List DesubTree := d611 :: d610_tl
private theorem d610_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 8 d610_l8 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (DG 1 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 7) d612 = true := rfl
private def d610_l7 : List DesubTree := d612 :: d610_l8
private theorem d610_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 7 d610_l7 = true := checkDesubChildren_cons_of d612_ok d610_l8_ok
private def d613 : DesubTree := (DG 1 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 6) d613 = true := rfl
private def d610_l6 : List DesubTree := d613 :: d610_l7
private theorem d610_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 6 d610_l6 = true := checkDesubChildren_cons_of d613_ok d610_l7_ok
private def d614 : DesubTree := (DG 1 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 5) d614 = true := rfl
private def d610_l5 : List DesubTree := d614 :: d610_l6
private theorem d610_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 5 d610_l5 = true := checkDesubChildren_cons_of d614_ok d610_l6_ok
private def d615 : DesubTree := (DG 1 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 4) d615 = true := rfl
private def d610_l4 : List DesubTree := d615 :: d610_l5
private theorem d610_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 4 d610_l4 = true := checkDesubChildren_cons_of d615_ok d610_l5_ok
private def d616 : DesubTree := (DG 1 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 3) d616 = true := rfl
private def d610_l3 : List DesubTree := d616 :: d610_l4
private theorem d610_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 3 d610_l3 = true := checkDesubChildren_cons_of d616_ok d610_l4_ok
private def d617 : DesubTree := (DG 1 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 2) d617 = true := rfl
private def d610_l2 : List DesubTree := d617 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 2 d610_l2 = true := checkDesubChildren_cons_of d617_ok d610_l3_ok
private def d618 : DesubTree := (DG 1 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 1) d618 = true := rfl
private def d610_l1 : List DesubTree := d618 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 1 d610_l1 = true := checkDesubChildren_cons_of d618_ok d610_l2_ok
private def d619 : DesubTree := (DG 1 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1).setS 2 0) d619 = true := rfl
private def d610_l0 : List DesubTree := d619 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) 2 T 0 d610_l0 = true := checkDesubChildren_cons_of d619_ok d610_l1_ok
private def d610 : DesubTree := BS 2 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 1) d610 = true := checkDesubTree_branchS_of rfl d610_l0_ok
private def d609_l1 : List DesubTree := d610 :: d609_tl
private theorem d609_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10) 1 F 1 d609_l1 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d620 : DesubTree := (DG 0 1)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10).setP 1 0) d620 = true := rfl
private def d609_l0 : List DesubTree := d620 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10) 1 F 0 d609_l0 = true := checkDesubChildren_cons_of d620_ok d609_l1_ok
private def d609 : DesubTree := BP 1 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 10) d609 = true := checkDesubTree_branchP_of rfl d609_l0_ok
private def d608_l10 : List DesubTree := d609 :: d608_tl
private theorem d608_l10_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 10 d608_l10 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d621 : DesubTree := (DG 1 1)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 9) d621 = true := rfl
private def d608_l9 : List DesubTree := d621 :: d608_l10
private theorem d608_l9_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d608_l9 = true := checkDesubChildren_cons_of d621_ok d608_l10_ok
private def d622_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) 1 F 2 d622_tl = true := rfl
private def d623_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d623_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 9 d623_tl = true := rfl
private def d624 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 8) d624 = true := rfl
private def d623_l8 : List DesubTree := d624 :: d623_tl
private theorem d623_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 8 d623_l8 = true := checkDesubChildren_cons_of d624_ok d623_tl_ok
private def d625 : DesubTree := (DG 1 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 7) d625 = true := rfl
private def d623_l7 : List DesubTree := d625 :: d623_l8
private theorem d623_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 7 d623_l7 = true := checkDesubChildren_cons_of d625_ok d623_l8_ok
private def d626 : DesubTree := (DG 1 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 6) d626 = true := rfl
private def d623_l6 : List DesubTree := d626 :: d623_l7
private theorem d623_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 6 d623_l6 = true := checkDesubChildren_cons_of d626_ok d623_l7_ok
private def d627 : DesubTree := (DG 1 0)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 5) d627 = true := rfl
private def d623_l5 : List DesubTree := d627 :: d623_l6
private theorem d623_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 5 d623_l5 = true := checkDesubChildren_cons_of d627_ok d623_l6_ok
private def d628 : DesubTree := (DG 1 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 4) d628 = true := rfl
private def d623_l4 : List DesubTree := d628 :: d623_l5
private theorem d623_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 4 d623_l4 = true := checkDesubChildren_cons_of d628_ok d623_l5_ok
private def d629 : DesubTree := (DG 1 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 3) d629 = true := rfl
private def d623_l3 : List DesubTree := d629 :: d623_l4
private theorem d623_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 3 d623_l3 = true := checkDesubChildren_cons_of d629_ok d623_l4_ok
private def d630 : DesubTree := (DG 1 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 2) d630 = true := rfl
private def d623_l2 : List DesubTree := d630 :: d623_l3
private theorem d623_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 2 d623_l2 = true := checkDesubChildren_cons_of d630_ok d623_l3_ok
private def d631 : DesubTree := (DG 1 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 1) d631 = true := rfl
private def d623_l1 : List DesubTree := d631 :: d623_l2
private theorem d623_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 1 d623_l1 = true := checkDesubChildren_cons_of d631_ok d623_l2_ok
private def d632 : DesubTree := (DG 1 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1).setS 2 0) d632 = true := rfl
private def d623_l0 : List DesubTree := d632 :: d623_l1
private theorem d623_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) 2 T 0 d623_l0 = true := checkDesubChildren_cons_of d632_ok d623_l1_ok
private def d623 : DesubTree := BS 2 d623_l0
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 1) d623 = true := checkDesubTree_branchS_of rfl d623_l0_ok
private def d622_l1 : List DesubTree := d623 :: d622_tl
private theorem d622_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) 1 F 1 d622_l1 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d633 : DesubTree := (DG 0 1)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8).setP 1 0) d633 = true := rfl
private def d622_l0 : List DesubTree := d633 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) 1 F 0 d622_l0 = true := checkDesubChildren_cons_of d633_ok d622_l1_ok
private def d622 : DesubTree := BP 1 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private def d608_l8 : List DesubTree := d622 :: d608_l9
private theorem d608_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d608_l8 = true := checkDesubChildren_cons_of d622_ok d608_l9_ok
private def d634 : DesubTree := (DG 1 1)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d634 = true := rfl
private def d608_l7 : List DesubTree := d634 :: d608_l8
private theorem d608_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d608_l7 = true := checkDesubChildren_cons_of d634_ok d608_l8_ok
private def d635 : DesubTree := (DG 1 1)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d635 = true := rfl
private def d608_l6 : List DesubTree := d635 :: d608_l7
private theorem d608_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d608_l6 = true := checkDesubChildren_cons_of d635_ok d608_l7_ok
private def d636 : DesubTree := (DG 1 1)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d636 = true := rfl
private def d608_l5 : List DesubTree := d636 :: d608_l6
private theorem d608_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d608_l5 = true := checkDesubChildren_cons_of d636_ok d608_l6_ok
private def d637 : DesubTree := (DG 1 1)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d637 = true := rfl
private def d608_l4 : List DesubTree := d637 :: d608_l5
private theorem d608_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d637_ok d608_l5_ok
private def d638 : DesubTree := (DG 1 1)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d638 = true := rfl
private def d608_l3 : List DesubTree := d638 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d638_ok d608_l4_ok
private def d639 : DesubTree := (DG 1 1)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d639 = true := rfl
private def d608_l2 : List DesubTree := d639 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d639_ok d608_l3_ok
private def d640 : DesubTree := (DG 1 1)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d640 = true := rfl
private def d608_l1 : List DesubTree := d640 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d640_ok d608_l2_ok
private def d641 : DesubTree := (DG 1 1)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d641 = true := rfl
private def d608_l0 : List DesubTree := d641 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d641_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 1) d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def d607_l1 : List DesubTree := d608 :: d607_tl
private theorem d607_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 10) 2 F 1 d607_l1 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d642 : DesubTree := (DG 4 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 10).setP 2 0) d642 = true := rfl
private def d607_l0 : List DesubTree := d642 :: d607_l1
private theorem d607_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 10) 2 F 0 d607_l0 = true := checkDesubChildren_cons_of d642_ok d607_l1_ok
private def d607 : DesubTree := BP 2 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 10) d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private def d606_l10 : List DesubTree := d607 :: d606_tl
private theorem d606_l10_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 10 d606_l10 = true := checkDesubChildren_cons_of d607_ok d606_tl_ok
private def d643 : DesubTree := (DG 0 0)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 9) d643 = true := rfl
private def d606_l9 : List DesubTree := d643 :: d606_l10
private theorem d606_l9_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 9 d606_l9 = true := checkDesubChildren_cons_of d643_ok d606_l10_ok
private def d644_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 8) 2 F 2 d644_tl = true := rfl
private def d645_tl : List DesubTree := []
private theorem d645_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 11 d645_tl = true := rfl
private def d646_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d646_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10) 1 F 2 d646_tl = true := rfl
private def d647_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 9 d647_tl = true := rfl
private def d648 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 8) d648 = true := rfl
private def d647_l8 : List DesubTree := d648 :: d647_tl
private theorem d647_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 8 d647_l8 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DG 1 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 7) d649 = true := rfl
private def d647_l7 : List DesubTree := d649 :: d647_l8
private theorem d647_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 7 d647_l7 = true := checkDesubChildren_cons_of d649_ok d647_l8_ok
private def d650 : DesubTree := (DG 1 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 6) d650 = true := rfl
private def d647_l6 : List DesubTree := d650 :: d647_l7
private theorem d647_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 6 d647_l6 = true := checkDesubChildren_cons_of d650_ok d647_l7_ok
private def d651 : DesubTree := (DG 1 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 5) d651 = true := rfl
private def d647_l5 : List DesubTree := d651 :: d647_l6
private theorem d647_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 5 d647_l5 = true := checkDesubChildren_cons_of d651_ok d647_l6_ok
private def d652 : DesubTree := (DG 1 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 4) d652 = true := rfl
private def d647_l4 : List DesubTree := d652 :: d647_l5
private theorem d647_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 4 d647_l4 = true := checkDesubChildren_cons_of d652_ok d647_l5_ok
private def d653 : DesubTree := (DG 1 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 3) d653 = true := rfl
private def d647_l3 : List DesubTree := d653 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 3 d647_l3 = true := checkDesubChildren_cons_of d653_ok d647_l4_ok
private def d654 : DesubTree := (DG 1 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 2) d654 = true := rfl
private def d647_l2 : List DesubTree := d654 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 2 d647_l2 = true := checkDesubChildren_cons_of d654_ok d647_l3_ok
private def d655 : DesubTree := (DG 1 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 1) d655 = true := rfl
private def d647_l1 : List DesubTree := d655 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 1 d647_l1 = true := checkDesubChildren_cons_of d655_ok d647_l2_ok
private def d656 : DesubTree := (DG 1 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1).setS 2 0) d656 = true := rfl
private def d647_l0 : List DesubTree := d656 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) 2 T 0 d647_l0 = true := checkDesubChildren_cons_of d656_ok d647_l1_ok
private def d647 : DesubTree := BS 2 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 1) d647 = true := checkDesubTree_branchS_of rfl d647_l0_ok
private def d646_l1 : List DesubTree := d647 :: d646_tl
private theorem d646_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10) 1 F 1 d646_l1 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d657 : DesubTree := (DG 0 1)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10).setP 1 0) d657 = true := rfl
private def d646_l0 : List DesubTree := d657 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10) 1 F 0 d646_l0 = true := checkDesubChildren_cons_of d657_ok d646_l1_ok
private def d646 : DesubTree := BP 1 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 10) d646 = true := checkDesubTree_branchP_of rfl d646_l0_ok
private def d645_l10 : List DesubTree := d646 :: d645_tl
private theorem d645_l10_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 10 d645_l10 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d658 : DesubTree := (DG 1 1)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 9) d658 = true := rfl
private def d645_l9 : List DesubTree := d658 :: d645_l10
private theorem d645_l9_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d645_l9 = true := checkDesubChildren_cons_of d658_ok d645_l10_ok
private def d659_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d659_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) 1 F 2 d659_tl = true := rfl
private def d660_tl : List DesubTree := [(DG 1 0),(BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d660_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 9 d660_tl = true := rfl
private def d661 : DesubTree := (BP 3 [(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 8) d661 = true := rfl
private def d660_l8 : List DesubTree := d661 :: d660_tl
private theorem d660_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 8 d660_l8 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d662 : DesubTree := (DG 1 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 7) d662 = true := rfl
private def d660_l7 : List DesubTree := d662 :: d660_l8
private theorem d660_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 7 d660_l7 = true := checkDesubChildren_cons_of d662_ok d660_l8_ok
private def d663 : DesubTree := (DG 1 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 6) d663 = true := rfl
private def d660_l6 : List DesubTree := d663 :: d660_l7
private theorem d660_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 6 d660_l6 = true := checkDesubChildren_cons_of d663_ok d660_l7_ok
private def d664 : DesubTree := (DG 1 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 5) d664 = true := rfl
private def d660_l5 : List DesubTree := d664 :: d660_l6
private theorem d660_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 5 d660_l5 = true := checkDesubChildren_cons_of d664_ok d660_l6_ok
private def d665 : DesubTree := (DG 1 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 4) d665 = true := rfl
private def d660_l4 : List DesubTree := d665 :: d660_l5
private theorem d660_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 4 d660_l4 = true := checkDesubChildren_cons_of d665_ok d660_l5_ok
private def d666 : DesubTree := (DG 1 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 3) d666 = true := rfl
private def d660_l3 : List DesubTree := d666 :: d660_l4
private theorem d660_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 3 d660_l3 = true := checkDesubChildren_cons_of d666_ok d660_l4_ok
private def d667 : DesubTree := (DG 1 0)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 2) d667 = true := rfl
private def d660_l2 : List DesubTree := d667 :: d660_l3
private theorem d660_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 2 d660_l2 = true := checkDesubChildren_cons_of d667_ok d660_l3_ok
private def d668 : DesubTree := (DG 1 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 1) d668 = true := rfl
private def d660_l1 : List DesubTree := d668 :: d660_l2
private theorem d660_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 1 d660_l1 = true := checkDesubChildren_cons_of d668_ok d660_l2_ok
private def d669 : DesubTree := (DG 1 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1).setS 2 0) d669 = true := rfl
private def d660_l0 : List DesubTree := d669 :: d660_l1
private theorem d660_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) 2 T 0 d660_l0 = true := checkDesubChildren_cons_of d669_ok d660_l1_ok
private def d660 : DesubTree := BS 2 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 1) d660 = true := checkDesubTree_branchS_of rfl d660_l0_ok
private def d659_l1 : List DesubTree := d660 :: d659_tl
private theorem d659_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) 1 F 1 d659_l1 = true := checkDesubChildren_cons_of d660_ok d659_tl_ok
private def d670 : DesubTree := (DG 0 1)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8).setP 1 0) d670 = true := rfl
private def d659_l0 : List DesubTree := d670 :: d659_l1
private theorem d659_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) 1 F 0 d659_l0 = true := checkDesubChildren_cons_of d670_ok d659_l1_ok
private def d659 : DesubTree := BP 1 d659_l0
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d659 = true := checkDesubTree_branchP_of rfl d659_l0_ok
private def d645_l8 : List DesubTree := d659 :: d645_l9
private theorem d645_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d645_l8 = true := checkDesubChildren_cons_of d659_ok d645_l9_ok
private def d671 : DesubTree := (DG 1 1)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d671 = true := rfl
private def d645_l7 : List DesubTree := d671 :: d645_l8
private theorem d645_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d645_l7 = true := checkDesubChildren_cons_of d671_ok d645_l8_ok
private def d672 : DesubTree := (DG 1 1)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d672 = true := rfl
private def d645_l6 : List DesubTree := d672 :: d645_l7
private theorem d645_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d645_l6 = true := checkDesubChildren_cons_of d672_ok d645_l7_ok
private def d673 : DesubTree := (DG 1 1)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d673 = true := rfl
private def d645_l5 : List DesubTree := d673 :: d645_l6
private theorem d645_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d645_l5 = true := checkDesubChildren_cons_of d673_ok d645_l6_ok
private def d674 : DesubTree := (DG 1 1)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d674 = true := rfl
private def d645_l4 : List DesubTree := d674 :: d645_l5
private theorem d645_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d645_l4 = true := checkDesubChildren_cons_of d674_ok d645_l5_ok
private def d675 : DesubTree := (DG 1 1)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d675 = true := rfl
private def d645_l3 : List DesubTree := d675 :: d645_l4
private theorem d645_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d645_l3 = true := checkDesubChildren_cons_of d675_ok d645_l4_ok
private def d676 : DesubTree := (DG 1 1)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d676 = true := rfl
private def d645_l2 : List DesubTree := d676 :: d645_l3
private theorem d645_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d645_l2 = true := checkDesubChildren_cons_of d676_ok d645_l3_ok
private def d677 : DesubTree := (DG 1 1)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d677 = true := rfl
private def d645_l1 : List DesubTree := d677 :: d645_l2
private theorem d645_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d645_l1 = true := checkDesubChildren_cons_of d677_ok d645_l2_ok
private def d678 : DesubTree := (DG 1 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d678 = true := rfl
private def d645_l0 : List DesubTree := d678 :: d645_l1
private theorem d645_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d645_l0 = true := checkDesubChildren_cons_of d678_ok d645_l1_ok
private def d645 : DesubTree := BS 0 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 1) d645 = true := checkDesubTree_branchS_of rfl d645_l0_ok
private def d644_l1 : List DesubTree := d645 :: d644_tl
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 8) 2 F 1 d644_l1 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d679 : DesubTree := (DG 4 1)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 1).setS 1 8).setP 2 0) d679 = true := rfl
private def d644_l0 : List DesubTree := d679 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 8) 2 F 0 d644_l0 = true := checkDesubChildren_cons_of d679_ok d644_l1_ok
private def d644 : DesubTree := BP 2 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 8) d644 = true := checkDesubTree_branchP_of rfl d644_l0_ok
private def d606_l8 : List DesubTree := d644 :: d606_l9
private theorem d606_l8_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 8 d606_l8 = true := checkDesubChildren_cons_of d644_ok d606_l9_ok
private def d680 : DesubTree := (DG 0 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 7) d680 = true := rfl
private def d606_l7 : List DesubTree := d680 :: d606_l8
private theorem d606_l7_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 7 d606_l7 = true := checkDesubChildren_cons_of d680_ok d606_l8_ok
private def d681 : DesubTree := (DG 0 0)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 6) d681 = true := rfl
private def d606_l6 : List DesubTree := d681 :: d606_l7
private theorem d606_l6_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 6 d606_l6 = true := checkDesubChildren_cons_of d681_ok d606_l7_ok
private def d682 : DesubTree := (DG 0 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 5) d682 = true := rfl
private def d606_l5 : List DesubTree := d682 :: d606_l6
private theorem d606_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 5 d606_l5 = true := checkDesubChildren_cons_of d682_ok d606_l6_ok
private def d683 : DesubTree := (DG 0 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 4) d683 = true := rfl
private def d606_l4 : List DesubTree := d683 :: d606_l5
private theorem d606_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 4 d606_l4 = true := checkDesubChildren_cons_of d683_ok d606_l5_ok
private def d684 : DesubTree := (DG 0 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 3) d684 = true := rfl
private def d606_l3 : List DesubTree := d684 :: d606_l4
private theorem d606_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 3 d606_l3 = true := checkDesubChildren_cons_of d684_ok d606_l4_ok
private def d685 : DesubTree := (DG 0 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 2) d685 = true := rfl
private def d606_l2 : List DesubTree := d685 :: d606_l3
private theorem d606_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 2 d606_l2 = true := checkDesubChildren_cons_of d685_ok d606_l3_ok
private def d686 : DesubTree := (DG 0 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 1) d686 = true := rfl
private def d606_l1 : List DesubTree := d686 :: d606_l2
private theorem d606_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 1 d606_l1 = true := checkDesubChildren_cons_of d686_ok d606_l2_ok
private def d687 : DesubTree := (DG 0 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 1).setS 1 0) d687 = true := rfl
private def d606_l0 : List DesubTree := d687 :: d606_l1
private theorem d606_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 1) 1 T 0 d606_l0 = true := checkDesubChildren_cons_of d687_ok d606_l1_ok
private def d606 : DesubTree := BS 1 d606_l0
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 1) d606 = true := checkDesubTree_branchS_of rfl d606_l0_ok
private def d540_l1 : List DesubTree := d606 :: d540_l2
private theorem d540_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 1 d540_l1 = true := checkDesubChildren_cons_of d606_ok d540_l2_ok
private def d688_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d688_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 6 d688_tl = true := rfl
private def d689_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d689_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 5) 2 F 1 d689_tl = true := rfl
private def d690_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 6 d690_tl = true := rfl
private def d691_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5) 1 F 1 d691_tl = true := rfl
private def d692_tl : List DesubTree := [(DG 1 0),(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) 2 T 4 d692_tl = true := rfl
private def d693 : DesubTree := (BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0).setS 2 3) d693 = true := rfl
private def d692_l3 : List DesubTree := d693 :: d692_tl
private theorem d692_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) 2 T 3 d692_l3 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d694 : DesubTree := (DG 1 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0).setS 2 2) d694 = true := rfl
private def d692_l2 : List DesubTree := d694 :: d692_l3
private theorem d692_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) 2 T 2 d692_l2 = true := checkDesubChildren_cons_of d694_ok d692_l3_ok
private def d695 : DesubTree := (DG 1 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0).setS 2 1) d695 = true := rfl
private def d692_l1 : List DesubTree := d695 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) 2 T 1 d692_l1 = true := checkDesubChildren_cons_of d695_ok d692_l2_ok
private def d696 : DesubTree := (DG 1 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0).setS 2 0) d696 = true := rfl
private def d692_l0 : List DesubTree := d696 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) 2 T 0 d692_l0 = true := checkDesubChildren_cons_of d696_ok d692_l1_ok
private def d692 : DesubTree := BS 2 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5).setP 1 0) d692 = true := checkDesubTree_branchS_of rfl d692_l0_ok
private def d691_l0 : List DesubTree := d692 :: d691_tl
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5) 1 F 0 d691_l0 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d691 : DesubTree := BP 1 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 5) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d690_l5 : List DesubTree := d691 :: d690_tl
private theorem d690_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 5 d690_l5 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d697 : DesubTree := (DG 1 1)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 4) d697 = true := rfl
private def d690_l4 : List DesubTree := d697 :: d690_l5
private theorem d690_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d690_l4 = true := checkDesubChildren_cons_of d697_ok d690_l5_ok
private def d698_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) 1 F 1 d698_tl = true := rfl
private def d699_tl : List DesubTree := [(DG 1 0),(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d699_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) 2 T 4 d699_tl = true := rfl
private def d700 : DesubTree := (BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0).setS 2 3) d700 = true := rfl
private def d699_l3 : List DesubTree := d700 :: d699_tl
private theorem d699_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) 2 T 3 d699_l3 = true := checkDesubChildren_cons_of d700_ok d699_tl_ok
private def d701 : DesubTree := (DG 1 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0).setS 2 2) d701 = true := rfl
private def d699_l2 : List DesubTree := d701 :: d699_l3
private theorem d699_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) 2 T 2 d699_l2 = true := checkDesubChildren_cons_of d701_ok d699_l3_ok
private def d702 : DesubTree := (DG 1 0)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0).setS 2 1) d702 = true := rfl
private def d699_l1 : List DesubTree := d702 :: d699_l2
private theorem d699_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) 2 T 1 d699_l1 = true := checkDesubChildren_cons_of d702_ok d699_l2_ok
private def d703 : DesubTree := (DG 1 0)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0).setS 2 0) d703 = true := rfl
private def d699_l0 : List DesubTree := d703 :: d699_l1
private theorem d699_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) 2 T 0 d699_l0 = true := checkDesubChildren_cons_of d703_ok d699_l1_ok
private def d699 : DesubTree := BS 2 d699_l0
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3).setP 1 0) d699 = true := checkDesubTree_branchS_of rfl d699_l0_ok
private def d698_l0 : List DesubTree := d699 :: d698_tl
private theorem d698_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) 1 F 0 d698_l0 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d698 : DesubTree := BP 1 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d698 = true := checkDesubTree_branchP_of rfl d698_l0_ok
private def d690_l3 : List DesubTree := d698 :: d690_l4
private theorem d690_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d690_l3 = true := checkDesubChildren_cons_of d698_ok d690_l4_ok
private def d704 : DesubTree := (DG 1 1)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d704 = true := rfl
private def d690_l2 : List DesubTree := d704 :: d690_l3
private theorem d690_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d690_l2 = true := checkDesubChildren_cons_of d704_ok d690_l3_ok
private def d705 : DesubTree := (DG 1 1)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d705 = true := rfl
private def d690_l1 : List DesubTree := d705 :: d690_l2
private theorem d690_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d690_l1 = true := checkDesubChildren_cons_of d705_ok d690_l2_ok
private def d706 : DesubTree := (DG 1 1)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d706 = true := rfl
private def d690_l0 : List DesubTree := d706 :: d690_l1
private theorem d690_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d690_l0 = true := checkDesubChildren_cons_of d706_ok d690_l1_ok
private def d690 : DesubTree := BS 0 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 5).setP 2 0) d690 = true := checkDesubTree_branchS_of rfl d690_l0_ok
private def d689_l0 : List DesubTree := d690 :: d689_tl
private theorem d689_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 5) 2 F 0 d689_l0 = true := checkDesubChildren_cons_of d690_ok d689_tl_ok
private def d689 : DesubTree := BP 2 d689_l0
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 5) d689 = true := checkDesubTree_branchP_of rfl d689_l0_ok
private def d688_l5 : List DesubTree := d689 :: d688_tl
private theorem d688_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 5 d688_l5 = true := checkDesubChildren_cons_of d689_ok d688_tl_ok
private def d707 : DesubTree := (DG 0 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 4) d707 = true := rfl
private def d688_l4 : List DesubTree := d707 :: d688_l5
private theorem d688_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 4 d688_l4 = true := checkDesubChildren_cons_of d707_ok d688_l5_ok
private def d708_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d708_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 3) 2 F 1 d708_tl = true := rfl
private def d709_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 6 d709_tl = true := rfl
private def d710_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5) 1 F 1 d710_tl = true := rfl
private def d711_tl : List DesubTree := [(DG 1 0),(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) 2 T 4 d711_tl = true := rfl
private def d712 : DesubTree := (BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0).setS 2 3) d712 = true := rfl
private def d711_l3 : List DesubTree := d712 :: d711_tl
private theorem d711_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) 2 T 3 d711_l3 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d713 : DesubTree := (DG 1 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0).setS 2 2) d713 = true := rfl
private def d711_l2 : List DesubTree := d713 :: d711_l3
private theorem d711_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) 2 T 2 d711_l2 = true := checkDesubChildren_cons_of d713_ok d711_l3_ok
private def d714 : DesubTree := (DG 1 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0).setS 2 1) d714 = true := rfl
private def d711_l1 : List DesubTree := d714 :: d711_l2
private theorem d711_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) 2 T 1 d711_l1 = true := checkDesubChildren_cons_of d714_ok d711_l2_ok
private def d715 : DesubTree := (DG 1 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0).setS 2 0) d715 = true := rfl
private def d711_l0 : List DesubTree := d715 :: d711_l1
private theorem d711_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) 2 T 0 d711_l0 = true := checkDesubChildren_cons_of d715_ok d711_l1_ok
private def d711 : DesubTree := BS 2 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5).setP 1 0) d711 = true := checkDesubTree_branchS_of rfl d711_l0_ok
private def d710_l0 : List DesubTree := d711 :: d710_tl
private theorem d710_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5) 1 F 0 d710_l0 = true := checkDesubChildren_cons_of d711_ok d710_tl_ok
private def d710 : DesubTree := BP 1 d710_l0
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 5) d710 = true := checkDesubTree_branchP_of rfl d710_l0_ok
private def d709_l5 : List DesubTree := d710 :: d709_tl
private theorem d709_l5_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 5 d709_l5 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d716 : DesubTree := (DG 1 1)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 4) d716 = true := rfl
private def d709_l4 : List DesubTree := d716 :: d709_l5
private theorem d709_l4_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d709_l4 = true := checkDesubChildren_cons_of d716_ok d709_l5_ok
private def d717_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) 1 F 1 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DG 1 0),(BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) 2 T 4 d718_tl = true := rfl
private def d719 : DesubTree := (BP 3 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0).setS 2 3) d719 = true := rfl
private def d718_l3 : List DesubTree := d719 :: d718_tl
private theorem d718_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) 2 T 3 d718_l3 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DG 1 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0).setS 2 2) d720 = true := rfl
private def d718_l2 : List DesubTree := d720 :: d718_l3
private theorem d718_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) 2 T 2 d718_l2 = true := checkDesubChildren_cons_of d720_ok d718_l3_ok
private def d721 : DesubTree := (DG 1 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0).setS 2 1) d721 = true := rfl
private def d718_l1 : List DesubTree := d721 :: d718_l2
private theorem d718_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) 2 T 1 d718_l1 = true := checkDesubChildren_cons_of d721_ok d718_l2_ok
private def d722 : DesubTree := (DG 1 0)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0).setS 2 0) d722 = true := rfl
private def d718_l0 : List DesubTree := d722 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) 2 T 0 d718_l0 = true := checkDesubChildren_cons_of d722_ok d718_l1_ok
private def d718 : DesubTree := BS 2 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2406 (((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3).setP 1 0) d718 = true := checkDesubTree_branchS_of rfl d718_l0_ok
private def d717_l0 : List DesubTree := d718 :: d717_tl
private theorem d717_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) 1 F 0 d717_l0 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d717 : DesubTree := BP 1 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d717 = true := checkDesubTree_branchP_of rfl d717_l0_ok
private def d709_l3 : List DesubTree := d717 :: d709_l4
private theorem d709_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d709_l3 = true := checkDesubChildren_cons_of d717_ok d709_l4_ok
private def d723 : DesubTree := (DG 1 1)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d723 = true := rfl
private def d709_l2 : List DesubTree := d723 :: d709_l3
private theorem d709_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d709_l2 = true := checkDesubChildren_cons_of d723_ok d709_l3_ok
private def d724 : DesubTree := (DG 1 1)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d724 = true := rfl
private def d709_l1 : List DesubTree := d724 :: d709_l2
private theorem d709_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d709_l1 = true := checkDesubChildren_cons_of d724_ok d709_l2_ok
private def d725 : DesubTree := (DG 1 1)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2406 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d725 = true := rfl
private def d709_l0 : List DesubTree := d725 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d709_l0 = true := checkDesubChildren_cons_of d725_ok d709_l1_ok
private def d709 : DesubTree := BS 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2406 (((A0.setP 0 0).setS 1 3).setP 2 0) d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private def d708_l0 : List DesubTree := d709 :: d708_tl
private theorem d708_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 3) 2 F 0 d708_l0 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d708 : DesubTree := BP 2 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 3) d708 = true := checkDesubTree_branchP_of rfl d708_l0_ok
private def d688_l3 : List DesubTree := d708 :: d688_l4
private theorem d688_l3_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 3 d688_l3 = true := checkDesubChildren_cons_of d708_ok d688_l4_ok
private def d726 : DesubTree := (DG 0 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 2) d726 = true := rfl
private def d688_l2 : List DesubTree := d726 :: d688_l3
private theorem d688_l2_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 2 d688_l2 = true := checkDesubChildren_cons_of d726_ok d688_l3_ok
private def d727 : DesubTree := (DG 0 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 1) d727 = true := rfl
private def d688_l1 : List DesubTree := d727 :: d688_l2
private theorem d688_l1_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 1 d688_l1 = true := checkDesubChildren_cons_of d727_ok d688_l2_ok
private def d728 : DesubTree := (DG 0 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2406 ((A0.setP 0 0).setS 1 0) d728 = true := rfl
private def d688_l0 : List DesubTree := d728 :: d688_l1
private theorem d688_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 (A0.setP 0 0) 1 T 0 d688_l0 = true := checkDesubChildren_cons_of d728_ok d688_l1_ok
private def d688 : DesubTree := BS 1 d688_l0
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2406 (A0.setP 0 0) d688 = true := checkDesubTree_branchS_of rfl d688_l0_ok
private def d540_l0 : List DesubTree := d688 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS1Tbl st_2406 A0 0 F 0 d540_l0 = true := checkDesubChildren_cons_of d688_ok d540_l1_ok
private def d540 : DesubTree := BP 0 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2406 A0 d540 = true := checkDesubTree_branchP_of rfl d540_l0_ok
private theorem st_2406_ok : ∃ st mv, certSigmaS1Tbl.get 2406 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2406) (mv := MD d540) rfl (checkSigmaMove_desub_of rfl d540_ok)

private def st_2407 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d729_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 7 d729_tl = true := rfl
private def d730 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 6) d730 = true := rfl
private def d729_l6 : List DesubTree := d730 :: d729_tl
private theorem d729_l6_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 6 d729_l6 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DR 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 5) d731 = true := rfl
private def d729_l5 : List DesubTree := d731 :: d729_l6
private theorem d729_l5_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 5 d729_l5 = true := checkDesubChildren_cons_of d731_ok d729_l6_ok
private def d732 : DesubTree := (DR 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 4) d732 = true := rfl
private def d729_l4 : List DesubTree := d732 :: d729_l5
private theorem d729_l4_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 4 d729_l4 = true := checkDesubChildren_cons_of d732_ok d729_l5_ok
private def d733 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 3) d733 = true := rfl
private def d729_l3 : List DesubTree := d733 :: d729_l4
private theorem d729_l3_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 3 d729_l3 = true := checkDesubChildren_cons_of d733_ok d729_l4_ok
private def d734 : DesubTree := (DR 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 2) d734 = true := rfl
private def d729_l2 : List DesubTree := d734 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 2 d729_l2 = true := checkDesubChildren_cons_of d734_ok d729_l3_ok
private def d735_tl : List DesubTree := []
private theorem d735_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 11 d735_tl = true := rfl
private def d736_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d736_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 10) 2 F 2 d736_tl = true := rfl
private def d737_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d737_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d737_tl = true := rfl
private def d738 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d738 = true := rfl
private def d737_l8 : List DesubTree := d738 :: d737_tl
private theorem d737_l8_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d737_l8 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d739 = true := rfl
private def d737_l7 : List DesubTree := d739 :: d737_l8
private theorem d737_l7_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d737_l7 = true := checkDesubChildren_cons_of d739_ok d737_l8_ok
private def d740 : DesubTree := (DG 0 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d740 = true := rfl
private def d737_l6 : List DesubTree := d740 :: d737_l7
private theorem d737_l6_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d737_l6 = true := checkDesubChildren_cons_of d740_ok d737_l7_ok
private def d741 : DesubTree := (DG 0 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d741 = true := rfl
private def d737_l5 : List DesubTree := d741 :: d737_l6
private theorem d737_l5_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d737_l5 = true := checkDesubChildren_cons_of d741_ok d737_l6_ok
private def d742 : DesubTree := (DG 0 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d742 = true := rfl
private def d737_l4 : List DesubTree := d742 :: d737_l5
private theorem d737_l4_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d737_l4 = true := checkDesubChildren_cons_of d742_ok d737_l5_ok
private def d743 : DesubTree := (DG 0 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d743 = true := rfl
private def d737_l3 : List DesubTree := d743 :: d737_l4
private theorem d737_l3_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d737_l3 = true := checkDesubChildren_cons_of d743_ok d737_l4_ok
private def d744 : DesubTree := (DG 0 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d744 = true := rfl
private def d737_l2 : List DesubTree := d744 :: d737_l3
private theorem d737_l2_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d737_l2 = true := checkDesubChildren_cons_of d744_ok d737_l3_ok
private def d745 : DesubTree := (DG 0 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d745 = true := rfl
private def d737_l1 : List DesubTree := d745 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d737_l1 = true := checkDesubChildren_cons_of d745_ok d737_l2_ok
private def d746 : DesubTree := (DG 0 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d746 = true := rfl
private def d737_l0 : List DesubTree := d746 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d737_l0 = true := checkDesubChildren_cons_of d746_ok d737_l1_ok
private def d737 : DesubTree := BS 0 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 1) d737 = true := checkDesubTree_branchS_of rfl d737_l0_ok
private def d736_l1 : List DesubTree := d737 :: d736_tl
private theorem d736_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 10) 2 F 1 d736_l1 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d747 : DesubTree := (DG 5 1)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 10).setP 2 0) d747 = true := rfl
private def d736_l0 : List DesubTree := d747 :: d736_l1
private theorem d736_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 10) 2 F 0 d736_l0 = true := checkDesubChildren_cons_of d747_ok d736_l1_ok
private def d736 : DesubTree := BP 2 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 10) d736 = true := checkDesubTree_branchP_of rfl d736_l0_ok
private def d735_l10 : List DesubTree := d736 :: d735_tl
private theorem d735_l10_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 10 d735_l10 = true := checkDesubChildren_cons_of d736_ok d735_tl_ok
private def d748 : DesubTree := (DG 1 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 9) d748 = true := rfl
private def d735_l9 : List DesubTree := d748 :: d735_l10
private theorem d735_l9_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 9 d735_l9 = true := checkDesubChildren_cons_of d748_ok d735_l10_ok
private def d749_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 8) 2 F 2 d749_tl = true := rfl
private def d750_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d750_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d750_tl = true := rfl
private def d751 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d751 = true := rfl
private def d750_l8 : List DesubTree := d751 :: d750_tl
private theorem d750_l8_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d750_l8 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d752 : DesubTree := (DG 0 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d752 = true := rfl
private def d750_l7 : List DesubTree := d752 :: d750_l8
private theorem d750_l7_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d750_l7 = true := checkDesubChildren_cons_of d752_ok d750_l8_ok
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d753 = true := rfl
private def d750_l6 : List DesubTree := d753 :: d750_l7
private theorem d750_l6_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d750_l6 = true := checkDesubChildren_cons_of d753_ok d750_l7_ok
private def d754 : DesubTree := (DG 0 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d754 = true := rfl
private def d750_l5 : List DesubTree := d754 :: d750_l6
private theorem d750_l5_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d750_l5 = true := checkDesubChildren_cons_of d754_ok d750_l6_ok
private def d755 : DesubTree := (DG 0 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d755 = true := rfl
private def d750_l4 : List DesubTree := d755 :: d750_l5
private theorem d750_l4_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d750_l4 = true := checkDesubChildren_cons_of d755_ok d750_l5_ok
private def d756 : DesubTree := (DG 0 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d756 = true := rfl
private def d750_l3 : List DesubTree := d756 :: d750_l4
private theorem d750_l3_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d750_l3 = true := checkDesubChildren_cons_of d756_ok d750_l4_ok
private def d757 : DesubTree := (DG 0 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d757 = true := rfl
private def d750_l2 : List DesubTree := d757 :: d750_l3
private theorem d750_l2_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d750_l2 = true := checkDesubChildren_cons_of d757_ok d750_l3_ok
private def d758 : DesubTree := (DG 0 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d758 = true := rfl
private def d750_l1 : List DesubTree := d758 :: d750_l2
private theorem d750_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d750_l1 = true := checkDesubChildren_cons_of d758_ok d750_l2_ok
private def d759 : DesubTree := (DG 0 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2407 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d759 = true := rfl
private def d750_l0 : List DesubTree := d759 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d750_l0 = true := checkDesubChildren_cons_of d759_ok d750_l1_ok
private def d750 : DesubTree := BS 0 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 1) d750 = true := checkDesubTree_branchS_of rfl d750_l0_ok
private def d749_l1 : List DesubTree := d750 :: d749_tl
private theorem d749_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 8) 2 F 1 d749_l1 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d760 : DesubTree := (DG 5 1)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2407 (((A0.setP 0 1).setS 1 8).setP 2 0) d760 = true := rfl
private def d749_l0 : List DesubTree := d760 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 8) 2 F 0 d749_l0 = true := checkDesubChildren_cons_of d760_ok d749_l1_ok
private def d749 : DesubTree := BP 2 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 8) d749 = true := checkDesubTree_branchP_of rfl d749_l0_ok
private def d735_l8 : List DesubTree := d749 :: d735_l9
private theorem d735_l8_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 8 d735_l8 = true := checkDesubChildren_cons_of d749_ok d735_l9_ok
private def d761 : DesubTree := (DG 1 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 7) d761 = true := rfl
private def d735_l7 : List DesubTree := d761 :: d735_l8
private theorem d735_l7_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 7 d735_l7 = true := checkDesubChildren_cons_of d761_ok d735_l8_ok
private def d762 : DesubTree := (DG 1 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 6) d762 = true := rfl
private def d735_l6 : List DesubTree := d762 :: d735_l7
private theorem d735_l6_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 6 d735_l6 = true := checkDesubChildren_cons_of d762_ok d735_l7_ok
private def d763 : DesubTree := (DG 1 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 5) d763 = true := rfl
private def d735_l5 : List DesubTree := d763 :: d735_l6
private theorem d735_l5_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 5 d735_l5 = true := checkDesubChildren_cons_of d763_ok d735_l6_ok
private def d764 : DesubTree := (DG 1 0)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 4) d764 = true := rfl
private def d735_l4 : List DesubTree := d764 :: d735_l5
private theorem d735_l4_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 4 d735_l4 = true := checkDesubChildren_cons_of d764_ok d735_l5_ok
private def d765 : DesubTree := (DG 1 0)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 3) d765 = true := rfl
private def d735_l3 : List DesubTree := d765 :: d735_l4
private theorem d735_l3_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 3 d735_l3 = true := checkDesubChildren_cons_of d765_ok d735_l4_ok
private def d766 : DesubTree := (DG 1 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 2) d766 = true := rfl
private def d735_l2 : List DesubTree := d766 :: d735_l3
private theorem d735_l2_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 2 d735_l2 = true := checkDesubChildren_cons_of d766_ok d735_l3_ok
private def d767 : DesubTree := (DG 1 0)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 1) d767 = true := rfl
private def d735_l1 : List DesubTree := d767 :: d735_l2
private theorem d735_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 1 d735_l1 = true := checkDesubChildren_cons_of d767_ok d735_l2_ok
private def d768 : DesubTree := (DG 1 0)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 1).setS 1 0) d768 = true := rfl
private def d735_l0 : List DesubTree := d768 :: d735_l1
private theorem d735_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 1) 1 T 0 d735_l0 = true := checkDesubChildren_cons_of d768_ok d735_l1_ok
private def d735 : DesubTree := BS 1 d735_l0
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 1) d735 = true := checkDesubTree_branchS_of rfl d735_l0_ok
private def d729_l1 : List DesubTree := d735 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 1 d729_l1 = true := checkDesubChildren_cons_of d735_ok d729_l2_ok
private def d769_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d769_tl_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 0) 1 T 4 d769_tl = true := rfl
private def d770 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 0).setS 1 3) d770 = true := rfl
private def d769_l3 : List DesubTree := d770 :: d769_tl
private theorem d769_l3_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 0) 1 T 3 d769_l3 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d771 : DesubTree := (DG 1 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 0).setS 1 2) d771 = true := rfl
private def d769_l2 : List DesubTree := d771 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 0) 1 T 2 d769_l2 = true := checkDesubChildren_cons_of d771_ok d769_l3_ok
private def d772 : DesubTree := (DG 1 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 0).setS 1 1) d772 = true := rfl
private def d769_l1 : List DesubTree := d772 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 0) 1 T 1 d769_l1 = true := checkDesubChildren_cons_of d772_ok d769_l2_ok
private def d773 : DesubTree := (DG 1 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2407 ((A0.setP 0 0).setS 1 0) d773 = true := rfl
private def d769_l0 : List DesubTree := d773 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 (A0.setP 0 0) 1 T 0 d769_l0 = true := checkDesubChildren_cons_of d773_ok d769_l1_ok
private def d769 : DesubTree := BS 1 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2407 (A0.setP 0 0) d769 = true := checkDesubTree_branchS_of rfl d769_l0_ok
private def d729_l0 : List DesubTree := d769 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS1Tbl st_2407 A0 0 F 0 d729_l0 = true := checkDesubChildren_cons_of d769_ok d729_l1_ok
private def d729 : DesubTree := BP 0 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2407 A0 d729 = true := checkDesubTree_branchP_of rfl d729_l0_ok
private theorem st_2407_ok : ∃ st mv, certSigmaS1Tbl.get 2407 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2407) (mv := MD d729) rfl (checkSigmaMove_desub_of rfl d729_ok)

private def st_2408 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d774_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d774_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 7 d774_tl = true := rfl
private def d775 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 6) d775 = true := rfl
private def d774_l6 : List DesubTree := d775 :: d774_tl
private theorem d774_l6_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 6 d774_l6 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d776 : DesubTree := (DR 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 5) d776 = true := rfl
private def d774_l5 : List DesubTree := d776 :: d774_l6
private theorem d774_l5_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 5 d774_l5 = true := checkDesubChildren_cons_of d776_ok d774_l6_ok
private def d777 : DesubTree := (DR 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 4) d777 = true := rfl
private def d774_l4 : List DesubTree := d777 :: d774_l5
private theorem d774_l4_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 4 d774_l4 = true := checkDesubChildren_cons_of d777_ok d774_l5_ok
private def d778 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 3) d778 = true := rfl
private def d774_l3 : List DesubTree := d778 :: d774_l4
private theorem d774_l3_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 3 d774_l3 = true := checkDesubChildren_cons_of d778_ok d774_l4_ok
private def d779 : DesubTree := (DR 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 2) d779 = true := rfl
private def d774_l2 : List DesubTree := d779 :: d774_l3
private theorem d774_l2_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 2 d774_l2 = true := checkDesubChildren_cons_of d779_ok d774_l3_ok
private def d780_tl : List DesubTree := []
private theorem d780_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 11 d780_tl = true := rfl
private def d781_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d781_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 10) 2 F 2 d781_tl = true := rfl
private def d782_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d782_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d782_tl = true := rfl
private def d783 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d783 = true := rfl
private def d782_l8 : List DesubTree := d783 :: d782_tl
private theorem d782_l8_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d782_l8 = true := checkDesubChildren_cons_of d783_ok d782_tl_ok
private def d784 : DesubTree := (DG 0 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d784 = true := rfl
private def d782_l7 : List DesubTree := d784 :: d782_l8
private theorem d782_l7_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d782_l7 = true := checkDesubChildren_cons_of d784_ok d782_l8_ok
private def d785 : DesubTree := (DG 0 0)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d785 = true := rfl
private def d782_l6 : List DesubTree := d785 :: d782_l7
private theorem d782_l6_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d782_l6 = true := checkDesubChildren_cons_of d785_ok d782_l7_ok
private def d786 : DesubTree := (DG 0 0)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d786 = true := rfl
private def d782_l5 : List DesubTree := d786 :: d782_l6
private theorem d782_l5_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d782_l5 = true := checkDesubChildren_cons_of d786_ok d782_l6_ok
private def d787 : DesubTree := (DG 0 0)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d787 = true := rfl
private def d782_l4 : List DesubTree := d787 :: d782_l5
private theorem d782_l4_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d782_l4 = true := checkDesubChildren_cons_of d787_ok d782_l5_ok
private def d788 : DesubTree := (DG 0 0)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d788 = true := rfl
private def d782_l3 : List DesubTree := d788 :: d782_l4
private theorem d782_l3_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d782_l3 = true := checkDesubChildren_cons_of d788_ok d782_l4_ok
private def d789 : DesubTree := (DG 0 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d789 = true := rfl
private def d782_l2 : List DesubTree := d789 :: d782_l3
private theorem d782_l2_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d782_l2 = true := checkDesubChildren_cons_of d789_ok d782_l3_ok
private def d790 : DesubTree := (DG 0 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d790 = true := rfl
private def d782_l1 : List DesubTree := d790 :: d782_l2
private theorem d782_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d782_l1 = true := checkDesubChildren_cons_of d790_ok d782_l2_ok
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d791 = true := rfl
private def d782_l0 : List DesubTree := d791 :: d782_l1
private theorem d782_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d782_l0 = true := checkDesubChildren_cons_of d791_ok d782_l1_ok
private def d782 : DesubTree := BS 0 d782_l0
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 1) d782 = true := checkDesubTree_branchS_of rfl d782_l0_ok
private def d781_l1 : List DesubTree := d782 :: d781_tl
private theorem d781_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 10) 2 F 1 d781_l1 = true := checkDesubChildren_cons_of d782_ok d781_tl_ok
private def d792 : DesubTree := (DG 5 1)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 10).setP 2 0) d792 = true := rfl
private def d781_l0 : List DesubTree := d792 :: d781_l1
private theorem d781_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 10) 2 F 0 d781_l0 = true := checkDesubChildren_cons_of d792_ok d781_l1_ok
private def d781 : DesubTree := BP 2 d781_l0
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 10) d781 = true := checkDesubTree_branchP_of rfl d781_l0_ok
private def d780_l10 : List DesubTree := d781 :: d780_tl
private theorem d780_l10_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 10 d780_l10 = true := checkDesubChildren_cons_of d781_ok d780_tl_ok
private def d793 : DesubTree := (DG 1 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 9) d793 = true := rfl
private def d780_l9 : List DesubTree := d793 :: d780_l10
private theorem d780_l9_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 9 d780_l9 = true := checkDesubChildren_cons_of d793_ok d780_l10_ok
private def d794_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d794_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 8) 2 F 2 d794_tl = true := rfl
private def d795_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d795_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d795_tl = true := rfl
private def d796 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d796 = true := rfl
private def d795_l8 : List DesubTree := d796 :: d795_tl
private theorem d795_l8_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d795_l8 = true := checkDesubChildren_cons_of d796_ok d795_tl_ok
private def d797 : DesubTree := (DG 0 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d797 = true := rfl
private def d795_l7 : List DesubTree := d797 :: d795_l8
private theorem d795_l7_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d795_l7 = true := checkDesubChildren_cons_of d797_ok d795_l8_ok
private def d798 : DesubTree := (DG 0 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d798 = true := rfl
private def d795_l6 : List DesubTree := d798 :: d795_l7
private theorem d795_l6_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d795_l6 = true := checkDesubChildren_cons_of d798_ok d795_l7_ok
private def d799 : DesubTree := (DG 0 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d799 = true := rfl
private def d795_l5 : List DesubTree := d799 :: d795_l6
private theorem d795_l5_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d795_l5 = true := checkDesubChildren_cons_of d799_ok d795_l6_ok
private def d800 : DesubTree := (DG 0 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d800 = true := rfl
private def d795_l4 : List DesubTree := d800 :: d795_l5
private theorem d795_l4_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d795_l4 = true := checkDesubChildren_cons_of d800_ok d795_l5_ok
private def d801 : DesubTree := (DG 0 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d801 = true := rfl
private def d795_l3 : List DesubTree := d801 :: d795_l4
private theorem d795_l3_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d795_l3 = true := checkDesubChildren_cons_of d801_ok d795_l4_ok
private def d802 : DesubTree := (DG 0 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d802 = true := rfl
private def d795_l2 : List DesubTree := d802 :: d795_l3
private theorem d795_l2_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d795_l2 = true := checkDesubChildren_cons_of d802_ok d795_l3_ok
private def d803 : DesubTree := (DG 0 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d803 = true := rfl
private def d795_l1 : List DesubTree := d803 :: d795_l2
private theorem d795_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d795_l1 = true := checkDesubChildren_cons_of d803_ok d795_l2_ok
private def d804 : DesubTree := (DG 0 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2408 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d804 = true := rfl
private def d795_l0 : List DesubTree := d804 :: d795_l1
private theorem d795_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d795_l0 = true := checkDesubChildren_cons_of d804_ok d795_l1_ok
private def d795 : DesubTree := BS 0 d795_l0
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 1) d795 = true := checkDesubTree_branchS_of rfl d795_l0_ok
private def d794_l1 : List DesubTree := d795 :: d794_tl
private theorem d794_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 8) 2 F 1 d794_l1 = true := checkDesubChildren_cons_of d795_ok d794_tl_ok
private def d805 : DesubTree := (DG 5 1)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2408 (((A0.setP 0 1).setS 1 8).setP 2 0) d805 = true := rfl
private def d794_l0 : List DesubTree := d805 :: d794_l1
private theorem d794_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 8) 2 F 0 d794_l0 = true := checkDesubChildren_cons_of d805_ok d794_l1_ok
private def d794 : DesubTree := BP 2 d794_l0
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 8) d794 = true := checkDesubTree_branchP_of rfl d794_l0_ok
private def d780_l8 : List DesubTree := d794 :: d780_l9
private theorem d780_l8_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 8 d780_l8 = true := checkDesubChildren_cons_of d794_ok d780_l9_ok
private def d806 : DesubTree := (DG 1 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 7) d806 = true := rfl
private def d780_l7 : List DesubTree := d806 :: d780_l8
private theorem d780_l7_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 7 d780_l7 = true := checkDesubChildren_cons_of d806_ok d780_l8_ok
private def d807 : DesubTree := (DG 1 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 6) d807 = true := rfl
private def d780_l6 : List DesubTree := d807 :: d780_l7
private theorem d780_l6_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 6 d780_l6 = true := checkDesubChildren_cons_of d807_ok d780_l7_ok
private def d808 : DesubTree := (DG 1 0)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 5) d808 = true := rfl
private def d780_l5 : List DesubTree := d808 :: d780_l6
private theorem d780_l5_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 5 d780_l5 = true := checkDesubChildren_cons_of d808_ok d780_l6_ok
private def d809 : DesubTree := (DG 1 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 4) d809 = true := rfl
private def d780_l4 : List DesubTree := d809 :: d780_l5
private theorem d780_l4_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 4 d780_l4 = true := checkDesubChildren_cons_of d809_ok d780_l5_ok
private def d810 : DesubTree := (DG 1 0)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 3) d810 = true := rfl
private def d780_l3 : List DesubTree := d810 :: d780_l4
private theorem d780_l3_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 3 d780_l3 = true := checkDesubChildren_cons_of d810_ok d780_l4_ok
private def d811 : DesubTree := (DG 1 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 2) d811 = true := rfl
private def d780_l2 : List DesubTree := d811 :: d780_l3
private theorem d780_l2_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 2 d780_l2 = true := checkDesubChildren_cons_of d811_ok d780_l3_ok
private def d812 : DesubTree := (DG 1 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 1) d812 = true := rfl
private def d780_l1 : List DesubTree := d812 :: d780_l2
private theorem d780_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 1 d780_l1 = true := checkDesubChildren_cons_of d812_ok d780_l2_ok
private def d813 : DesubTree := (DG 1 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 1).setS 1 0) d813 = true := rfl
private def d780_l0 : List DesubTree := d813 :: d780_l1
private theorem d780_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 1) 1 T 0 d780_l0 = true := checkDesubChildren_cons_of d813_ok d780_l1_ok
private def d780 : DesubTree := BS 1 d780_l0
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 1) d780 = true := checkDesubTree_branchS_of rfl d780_l0_ok
private def d774_l1 : List DesubTree := d780 :: d774_l2
private theorem d774_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 1 d774_l1 = true := checkDesubChildren_cons_of d780_ok d774_l2_ok
private def d814_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 0) 1 T 4 d814_tl = true := rfl
private def d815 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 0).setS 1 3) d815 = true := rfl
private def d814_l3 : List DesubTree := d815 :: d814_tl
private theorem d814_l3_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 0) 1 T 3 d814_l3 = true := checkDesubChildren_cons_of d815_ok d814_tl_ok
private def d816 : DesubTree := (DG 1 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 0).setS 1 2) d816 = true := rfl
private def d814_l2 : List DesubTree := d816 :: d814_l3
private theorem d814_l2_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 0) 1 T 2 d814_l2 = true := checkDesubChildren_cons_of d816_ok d814_l3_ok
private def d817 : DesubTree := (DG 1 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 0).setS 1 1) d817 = true := rfl
private def d814_l1 : List DesubTree := d817 :: d814_l2
private theorem d814_l1_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 0) 1 T 1 d814_l1 = true := checkDesubChildren_cons_of d817_ok d814_l2_ok
private def d818 : DesubTree := (DG 1 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2408 ((A0.setP 0 0).setS 1 0) d818 = true := rfl
private def d814_l0 : List DesubTree := d818 :: d814_l1
private theorem d814_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 (A0.setP 0 0) 1 T 0 d814_l0 = true := checkDesubChildren_cons_of d818_ok d814_l1_ok
private def d814 : DesubTree := BS 1 d814_l0
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2408 (A0.setP 0 0) d814 = true := checkDesubTree_branchS_of rfl d814_l0_ok
private def d774_l0 : List DesubTree := d814 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS1Tbl st_2408 A0 0 F 0 d774_l0 = true := checkDesubChildren_cons_of d814_ok d774_l1_ok
private def d774 : DesubTree := BP 0 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2408 A0 d774 = true := checkDesubTree_branchP_of rfl d774_l0_ok
private theorem st_2408_ok : ∃ st mv, certSigmaS1Tbl.get 2408 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2408) (mv := MD d774) rfl (checkSigmaMove_desub_of rfl d774_ok)

private def st_2409 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d819_tl : List DesubTree := [(DR 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 8 d819_tl = true := rfl
private def d820_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 7 d820_tl = true := rfl
private def d821_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 637 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d821_tl_ok : checkDesubChildren certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 6) 2 F 0 d821_tl = true := rfl
private def d821 : DesubTree := BP 2 d821_tl
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 6) d821 = true := checkDesubTree_branchP_of rfl d821_tl_ok
private def d820_l6 : List DesubTree := d821 :: d820_tl
private theorem d820_l6_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 6 d820_l6 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DG 1 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 5) d822 = true := rfl
private def d820_l5 : List DesubTree := d822 :: d820_l6
private theorem d820_l5_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 5 d820_l5 = true := checkDesubChildren_cons_of d822_ok d820_l6_ok
private def d823 : DesubTree := (DG 1 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 4) d823 = true := rfl
private def d820_l4 : List DesubTree := d823 :: d820_l5
private theorem d820_l4_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 4 d820_l4 = true := checkDesubChildren_cons_of d823_ok d820_l5_ok
private def d824 : DesubTree := (DG 1 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 3) d824 = true := rfl
private def d820_l3 : List DesubTree := d824 :: d820_l4
private theorem d820_l3_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 3 d820_l3 = true := checkDesubChildren_cons_of d824_ok d820_l4_ok
private def d825 : DesubTree := (DG 1 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 2) d825 = true := rfl
private def d820_l2 : List DesubTree := d825 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 2 d820_l2 = true := checkDesubChildren_cons_of d825_ok d820_l3_ok
private def d826 : DesubTree := (DG 1 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 1) d826 = true := rfl
private def d820_l1 : List DesubTree := d826 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 1 d820_l1 = true := checkDesubChildren_cons_of d826_ok d820_l2_ok
private def d827 : DesubTree := (DG 1 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 7).setS 1 0) d827 = true := rfl
private def d820_l0 : List DesubTree := d827 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 7) 1 T 0 d820_l0 = true := checkDesubChildren_cons_of d827_ok d820_l1_ok
private def d820 : DesubTree := BS 1 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 7) d820 = true := checkDesubTree_branchS_of rfl d820_l0_ok
private def d819_l7 : List DesubTree := d820 :: d819_tl
private theorem d819_l7_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 7 d819_l7 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d828 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 6) d828 = true := rfl
private def d819_l6 : List DesubTree := d828 :: d819_l7
private theorem d819_l6_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 6 d819_l6 = true := checkDesubChildren_cons_of d828_ok d819_l7_ok
private def d829 : DesubTree := (DR 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 5) d829 = true := rfl
private def d819_l5 : List DesubTree := d829 :: d819_l6
private theorem d819_l5_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 5 d819_l5 = true := checkDesubChildren_cons_of d829_ok d819_l6_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 4) d830 = true := rfl
private def d819_l4 : List DesubTree := d830 :: d819_l5
private theorem d819_l4_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 4 d819_l4 = true := checkDesubChildren_cons_of d830_ok d819_l5_ok
private def d831 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 3) d831 = true := rfl
private def d819_l3 : List DesubTree := d831 :: d819_l4
private theorem d819_l3_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 3 d819_l3 = true := checkDesubChildren_cons_of d831_ok d819_l4_ok
private def d832 : DesubTree := (DR 0)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 2) d832 = true := rfl
private def d819_l2 : List DesubTree := d832 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 2 d819_l2 = true := checkDesubChildren_cons_of d832_ok d819_l3_ok
private def d833_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 6 d833_tl = true := rfl
private def d834 : DesubTree := (DG 1 0)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 5) d834 = true := rfl
private def d833_l5 : List DesubTree := d834 :: d833_tl
private theorem d833_l5_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 5 d833_l5 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DG 1 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 4) d835 = true := rfl
private def d833_l4 : List DesubTree := d835 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 4 d833_l4 = true := checkDesubChildren_cons_of d835_ok d833_l5_ok
private def d836 : DesubTree := (DG 1 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 3) d836 = true := rfl
private def d833_l3 : List DesubTree := d836 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 3 d833_l3 = true := checkDesubChildren_cons_of d836_ok d833_l4_ok
private def d837 : DesubTree := (DG 1 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 2) d837 = true := rfl
private def d833_l2 : List DesubTree := d837 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 2 d833_l2 = true := checkDesubChildren_cons_of d837_ok d833_l3_ok
private def d838 : DesubTree := (DG 1 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 1) d838 = true := rfl
private def d833_l1 : List DesubTree := d838 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 1 d833_l1 = true := checkDesubChildren_cons_of d838_ok d833_l2_ok
private def d839 : DesubTree := (DG 1 0)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 1).setS 1 0) d839 = true := rfl
private def d833_l0 : List DesubTree := d839 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 1) 1 T 0 d833_l0 = true := checkDesubChildren_cons_of d839_ok d833_l1_ok
private def d833 : DesubTree := BS 1 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 1) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d819_l1 : List DesubTree := d833 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 1 d819_l1 = true := checkDesubChildren_cons_of d833_ok d819_l2_ok
private def d840_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d840_tl_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 0) 1 T 4 d840_tl = true := rfl
private def d841 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 0).setS 1 3) d841 = true := rfl
private def d840_l3 : List DesubTree := d841 :: d840_tl
private theorem d840_l3_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 0) 1 T 3 d840_l3 = true := checkDesubChildren_cons_of d841_ok d840_tl_ok
private def d842 : DesubTree := (DG 1 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 0).setS 1 2) d842 = true := rfl
private def d840_l2 : List DesubTree := d842 :: d840_l3
private theorem d840_l2_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 0) 1 T 2 d840_l2 = true := checkDesubChildren_cons_of d842_ok d840_l3_ok
private def d843 : DesubTree := (DG 1 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 0).setS 1 1) d843 = true := rfl
private def d840_l1 : List DesubTree := d843 :: d840_l2
private theorem d840_l1_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 0) 1 T 1 d840_l1 = true := checkDesubChildren_cons_of d843_ok d840_l2_ok
private def d844 : DesubTree := (DG 1 0)
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2409 ((A0.setP 0 0).setS 1 0) d844 = true := rfl
private def d840_l0 : List DesubTree := d844 :: d840_l1
private theorem d840_l0_ok : checkDesubChildren certSigmaS1Tbl st_2409 (A0.setP 0 0) 1 T 0 d840_l0 = true := checkDesubChildren_cons_of d844_ok d840_l1_ok
private def d840 : DesubTree := BS 1 d840_l0
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2409 (A0.setP 0 0) d840 = true := checkDesubTree_branchS_of rfl d840_l0_ok
private def d819_l0 : List DesubTree := d840 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS1Tbl st_2409 A0 0 F 0 d819_l0 = true := checkDesubChildren_cons_of d840_ok d819_l1_ok
private def d819 : DesubTree := BP 0 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2409 A0 d819 = true := checkDesubTree_branchP_of rfl d819_l0_ok
private theorem st_2409_ok : ∃ st mv, certSigmaS1Tbl.get 2409 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2409) (mv := MD d819) rfl (checkSigmaMove_desub_of rfl d819_ok)

private def st_2410 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d845_tl : List DesubTree := [(DR 0)]
private theorem d845_tl_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 8 d845_tl = true := rfl
private def d846_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d846_tl_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 7 d846_tl = true := rfl
private def d847_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2715 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d847_tl_ok : checkDesubChildren certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 6) 2 F 0 d847_tl = true := rfl
private def d847 : DesubTree := BP 2 d847_tl
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 6) d847 = true := checkDesubTree_branchP_of rfl d847_tl_ok
private def d846_l6 : List DesubTree := d847 :: d846_tl
private theorem d846_l6_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 6 d846_l6 = true := checkDesubChildren_cons_of d847_ok d846_tl_ok
private def d848 : DesubTree := (DG 1 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 5) d848 = true := rfl
private def d846_l5 : List DesubTree := d848 :: d846_l6
private theorem d846_l5_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 5 d846_l5 = true := checkDesubChildren_cons_of d848_ok d846_l6_ok
private def d849 : DesubTree := (DG 1 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 4) d849 = true := rfl
private def d846_l4 : List DesubTree := d849 :: d846_l5
private theorem d846_l4_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 4 d846_l4 = true := checkDesubChildren_cons_of d849_ok d846_l5_ok
private def d850 : DesubTree := (DG 1 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 3) d850 = true := rfl
private def d846_l3 : List DesubTree := d850 :: d846_l4
private theorem d846_l3_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 3 d846_l3 = true := checkDesubChildren_cons_of d850_ok d846_l4_ok
private def d851 : DesubTree := (DG 1 0)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 2) d851 = true := rfl
private def d846_l2 : List DesubTree := d851 :: d846_l3
private theorem d846_l2_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 2 d846_l2 = true := checkDesubChildren_cons_of d851_ok d846_l3_ok
private def d852 : DesubTree := (DG 1 0)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 1) d852 = true := rfl
private def d846_l1 : List DesubTree := d852 :: d846_l2
private theorem d846_l1_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 1 d846_l1 = true := checkDesubChildren_cons_of d852_ok d846_l2_ok
private def d853 : DesubTree := (DG 1 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 7).setS 1 0) d853 = true := rfl
private def d846_l0 : List DesubTree := d853 :: d846_l1
private theorem d846_l0_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 7) 1 T 0 d846_l0 = true := checkDesubChildren_cons_of d853_ok d846_l1_ok
private def d846 : DesubTree := BS 1 d846_l0
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 7) d846 = true := checkDesubTree_branchS_of rfl d846_l0_ok
private def d845_l7 : List DesubTree := d846 :: d845_tl
private theorem d845_l7_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 7 d845_l7 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d854 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 6) d854 = true := rfl
private def d845_l6 : List DesubTree := d854 :: d845_l7
private theorem d845_l6_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 6 d845_l6 = true := checkDesubChildren_cons_of d854_ok d845_l7_ok
private def d855 : DesubTree := (DR 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 5) d855 = true := rfl
private def d845_l5 : List DesubTree := d855 :: d845_l6
private theorem d845_l5_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 5 d845_l5 = true := checkDesubChildren_cons_of d855_ok d845_l6_ok
private def d856 : DesubTree := (DR 0)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 4) d856 = true := rfl
private def d845_l4 : List DesubTree := d856 :: d845_l5
private theorem d845_l4_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 4 d845_l4 = true := checkDesubChildren_cons_of d856_ok d845_l5_ok
private def d857 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 3) d857 = true := rfl
private def d845_l3 : List DesubTree := d857 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 3 d845_l3 = true := checkDesubChildren_cons_of d857_ok d845_l4_ok
private def d858 : DesubTree := (DR 0)
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 2) d858 = true := rfl
private def d845_l2 : List DesubTree := d858 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 2 d845_l2 = true := checkDesubChildren_cons_of d858_ok d845_l3_ok
private def d859_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d859_tl_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 6 d859_tl = true := rfl
private def d860 : DesubTree := (DG 1 0)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 5) d860 = true := rfl
private def d859_l5 : List DesubTree := d860 :: d859_tl
private theorem d859_l5_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 5 d859_l5 = true := checkDesubChildren_cons_of d860_ok d859_tl_ok
private def d861 : DesubTree := (DG 1 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 4) d861 = true := rfl
private def d859_l4 : List DesubTree := d861 :: d859_l5
private theorem d859_l4_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 4 d859_l4 = true := checkDesubChildren_cons_of d861_ok d859_l5_ok
private def d862 : DesubTree := (DG 1 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 3) d862 = true := rfl
private def d859_l3 : List DesubTree := d862 :: d859_l4
private theorem d859_l3_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 3 d859_l3 = true := checkDesubChildren_cons_of d862_ok d859_l4_ok
private def d863 : DesubTree := (DG 1 0)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 2) d863 = true := rfl
private def d859_l2 : List DesubTree := d863 :: d859_l3
private theorem d859_l2_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 2 d859_l2 = true := checkDesubChildren_cons_of d863_ok d859_l3_ok
private def d864 : DesubTree := (DG 1 0)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 1) d864 = true := rfl
private def d859_l1 : List DesubTree := d864 :: d859_l2
private theorem d859_l1_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 1 d859_l1 = true := checkDesubChildren_cons_of d864_ok d859_l2_ok
private def d865 : DesubTree := (DG 1 0)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 1).setS 1 0) d865 = true := rfl
private def d859_l0 : List DesubTree := d865 :: d859_l1
private theorem d859_l0_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 1) 1 T 0 d859_l0 = true := checkDesubChildren_cons_of d865_ok d859_l1_ok
private def d859 : DesubTree := BS 1 d859_l0
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 1) d859 = true := checkDesubTree_branchS_of rfl d859_l0_ok
private def d845_l1 : List DesubTree := d859 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 1 d845_l1 = true := checkDesubChildren_cons_of d859_ok d845_l2_ok
private def d866_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d866_tl_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 0) 1 T 4 d866_tl = true := rfl
private def d867 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 0).setS 1 3) d867 = true := rfl
private def d866_l3 : List DesubTree := d867 :: d866_tl
private theorem d866_l3_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 0) 1 T 3 d866_l3 = true := checkDesubChildren_cons_of d867_ok d866_tl_ok
private def d868 : DesubTree := (DG 1 0)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 0).setS 1 2) d868 = true := rfl
private def d866_l2 : List DesubTree := d868 :: d866_l3
private theorem d866_l2_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 0) 1 T 2 d866_l2 = true := checkDesubChildren_cons_of d868_ok d866_l3_ok
private def d869 : DesubTree := (DG 1 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 0).setS 1 1) d869 = true := rfl
private def d866_l1 : List DesubTree := d869 :: d866_l2
private theorem d866_l1_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 0) 1 T 1 d866_l1 = true := checkDesubChildren_cons_of d869_ok d866_l2_ok
private def d870 : DesubTree := (DG 1 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2410 ((A0.setP 0 0).setS 1 0) d870 = true := rfl
private def d866_l0 : List DesubTree := d870 :: d866_l1
private theorem d866_l0_ok : checkDesubChildren certSigmaS1Tbl st_2410 (A0.setP 0 0) 1 T 0 d866_l0 = true := checkDesubChildren_cons_of d870_ok d866_l1_ok
private def d866 : DesubTree := BS 1 d866_l0
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2410 (A0.setP 0 0) d866 = true := checkDesubTree_branchS_of rfl d866_l0_ok
private def d845_l0 : List DesubTree := d866 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS1Tbl st_2410 A0 0 F 0 d845_l0 = true := checkDesubChildren_cons_of d866_ok d845_l1_ok
private def d845 : DesubTree := BP 0 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2410 A0 d845 = true := checkDesubTree_branchP_of rfl d845_l0_ok
private theorem st_2410_ok : ∃ st mv, certSigmaS1Tbl.get 2410 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2410) (mv := MD d845) rfl (checkSigmaMove_desub_of rfl d845_ok)

private def st_2411 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 7)
private def d871_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d871_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 7 d871_tl = true := rfl
private def d872 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 6) d872 = true := rfl
private def d871_l6 : List DesubTree := d872 :: d871_tl
private theorem d871_l6_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 6 d871_l6 = true := checkDesubChildren_cons_of d872_ok d871_tl_ok
private def d873 : DesubTree := (DR 0)
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 5) d873 = true := rfl
private def d871_l5 : List DesubTree := d873 :: d871_l6
private theorem d871_l5_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 5 d871_l5 = true := checkDesubChildren_cons_of d873_ok d871_l6_ok
private def d874 : DesubTree := (DR 0)
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 4) d874 = true := rfl
private def d871_l4 : List DesubTree := d874 :: d871_l5
private theorem d871_l4_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 4 d871_l4 = true := checkDesubChildren_cons_of d874_ok d871_l5_ok
private def d875 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 3) d875 = true := rfl
private def d871_l3 : List DesubTree := d875 :: d871_l4
private theorem d871_l3_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 3 d871_l3 = true := checkDesubChildren_cons_of d875_ok d871_l4_ok
private def d876 : DesubTree := (DR 0)
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 2) d876 = true := rfl
private def d871_l2 : List DesubTree := d876 :: d871_l3
private theorem d871_l2_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 2 d871_l2 = true := checkDesubChildren_cons_of d876_ok d871_l3_ok
private def d877_tl : List DesubTree := []
private theorem d877_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 11 d877_tl = true := rfl
private def d878_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 10) 2 F 2 d878_tl = true := rfl
private def d879_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d879_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d879_tl = true := rfl
private def d880 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d880 = true := rfl
private def d879_l8 : List DesubTree := d880 :: d879_tl
private theorem d879_l8_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d879_l8 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 0 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d881 = true := rfl
private def d879_l7 : List DesubTree := d881 :: d879_l8
private theorem d879_l7_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d879_l7 = true := checkDesubChildren_cons_of d881_ok d879_l8_ok
private def d882 : DesubTree := (DG 0 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d882 = true := rfl
private def d879_l6 : List DesubTree := d882 :: d879_l7
private theorem d879_l6_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d879_l6 = true := checkDesubChildren_cons_of d882_ok d879_l7_ok
private def d883 : DesubTree := (DG 0 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d883 = true := rfl
private def d879_l5 : List DesubTree := d883 :: d879_l6
private theorem d879_l5_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d879_l5 = true := checkDesubChildren_cons_of d883_ok d879_l6_ok
private def d884 : DesubTree := (DG 0 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d884 = true := rfl
private def d879_l4 : List DesubTree := d884 :: d879_l5
private theorem d879_l4_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d879_l4 = true := checkDesubChildren_cons_of d884_ok d879_l5_ok
private def d885 : DesubTree := (DG 0 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d885 = true := rfl
private def d879_l3 : List DesubTree := d885 :: d879_l4
private theorem d879_l3_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d879_l3 = true := checkDesubChildren_cons_of d885_ok d879_l4_ok
private def d886 : DesubTree := (DG 0 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d886 = true := rfl
private def d879_l2 : List DesubTree := d886 :: d879_l3
private theorem d879_l2_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d879_l2 = true := checkDesubChildren_cons_of d886_ok d879_l3_ok
private def d887 : DesubTree := (DG 0 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d887 = true := rfl
private def d879_l1 : List DesubTree := d887 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d879_l1 = true := checkDesubChildren_cons_of d887_ok d879_l2_ok
private def d888 : DesubTree := (DG 0 0)
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d888 = true := rfl
private def d879_l0 : List DesubTree := d888 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d879_l0 = true := checkDesubChildren_cons_of d888_ok d879_l1_ok
private def d879 : DesubTree := BS 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 1) d879 = true := checkDesubTree_branchS_of rfl d879_l0_ok
private def d878_l1 : List DesubTree := d879 :: d878_tl
private theorem d878_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 10) 2 F 1 d878_l1 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d889 : DesubTree := (DG 5 1)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 10).setP 2 0) d889 = true := rfl
private def d878_l0 : List DesubTree := d889 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 10) 2 F 0 d878_l0 = true := checkDesubChildren_cons_of d889_ok d878_l1_ok
private def d878 : DesubTree := BP 2 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 10) d878 = true := checkDesubTree_branchP_of rfl d878_l0_ok
private def d877_l10 : List DesubTree := d878 :: d877_tl
private theorem d877_l10_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 10 d877_l10 = true := checkDesubChildren_cons_of d878_ok d877_tl_ok
private def d890 : DesubTree := (DG 1 0)
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 9) d890 = true := rfl
private def d877_l9 : List DesubTree := d890 :: d877_l10
private theorem d877_l9_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 9 d877_l9 = true := checkDesubChildren_cons_of d890_ok d877_l10_ok
private def d891_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d891_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 8) 2 F 2 d891_tl = true := rfl
private def d892_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d892_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d892_tl = true := rfl
private def d893 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d893 = true := rfl
private def d892_l8 : List DesubTree := d893 :: d892_tl
private theorem d892_l8_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d892_l8 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d894 : DesubTree := (DG 0 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d894 = true := rfl
private def d892_l7 : List DesubTree := d894 :: d892_l8
private theorem d892_l7_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d892_l7 = true := checkDesubChildren_cons_of d894_ok d892_l8_ok
private def d895 : DesubTree := (DG 0 0)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d895 = true := rfl
private def d892_l6 : List DesubTree := d895 :: d892_l7
private theorem d892_l6_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d892_l6 = true := checkDesubChildren_cons_of d895_ok d892_l7_ok
private def d896 : DesubTree := (DG 0 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d896 = true := rfl
private def d892_l5 : List DesubTree := d896 :: d892_l6
private theorem d892_l5_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d892_l5 = true := checkDesubChildren_cons_of d896_ok d892_l6_ok
private def d897 : DesubTree := (DG 0 0)
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d897 = true := rfl
private def d892_l4 : List DesubTree := d897 :: d892_l5
private theorem d892_l4_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d892_l4 = true := checkDesubChildren_cons_of d897_ok d892_l5_ok
private def d898 : DesubTree := (DG 0 0)
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d898 = true := rfl
private def d892_l3 : List DesubTree := d898 :: d892_l4
private theorem d892_l3_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d892_l3 = true := checkDesubChildren_cons_of d898_ok d892_l4_ok
private def d899 : DesubTree := (DG 0 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d899 = true := rfl
private def d892_l2 : List DesubTree := d899 :: d892_l3
private theorem d892_l2_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d892_l2 = true := checkDesubChildren_cons_of d899_ok d892_l3_ok
private def d900 : DesubTree := (DG 0 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d900 = true := rfl
private def d892_l1 : List DesubTree := d900 :: d892_l2
private theorem d892_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d892_l1 = true := checkDesubChildren_cons_of d900_ok d892_l2_ok
private def d901 : DesubTree := (DG 0 0)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_2411 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d901 = true := rfl
private def d892_l0 : List DesubTree := d901 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d892_l0 = true := checkDesubChildren_cons_of d901_ok d892_l1_ok
private def d892 : DesubTree := BS 0 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 1) d892 = true := checkDesubTree_branchS_of rfl d892_l0_ok
private def d891_l1 : List DesubTree := d892 :: d891_tl
private theorem d891_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 8) 2 F 1 d891_l1 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d902 : DesubTree := (DG 5 1)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_2411 (((A0.setP 0 1).setS 1 8).setP 2 0) d902 = true := rfl
private def d891_l0 : List DesubTree := d902 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 8) 2 F 0 d891_l0 = true := checkDesubChildren_cons_of d902_ok d891_l1_ok
private def d891 : DesubTree := BP 2 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 8) d891 = true := checkDesubTree_branchP_of rfl d891_l0_ok
private def d877_l8 : List DesubTree := d891 :: d877_l9
private theorem d877_l8_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 8 d877_l8 = true := checkDesubChildren_cons_of d891_ok d877_l9_ok
private def d903 : DesubTree := (DG 1 0)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 7) d903 = true := rfl
private def d877_l7 : List DesubTree := d903 :: d877_l8
private theorem d877_l7_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 7 d877_l7 = true := checkDesubChildren_cons_of d903_ok d877_l8_ok
private def d904 : DesubTree := (DG 1 0)
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 6) d904 = true := rfl
private def d877_l6 : List DesubTree := d904 :: d877_l7
private theorem d877_l6_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 6 d877_l6 = true := checkDesubChildren_cons_of d904_ok d877_l7_ok
private def d905 : DesubTree := (DG 1 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 5) d905 = true := rfl
private def d877_l5 : List DesubTree := d905 :: d877_l6
private theorem d877_l5_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 5 d877_l5 = true := checkDesubChildren_cons_of d905_ok d877_l6_ok
private def d906 : DesubTree := (DG 1 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 4) d906 = true := rfl
private def d877_l4 : List DesubTree := d906 :: d877_l5
private theorem d877_l4_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 4 d877_l4 = true := checkDesubChildren_cons_of d906_ok d877_l5_ok
private def d907 : DesubTree := (DG 1 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 3) d907 = true := rfl
private def d877_l3 : List DesubTree := d907 :: d877_l4
private theorem d877_l3_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 3 d877_l3 = true := checkDesubChildren_cons_of d907_ok d877_l4_ok
private def d908 : DesubTree := (DG 1 0)
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 2) d908 = true := rfl
private def d877_l2 : List DesubTree := d908 :: d877_l3
private theorem d877_l2_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 2 d877_l2 = true := checkDesubChildren_cons_of d908_ok d877_l3_ok
private def d909 : DesubTree := (DG 1 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 1) d909 = true := rfl
private def d877_l1 : List DesubTree := d909 :: d877_l2
private theorem d877_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 1 d877_l1 = true := checkDesubChildren_cons_of d909_ok d877_l2_ok
private def d910 : DesubTree := (DG 1 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 1).setS 1 0) d910 = true := rfl
private def d877_l0 : List DesubTree := d910 :: d877_l1
private theorem d877_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 1) 1 T 0 d877_l0 = true := checkDesubChildren_cons_of d910_ok d877_l1_ok
private def d877 : DesubTree := BS 1 d877_l0
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 1) d877 = true := checkDesubTree_branchS_of rfl d877_l0_ok
private def d871_l1 : List DesubTree := d877 :: d871_l2
private theorem d871_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 1 d871_l1 = true := checkDesubChildren_cons_of d877_ok d871_l2_ok
private def d911_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d911_tl_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 0) 1 T 4 d911_tl = true := rfl
private def d912 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 0).setS 1 3) d912 = true := rfl
private def d911_l3 : List DesubTree := d912 :: d911_tl
private theorem d911_l3_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 0) 1 T 3 d911_l3 = true := checkDesubChildren_cons_of d912_ok d911_tl_ok
private def d913 : DesubTree := (DG 1 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 0).setS 1 2) d913 = true := rfl
private def d911_l2 : List DesubTree := d913 :: d911_l3
private theorem d911_l2_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 0) 1 T 2 d911_l2 = true := checkDesubChildren_cons_of d913_ok d911_l3_ok
private def d914 : DesubTree := (DG 1 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 0).setS 1 1) d914 = true := rfl
private def d911_l1 : List DesubTree := d914 :: d911_l2
private theorem d911_l1_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 0) 1 T 1 d911_l1 = true := checkDesubChildren_cons_of d914_ok d911_l2_ok
private def d915 : DesubTree := (DG 1 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_2411 ((A0.setP 0 0).setS 1 0) d915 = true := rfl
private def d911_l0 : List DesubTree := d915 :: d911_l1
private theorem d911_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 (A0.setP 0 0) 1 T 0 d911_l0 = true := checkDesubChildren_cons_of d915_ok d911_l1_ok
private def d911 : DesubTree := BS 1 d911_l0
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_2411 (A0.setP 0 0) d911 = true := checkDesubTree_branchS_of rfl d911_l0_ok
private def d871_l0 : List DesubTree := d911 :: d871_l1
private theorem d871_l0_ok : checkDesubChildren certSigmaS1Tbl st_2411 A0 0 F 0 d871_l0 = true := checkDesubChildren_cons_of d911_ok d871_l1_ok
private def d871 : DesubTree := BP 0 d871_l0
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2411 A0 d871 = true := checkDesubTree_branchP_of rfl d871_l0_ok
private theorem st_2411_ok : ∃ st mv, certSigmaS1Tbl.get 2411 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2411) (mv := MD d871) rfl (checkSigmaMove_desub_of rfl d871_ok)

private def st_2412 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d916_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d916_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 7 d916_tl = true := rfl
private def d917 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 6) d917 = true := rfl
private def d916_l6 : List DesubTree := d917 :: d916_tl
private theorem d916_l6_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 6 d916_l6 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d918 : DesubTree := (DR 0)
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 5) d918 = true := rfl
private def d916_l5 : List DesubTree := d918 :: d916_l6
private theorem d916_l5_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 5 d916_l5 = true := checkDesubChildren_cons_of d918_ok d916_l6_ok
private def d919 : DesubTree := (DR 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 4) d919 = true := rfl
private def d916_l4 : List DesubTree := d919 :: d916_l5
private theorem d916_l4_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 4 d916_l4 = true := checkDesubChildren_cons_of d919_ok d916_l5_ok
private def d920 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 3) d920 = true := rfl
private def d916_l3 : List DesubTree := d920 :: d916_l4
private theorem d916_l3_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 3 d916_l3 = true := checkDesubChildren_cons_of d920_ok d916_l4_ok
private def d921 : DesubTree := (DR 0)
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 2) d921 = true := rfl
private def d916_l2 : List DesubTree := d921 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 2 d916_l2 = true := checkDesubChildren_cons_of d921_ok d916_l3_ok
private def d922_tl : List DesubTree := []
private theorem d922_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 11 d922_tl = true := rfl
private def d923_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d923_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 10) 2 F 2 d923_tl = true := rfl
private def d924_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d924_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d924_tl = true := rfl
private def d925 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d925 = true := rfl
private def d924_l8 : List DesubTree := d925 :: d924_tl
private theorem d924_l8_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d924_l8 = true := checkDesubChildren_cons_of d925_ok d924_tl_ok
private def d926 : DesubTree := (DG 0 0)
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d926 = true := rfl
private def d924_l7 : List DesubTree := d926 :: d924_l8
private theorem d924_l7_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d924_l7 = true := checkDesubChildren_cons_of d926_ok d924_l8_ok
private def d927 : DesubTree := (DG 0 0)
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d927 = true := rfl
private def d924_l6 : List DesubTree := d927 :: d924_l7
private theorem d924_l6_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d924_l6 = true := checkDesubChildren_cons_of d927_ok d924_l7_ok
private def d928 : DesubTree := (DG 0 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d928 = true := rfl
private def d924_l5 : List DesubTree := d928 :: d924_l6
private theorem d924_l5_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d924_l5 = true := checkDesubChildren_cons_of d928_ok d924_l6_ok
private def d929 : DesubTree := (DG 0 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d929 = true := rfl
private def d924_l4 : List DesubTree := d929 :: d924_l5
private theorem d924_l4_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d924_l4 = true := checkDesubChildren_cons_of d929_ok d924_l5_ok
private def d930 : DesubTree := (DG 0 0)
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d930 = true := rfl
private def d924_l3 : List DesubTree := d930 :: d924_l4
private theorem d924_l3_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d924_l3 = true := checkDesubChildren_cons_of d930_ok d924_l4_ok
private def d931 : DesubTree := (DG 0 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d931 = true := rfl
private def d924_l2 : List DesubTree := d931 :: d924_l3
private theorem d924_l2_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d924_l2 = true := checkDesubChildren_cons_of d931_ok d924_l3_ok
private def d932 : DesubTree := (DG 0 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d932 = true := rfl
private def d924_l1 : List DesubTree := d932 :: d924_l2
private theorem d924_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d924_l1 = true := checkDesubChildren_cons_of d932_ok d924_l2_ok
private def d933 : DesubTree := (DG 0 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d933 = true := rfl
private def d924_l0 : List DesubTree := d933 :: d924_l1
private theorem d924_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d924_l0 = true := checkDesubChildren_cons_of d933_ok d924_l1_ok
private def d924 : DesubTree := BS 0 d924_l0
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 1) d924 = true := checkDesubTree_branchS_of rfl d924_l0_ok
private def d923_l1 : List DesubTree := d924 :: d923_tl
private theorem d923_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 10) 2 F 1 d923_l1 = true := checkDesubChildren_cons_of d924_ok d923_tl_ok
private def d934 : DesubTree := (DG 5 1)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 10).setP 2 0) d934 = true := rfl
private def d923_l0 : List DesubTree := d934 :: d923_l1
private theorem d923_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 10) 2 F 0 d923_l0 = true := checkDesubChildren_cons_of d934_ok d923_l1_ok
private def d923 : DesubTree := BP 2 d923_l0
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 10) d923 = true := checkDesubTree_branchP_of rfl d923_l0_ok
private def d922_l10 : List DesubTree := d923 :: d922_tl
private theorem d922_l10_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 10 d922_l10 = true := checkDesubChildren_cons_of d923_ok d922_tl_ok
private def d935 : DesubTree := (DG 1 0)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 9) d935 = true := rfl
private def d922_l9 : List DesubTree := d935 :: d922_l10
private theorem d922_l9_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 9 d922_l9 = true := checkDesubChildren_cons_of d935_ok d922_l10_ok
private def d936_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d936_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 8) 2 F 2 d936_tl = true := rfl
private def d937_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d937_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d937_tl = true := rfl
private def d938 : DesubTree := (BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d938 = true := rfl
private def d937_l8 : List DesubTree := d938 :: d937_tl
private theorem d937_l8_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d937_l8 = true := checkDesubChildren_cons_of d938_ok d937_tl_ok
private def d939 : DesubTree := (DG 0 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d939 = true := rfl
private def d937_l7 : List DesubTree := d939 :: d937_l8
private theorem d937_l7_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d937_l7 = true := checkDesubChildren_cons_of d939_ok d937_l8_ok
private def d940 : DesubTree := (DG 0 0)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d940 = true := rfl
private def d937_l6 : List DesubTree := d940 :: d937_l7
private theorem d937_l6_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d937_l6 = true := checkDesubChildren_cons_of d940_ok d937_l7_ok
private def d941 : DesubTree := (DG 0 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d941 = true := rfl
private def d937_l5 : List DesubTree := d941 :: d937_l6
private theorem d937_l5_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d937_l5 = true := checkDesubChildren_cons_of d941_ok d937_l6_ok
private def d942 : DesubTree := (DG 0 0)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d942 = true := rfl
private def d937_l4 : List DesubTree := d942 :: d937_l5
private theorem d937_l4_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d937_l4 = true := checkDesubChildren_cons_of d942_ok d937_l5_ok
private def d943 : DesubTree := (DG 0 0)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d943 = true := rfl
private def d937_l3 : List DesubTree := d943 :: d937_l4
private theorem d937_l3_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d937_l3 = true := checkDesubChildren_cons_of d943_ok d937_l4_ok
private def d944 : DesubTree := (DG 0 0)
private theorem d944_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d944 = true := rfl
private def d937_l2 : List DesubTree := d944 :: d937_l3
private theorem d937_l2_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d937_l2 = true := checkDesubChildren_cons_of d944_ok d937_l3_ok
private def d945 : DesubTree := (DG 0 0)
private theorem d945_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d945 = true := rfl
private def d937_l1 : List DesubTree := d945 :: d937_l2
private theorem d937_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d937_l1 = true := checkDesubChildren_cons_of d945_ok d937_l2_ok
private def d946 : DesubTree := (DG 0 0)
private theorem d946_ok : checkDesubTree certSigmaS1Tbl st_2412 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d946 = true := rfl
private def d937_l0 : List DesubTree := d946 :: d937_l1
private theorem d937_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d937_l0 = true := checkDesubChildren_cons_of d946_ok d937_l1_ok
private def d937 : DesubTree := BS 0 d937_l0
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 1) d937 = true := checkDesubTree_branchS_of rfl d937_l0_ok
private def d936_l1 : List DesubTree := d937 :: d936_tl
private theorem d936_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 8) 2 F 1 d936_l1 = true := checkDesubChildren_cons_of d937_ok d936_tl_ok
private def d947 : DesubTree := (DG 5 1)
private theorem d947_ok : checkDesubTree certSigmaS1Tbl st_2412 (((A0.setP 0 1).setS 1 8).setP 2 0) d947 = true := rfl
private def d936_l0 : List DesubTree := d947 :: d936_l1
private theorem d936_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 8) 2 F 0 d936_l0 = true := checkDesubChildren_cons_of d947_ok d936_l1_ok
private def d936 : DesubTree := BP 2 d936_l0
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 8) d936 = true := checkDesubTree_branchP_of rfl d936_l0_ok
private def d922_l8 : List DesubTree := d936 :: d922_l9
private theorem d922_l8_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 8 d922_l8 = true := checkDesubChildren_cons_of d936_ok d922_l9_ok
private def d948 : DesubTree := (DG 1 0)
private theorem d948_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 7) d948 = true := rfl
private def d922_l7 : List DesubTree := d948 :: d922_l8
private theorem d922_l7_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 7 d922_l7 = true := checkDesubChildren_cons_of d948_ok d922_l8_ok
private def d949 : DesubTree := (DG 1 0)
private theorem d949_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 6) d949 = true := rfl
private def d922_l6 : List DesubTree := d949 :: d922_l7
private theorem d922_l6_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 6 d922_l6 = true := checkDesubChildren_cons_of d949_ok d922_l7_ok
private def d950 : DesubTree := (DG 1 0)
private theorem d950_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 5) d950 = true := rfl
private def d922_l5 : List DesubTree := d950 :: d922_l6
private theorem d922_l5_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 5 d922_l5 = true := checkDesubChildren_cons_of d950_ok d922_l6_ok
private def d951 : DesubTree := (DG 1 0)
private theorem d951_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 4) d951 = true := rfl
private def d922_l4 : List DesubTree := d951 :: d922_l5
private theorem d922_l4_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 4 d922_l4 = true := checkDesubChildren_cons_of d951_ok d922_l5_ok
private def d952 : DesubTree := (DG 1 0)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 3) d952 = true := rfl
private def d922_l3 : List DesubTree := d952 :: d922_l4
private theorem d922_l3_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 3 d922_l3 = true := checkDesubChildren_cons_of d952_ok d922_l4_ok
private def d953 : DesubTree := (DG 1 0)
private theorem d953_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 2) d953 = true := rfl
private def d922_l2 : List DesubTree := d953 :: d922_l3
private theorem d922_l2_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 2 d922_l2 = true := checkDesubChildren_cons_of d953_ok d922_l3_ok
private def d954 : DesubTree := (DG 1 0)
private theorem d954_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 1) d954 = true := rfl
private def d922_l1 : List DesubTree := d954 :: d922_l2
private theorem d922_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 1 d922_l1 = true := checkDesubChildren_cons_of d954_ok d922_l2_ok
private def d955 : DesubTree := (DG 1 0)
private theorem d955_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 1).setS 1 0) d955 = true := rfl
private def d922_l0 : List DesubTree := d955 :: d922_l1
private theorem d922_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 1) 1 T 0 d922_l0 = true := checkDesubChildren_cons_of d955_ok d922_l1_ok
private def d922 : DesubTree := BS 1 d922_l0
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 1) d922 = true := checkDesubTree_branchS_of rfl d922_l0_ok
private def d916_l1 : List DesubTree := d922 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 1 d916_l1 = true := checkDesubChildren_cons_of d922_ok d916_l2_ok
private def d956_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d956_tl_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 0) 1 T 4 d956_tl = true := rfl
private def d957 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d957_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 0).setS 1 3) d957 = true := rfl
private def d956_l3 : List DesubTree := d957 :: d956_tl
private theorem d956_l3_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 0) 1 T 3 d956_l3 = true := checkDesubChildren_cons_of d957_ok d956_tl_ok
private def d958 : DesubTree := (DG 1 0)
private theorem d958_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 0).setS 1 2) d958 = true := rfl
private def d956_l2 : List DesubTree := d958 :: d956_l3
private theorem d956_l2_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 0) 1 T 2 d956_l2 = true := checkDesubChildren_cons_of d958_ok d956_l3_ok
private def d959 : DesubTree := (DG 1 0)
private theorem d959_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 0).setS 1 1) d959 = true := rfl
private def d956_l1 : List DesubTree := d959 :: d956_l2
private theorem d956_l1_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 0) 1 T 1 d956_l1 = true := checkDesubChildren_cons_of d959_ok d956_l2_ok
private def d960 : DesubTree := (DG 1 0)
private theorem d960_ok : checkDesubTree certSigmaS1Tbl st_2412 ((A0.setP 0 0).setS 1 0) d960 = true := rfl
private def d956_l0 : List DesubTree := d960 :: d956_l1
private theorem d956_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 (A0.setP 0 0) 1 T 0 d956_l0 = true := checkDesubChildren_cons_of d960_ok d956_l1_ok
private def d956 : DesubTree := BS 1 d956_l0
private theorem d956_ok : checkDesubTree certSigmaS1Tbl st_2412 (A0.setP 0 0) d956 = true := checkDesubTree_branchS_of rfl d956_l0_ok
private def d916_l0 : List DesubTree := d956 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS1Tbl st_2412 A0 0 F 0 d916_l0 = true := checkDesubChildren_cons_of d956_ok d916_l1_ok
private def d916 : DesubTree := BP 0 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_2412 A0 d916 = true := checkDesubTree_branchP_of rfl d916_l0_ok
private theorem st_2412_ok : ∃ st mv, certSigmaS1Tbl.get 2412 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2412) (mv := MD d916) rfl (checkSigmaMove_desub_of rfl d916_ok)

private def st_2413 : SState := (SS [(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d961_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d961_tl_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 7 d961_tl = true := rfl
private def d962 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d962_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 6) d962 = true := rfl
private def d961_l6 : List DesubTree := d962 :: d961_tl
private theorem d961_l6_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 6 d961_l6 = true := checkDesubChildren_cons_of d962_ok d961_tl_ok
private def d963 : DesubTree := (DR 0)
private theorem d963_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 5) d963 = true := rfl
private def d961_l5 : List DesubTree := d963 :: d961_l6
private theorem d961_l5_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 5 d961_l5 = true := checkDesubChildren_cons_of d963_ok d961_l6_ok
private def d964 : DesubTree := (DR 0)
private theorem d964_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 4) d964 = true := rfl
private def d961_l4 : List DesubTree := d964 :: d961_l5
private theorem d961_l4_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 4 d961_l4 = true := checkDesubChildren_cons_of d964_ok d961_l5_ok
private def d965 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d965_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 3) d965 = true := rfl
private def d961_l3 : List DesubTree := d965 :: d961_l4
private theorem d961_l3_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 3 d961_l3 = true := checkDesubChildren_cons_of d965_ok d961_l4_ok
private def d966 : DesubTree := (DR 0)
private theorem d966_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 2) d966 = true := rfl
private def d961_l2 : List DesubTree := d966 :: d961_l3
private theorem d961_l2_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 2 d961_l2 = true := checkDesubChildren_cons_of d966_ok d961_l3_ok
private def d967_tl : List DesubTree := []
private theorem d967_tl_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 11 d967_tl = true := rfl
private def d968_tl : List DesubTree := [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d968_tl_ok : checkDesubChildren certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 10) 2 F 0 d968_tl = true := rfl
private def d968 : DesubTree := BP 2 d968_tl
private theorem d968_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 10) d968 = true := checkDesubTree_branchP_of rfl d968_tl_ok
private def d967_l10 : List DesubTree := d968 :: d967_tl
private theorem d967_l10_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 10 d967_l10 = true := checkDesubChildren_cons_of d968_ok d967_tl_ok
private def d969 : DesubTree := (DG 1 0)
private theorem d969_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 9) d969 = true := rfl
private def d967_l9 : List DesubTree := d969 :: d967_l10
private theorem d967_l9_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 9 d967_l9 = true := checkDesubChildren_cons_of d969_ok d967_l10_ok
private def d970 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d970_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 8) d970 = true := rfl
private def d967_l8 : List DesubTree := d970 :: d967_l9
private theorem d967_l8_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 8 d967_l8 = true := checkDesubChildren_cons_of d970_ok d967_l9_ok
private def d971 : DesubTree := (DG 1 0)
private theorem d971_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 7) d971 = true := rfl
private def d967_l7 : List DesubTree := d971 :: d967_l8
private theorem d967_l7_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 7 d967_l7 = true := checkDesubChildren_cons_of d971_ok d967_l8_ok
private def d972 : DesubTree := (DG 1 0)
private theorem d972_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 6) d972 = true := rfl
private def d967_l6 : List DesubTree := d972 :: d967_l7
private theorem d967_l6_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 6 d967_l6 = true := checkDesubChildren_cons_of d972_ok d967_l7_ok
private def d973 : DesubTree := (DG 1 0)
private theorem d973_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 5) d973 = true := rfl
private def d967_l5 : List DesubTree := d973 :: d967_l6
private theorem d967_l5_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 5 d967_l5 = true := checkDesubChildren_cons_of d973_ok d967_l6_ok
private def d974 : DesubTree := (DG 1 0)
private theorem d974_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 4) d974 = true := rfl
private def d967_l4 : List DesubTree := d974 :: d967_l5
private theorem d967_l4_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 4 d967_l4 = true := checkDesubChildren_cons_of d974_ok d967_l5_ok
private def d975 : DesubTree := (DG 1 0)
private theorem d975_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 3) d975 = true := rfl
private def d967_l3 : List DesubTree := d975 :: d967_l4
private theorem d967_l3_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 3 d967_l3 = true := checkDesubChildren_cons_of d975_ok d967_l4_ok
private def d976 : DesubTree := (DG 1 0)
private theorem d976_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 2) d976 = true := rfl
private def d967_l2 : List DesubTree := d976 :: d967_l3
private theorem d967_l2_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 2 d967_l2 = true := checkDesubChildren_cons_of d976_ok d967_l3_ok
private def d977 : DesubTree := (DG 1 0)
private theorem d977_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 1) d977 = true := rfl
private def d967_l1 : List DesubTree := d977 :: d967_l2
private theorem d967_l1_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 1 d967_l1 = true := checkDesubChildren_cons_of d977_ok d967_l2_ok
private def d978 : DesubTree := (DG 1 0)
private theorem d978_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 1).setS 1 0) d978 = true := rfl
private def d967_l0 : List DesubTree := d978 :: d967_l1
private theorem d967_l0_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 1) 1 T 0 d967_l0 = true := checkDesubChildren_cons_of d978_ok d967_l1_ok
private def d967 : DesubTree := BS 1 d967_l0
private theorem d967_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 1) d967 = true := checkDesubTree_branchS_of rfl d967_l0_ok
private def d961_l1 : List DesubTree := d967 :: d961_l2
private theorem d961_l1_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 1 d961_l1 = true := checkDesubChildren_cons_of d967_ok d961_l2_ok
private def d979_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d979_tl_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 0) 1 T 4 d979_tl = true := rfl
private def d980 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d980_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 0).setS 1 3) d980 = true := rfl
private def d979_l3 : List DesubTree := d980 :: d979_tl
private theorem d979_l3_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 0) 1 T 3 d979_l3 = true := checkDesubChildren_cons_of d980_ok d979_tl_ok
private def d981 : DesubTree := (DG 1 0)
private theorem d981_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 0).setS 1 2) d981 = true := rfl
private def d979_l2 : List DesubTree := d981 :: d979_l3
private theorem d979_l2_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 0) 1 T 2 d979_l2 = true := checkDesubChildren_cons_of d981_ok d979_l3_ok
private def d982 : DesubTree := (DG 1 0)
private theorem d982_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 0).setS 1 1) d982 = true := rfl
private def d979_l1 : List DesubTree := d982 :: d979_l2
private theorem d979_l1_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 0) 1 T 1 d979_l1 = true := checkDesubChildren_cons_of d982_ok d979_l2_ok
private def d983 : DesubTree := (DG 1 0)
private theorem d983_ok : checkDesubTree certSigmaS1Tbl st_2413 ((A0.setP 0 0).setS 1 0) d983 = true := rfl
private def d979_l0 : List DesubTree := d983 :: d979_l1
private theorem d979_l0_ok : checkDesubChildren certSigmaS1Tbl st_2413 (A0.setP 0 0) 1 T 0 d979_l0 = true := checkDesubChildren_cons_of d983_ok d979_l1_ok
private def d979 : DesubTree := BS 1 d979_l0
private theorem d979_ok : checkDesubTree certSigmaS1Tbl st_2413 (A0.setP 0 0) d979 = true := checkDesubTree_branchS_of rfl d979_l0_ok
private def d961_l0 : List DesubTree := d979 :: d961_l1
private theorem d961_l0_ok : checkDesubChildren certSigmaS1Tbl st_2413 A0 0 F 0 d961_l0 = true := checkDesubChildren_cons_of d979_ok d961_l1_ok
private def d961 : DesubTree := BP 0 d961_l0
private theorem d961_ok : checkDesubTree certSigmaS1Tbl st_2413 A0 d961 = true := checkDesubTree_branchP_of rfl d961_l0_ok
private theorem st_2413_ok : ∃ st mv, certSigmaS1Tbl.get 2413 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2413) (mv := MD d961) rfl (checkSigmaMove_desub_of rfl d961_ok)

private def st_2414 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d984_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d984_tl_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 7 d984_tl = true := rfl
private def d985 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d985_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 6) d985 = true := rfl
private def d984_l6 : List DesubTree := d985 :: d984_tl
private theorem d984_l6_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 6 d984_l6 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d986 : DesubTree := (DR 0)
private theorem d986_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 5) d986 = true := rfl
private def d984_l5 : List DesubTree := d986 :: d984_l6
private theorem d984_l5_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 5 d984_l5 = true := checkDesubChildren_cons_of d986_ok d984_l6_ok
private def d987 : DesubTree := (DR 0)
private theorem d987_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 4) d987 = true := rfl
private def d984_l4 : List DesubTree := d987 :: d984_l5
private theorem d984_l4_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 4 d984_l4 = true := checkDesubChildren_cons_of d987_ok d984_l5_ok
private def d988_tl : List DesubTree := [(DG 1 0)]
private theorem d988_tl_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 10 d988_tl = true := rfl
private def d989_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d989_tl_ok : checkDesubChildren certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 9) 2 F 0 d989_tl = true := rfl
private def d989 : DesubTree := BP 2 d989_tl
private theorem d989_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 9) d989 = true := checkDesubTree_branchP_of rfl d989_tl_ok
private def d988_l9 : List DesubTree := d989 :: d988_tl
private theorem d988_l9_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 9 d988_l9 = true := checkDesubChildren_cons_of d989_ok d988_tl_ok
private def d990 : DesubTree := (DG 1 0)
private theorem d990_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 8) d990 = true := rfl
private def d988_l8 : List DesubTree := d990 :: d988_l9
private theorem d988_l8_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 8 d988_l8 = true := checkDesubChildren_cons_of d990_ok d988_l9_ok
private def d991 : DesubTree := (DG 1 0)
private theorem d991_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 7) d991 = true := rfl
private def d988_l7 : List DesubTree := d991 :: d988_l8
private theorem d988_l7_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 7 d988_l7 = true := checkDesubChildren_cons_of d991_ok d988_l8_ok
private def d992 : DesubTree := (DG 1 0)
private theorem d992_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 6) d992 = true := rfl
private def d988_l6 : List DesubTree := d992 :: d988_l7
private theorem d988_l6_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 6 d988_l6 = true := checkDesubChildren_cons_of d992_ok d988_l7_ok
private def d993 : DesubTree := (DG 1 0)
private theorem d993_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 5) d993 = true := rfl
private def d988_l5 : List DesubTree := d993 :: d988_l6
private theorem d988_l5_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 5 d988_l5 = true := checkDesubChildren_cons_of d993_ok d988_l6_ok
private def d994 : DesubTree := (DG 1 0)
private theorem d994_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 4) d994 = true := rfl
private def d988_l4 : List DesubTree := d994 :: d988_l5
private theorem d988_l4_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 4 d988_l4 = true := checkDesubChildren_cons_of d994_ok d988_l5_ok
private def d995 : DesubTree := (DG 1 0)
private theorem d995_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 3) d995 = true := rfl
private def d988_l3 : List DesubTree := d995 :: d988_l4
private theorem d988_l3_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 3 d988_l3 = true := checkDesubChildren_cons_of d995_ok d988_l4_ok
private def d996 : DesubTree := (DG 1 0)
private theorem d996_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 2) d996 = true := rfl
private def d988_l2 : List DesubTree := d996 :: d988_l3
private theorem d988_l2_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 2 d988_l2 = true := checkDesubChildren_cons_of d996_ok d988_l3_ok
private def d997 : DesubTree := (DG 1 0)
private theorem d997_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 1) d997 = true := rfl
private def d988_l1 : List DesubTree := d997 :: d988_l2
private theorem d988_l1_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 1 d988_l1 = true := checkDesubChildren_cons_of d997_ok d988_l2_ok
private def d998 : DesubTree := (DG 1 0)
private theorem d998_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 3).setS 1 0) d998 = true := rfl
private def d988_l0 : List DesubTree := d998 :: d988_l1
private theorem d988_l0_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 3) 1 T 0 d988_l0 = true := checkDesubChildren_cons_of d998_ok d988_l1_ok
private def d988 : DesubTree := BS 1 d988_l0
private theorem d988_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 3) d988 = true := checkDesubTree_branchS_of rfl d988_l0_ok
private def d984_l3 : List DesubTree := d988 :: d984_l4
private theorem d984_l3_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 3 d984_l3 = true := checkDesubChildren_cons_of d988_ok d984_l4_ok
private def d999 : DesubTree := (DR 0)
private theorem d999_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 2) d999 = true := rfl
private def d984_l2 : List DesubTree := d999 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 2 d984_l2 = true := checkDesubChildren_cons_of d999_ok d984_l3_ok
private def d1000_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d1000_tl_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 6 d1000_tl = true := rfl
private def d1001 : DesubTree := (DG 1 0)
private theorem d1001_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 5) d1001 = true := rfl
private def d1000_l5 : List DesubTree := d1001 :: d1000_tl
private theorem d1000_l5_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 5 d1000_l5 = true := checkDesubChildren_cons_of d1001_ok d1000_tl_ok
private def d1002 : DesubTree := (DG 1 0)
private theorem d1002_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 4) d1002 = true := rfl
private def d1000_l4 : List DesubTree := d1002 :: d1000_l5
private theorem d1000_l4_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 4 d1000_l4 = true := checkDesubChildren_cons_of d1002_ok d1000_l5_ok
private def d1003 : DesubTree := (DG 1 0)
private theorem d1003_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 3) d1003 = true := rfl
private def d1000_l3 : List DesubTree := d1003 :: d1000_l4
private theorem d1000_l3_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 3 d1000_l3 = true := checkDesubChildren_cons_of d1003_ok d1000_l4_ok
private def d1004 : DesubTree := (DG 1 0)
private theorem d1004_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 2) d1004 = true := rfl
private def d1000_l2 : List DesubTree := d1004 :: d1000_l3
private theorem d1000_l2_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 2 d1000_l2 = true := checkDesubChildren_cons_of d1004_ok d1000_l3_ok
private def d1005 : DesubTree := (DG 1 0)
private theorem d1005_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 1) d1005 = true := rfl
private def d1000_l1 : List DesubTree := d1005 :: d1000_l2
private theorem d1000_l1_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 1 d1000_l1 = true := checkDesubChildren_cons_of d1005_ok d1000_l2_ok
private def d1006 : DesubTree := (DG 1 0)
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 1).setS 1 0) d1006 = true := rfl
private def d1000_l0 : List DesubTree := d1006 :: d1000_l1
private theorem d1000_l0_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 1) 1 T 0 d1000_l0 = true := checkDesubChildren_cons_of d1006_ok d1000_l1_ok
private def d1000 : DesubTree := BS 1 d1000_l0
private theorem d1000_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 1) d1000 = true := checkDesubTree_branchS_of rfl d1000_l0_ok
private def d984_l1 : List DesubTree := d1000 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 1 d984_l1 = true := checkDesubChildren_cons_of d1000_ok d984_l2_ok
private def d1007_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1007_tl_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 0) 1 T 4 d1007_tl = true := rfl
private def d1008 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 0).setS 1 3) d1008 = true := rfl
private def d1007_l3 : List DesubTree := d1008 :: d1007_tl
private theorem d1007_l3_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 0) 1 T 3 d1007_l3 = true := checkDesubChildren_cons_of d1008_ok d1007_tl_ok
private def d1009 : DesubTree := (DG 1 0)
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 0).setS 1 2) d1009 = true := rfl
private def d1007_l2 : List DesubTree := d1009 :: d1007_l3
private theorem d1007_l2_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 0) 1 T 2 d1007_l2 = true := checkDesubChildren_cons_of d1009_ok d1007_l3_ok
private def d1010 : DesubTree := (DG 1 0)
private theorem d1010_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 0).setS 1 1) d1010 = true := rfl
private def d1007_l1 : List DesubTree := d1010 :: d1007_l2
private theorem d1007_l1_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 0) 1 T 1 d1007_l1 = true := checkDesubChildren_cons_of d1010_ok d1007_l2_ok
private def d1011 : DesubTree := (DG 1 0)
private theorem d1011_ok : checkDesubTree certSigmaS1Tbl st_2414 ((A0.setP 0 0).setS 1 0) d1011 = true := rfl
private def d1007_l0 : List DesubTree := d1011 :: d1007_l1
private theorem d1007_l0_ok : checkDesubChildren certSigmaS1Tbl st_2414 (A0.setP 0 0) 1 T 0 d1007_l0 = true := checkDesubChildren_cons_of d1011_ok d1007_l1_ok
private def d1007 : DesubTree := BS 1 d1007_l0
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl st_2414 (A0.setP 0 0) d1007 = true := checkDesubTree_branchS_of rfl d1007_l0_ok
private def d984_l0 : List DesubTree := d1007 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS1Tbl st_2414 A0 0 F 0 d984_l0 = true := checkDesubChildren_cons_of d1007_ok d984_l1_ok
private def d984 : DesubTree := BP 0 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS1Tbl st_2414 A0 d984 = true := checkDesubTree_branchP_of rfl d984_l0_ok
private theorem st_2414_ok : ∃ st mv, certSigmaS1Tbl.get 2414 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2414) (mv := MD d984) rfl (checkSigmaMove_desub_of rfl d984_ok)

private def st_2415 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 7)
private def d1012_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d1012_tl_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 7 d1012_tl = true := rfl
private def d1013 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1013_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 6) d1013 = true := rfl
private def d1012_l6 : List DesubTree := d1013 :: d1012_tl
private theorem d1012_l6_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 6 d1012_l6 = true := checkDesubChildren_cons_of d1013_ok d1012_tl_ok
private def d1014 : DesubTree := (DR 0)
private theorem d1014_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 5) d1014 = true := rfl
private def d1012_l5 : List DesubTree := d1014 :: d1012_l6
private theorem d1012_l5_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 5 d1012_l5 = true := checkDesubChildren_cons_of d1014_ok d1012_l6_ok
private def d1015 : DesubTree := (DR 0)
private theorem d1015_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 4) d1015 = true := rfl
private def d1012_l4 : List DesubTree := d1015 :: d1012_l5
private theorem d1012_l4_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 4 d1012_l4 = true := checkDesubChildren_cons_of d1015_ok d1012_l5_ok
private def d1016_tl : List DesubTree := [(DG 1 0)]
private theorem d1016_tl_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 10 d1016_tl = true := rfl
private def d1017_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d1017_tl_ok : checkDesubChildren certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 9) 2 F 0 d1017_tl = true := rfl
private def d1017 : DesubTree := BP 2 d1017_tl
private theorem d1017_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 9) d1017 = true := checkDesubTree_branchP_of rfl d1017_tl_ok
private def d1016_l9 : List DesubTree := d1017 :: d1016_tl
private theorem d1016_l9_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 9 d1016_l9 = true := checkDesubChildren_cons_of d1017_ok d1016_tl_ok
private def d1018 : DesubTree := (DG 1 0)
private theorem d1018_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 8) d1018 = true := rfl
private def d1016_l8 : List DesubTree := d1018 :: d1016_l9
private theorem d1016_l8_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 8 d1016_l8 = true := checkDesubChildren_cons_of d1018_ok d1016_l9_ok
private def d1019 : DesubTree := (DG 1 0)
private theorem d1019_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 7) d1019 = true := rfl
private def d1016_l7 : List DesubTree := d1019 :: d1016_l8
private theorem d1016_l7_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 7 d1016_l7 = true := checkDesubChildren_cons_of d1019_ok d1016_l8_ok
private def d1020 : DesubTree := (DG 1 0)
private theorem d1020_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 6) d1020 = true := rfl
private def d1016_l6 : List DesubTree := d1020 :: d1016_l7
private theorem d1016_l6_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 6 d1016_l6 = true := checkDesubChildren_cons_of d1020_ok d1016_l7_ok
private def d1021 : DesubTree := (DG 1 0)
private theorem d1021_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 5) d1021 = true := rfl
private def d1016_l5 : List DesubTree := d1021 :: d1016_l6
private theorem d1016_l5_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 5 d1016_l5 = true := checkDesubChildren_cons_of d1021_ok d1016_l6_ok
private def d1022 : DesubTree := (DG 1 0)
private theorem d1022_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 4) d1022 = true := rfl
private def d1016_l4 : List DesubTree := d1022 :: d1016_l5
private theorem d1016_l4_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 4 d1016_l4 = true := checkDesubChildren_cons_of d1022_ok d1016_l5_ok
private def d1023 : DesubTree := (DG 1 0)
private theorem d1023_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 3) d1023 = true := rfl
private def d1016_l3 : List DesubTree := d1023 :: d1016_l4
private theorem d1016_l3_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 3 d1016_l3 = true := checkDesubChildren_cons_of d1023_ok d1016_l4_ok
private def d1024 : DesubTree := (DG 1 0)
private theorem d1024_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 2) d1024 = true := rfl
private def d1016_l2 : List DesubTree := d1024 :: d1016_l3
private theorem d1016_l2_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 2 d1016_l2 = true := checkDesubChildren_cons_of d1024_ok d1016_l3_ok
private def d1025 : DesubTree := (DG 1 0)
private theorem d1025_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 1) d1025 = true := rfl
private def d1016_l1 : List DesubTree := d1025 :: d1016_l2
private theorem d1016_l1_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 1 d1016_l1 = true := checkDesubChildren_cons_of d1025_ok d1016_l2_ok
private def d1026 : DesubTree := (DG 1 0)
private theorem d1026_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 3).setS 1 0) d1026 = true := rfl
private def d1016_l0 : List DesubTree := d1026 :: d1016_l1
private theorem d1016_l0_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 3) 1 T 0 d1016_l0 = true := checkDesubChildren_cons_of d1026_ok d1016_l1_ok
private def d1016 : DesubTree := BS 1 d1016_l0
private theorem d1016_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 3) d1016 = true := checkDesubTree_branchS_of rfl d1016_l0_ok
private def d1012_l3 : List DesubTree := d1016 :: d1012_l4
private theorem d1012_l3_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 3 d1012_l3 = true := checkDesubChildren_cons_of d1016_ok d1012_l4_ok
private def d1027 : DesubTree := (DR 0)
private theorem d1027_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 2) d1027 = true := rfl
private def d1012_l2 : List DesubTree := d1027 :: d1012_l3
private theorem d1012_l2_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 2 d1012_l2 = true := checkDesubChildren_cons_of d1027_ok d1012_l3_ok
private def d1028_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0),(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0),(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d1028_tl_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 6 d1028_tl = true := rfl
private def d1029 : DesubTree := (DG 1 0)
private theorem d1029_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 5) d1029 = true := rfl
private def d1028_l5 : List DesubTree := d1029 :: d1028_tl
private theorem d1028_l5_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 5 d1028_l5 = true := checkDesubChildren_cons_of d1029_ok d1028_tl_ok
private def d1030 : DesubTree := (DG 1 0)
private theorem d1030_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 4) d1030 = true := rfl
private def d1028_l4 : List DesubTree := d1030 :: d1028_l5
private theorem d1028_l4_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 4 d1028_l4 = true := checkDesubChildren_cons_of d1030_ok d1028_l5_ok
private def d1031 : DesubTree := (DG 1 0)
private theorem d1031_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 3) d1031 = true := rfl
private def d1028_l3 : List DesubTree := d1031 :: d1028_l4
private theorem d1028_l3_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 3 d1028_l3 = true := checkDesubChildren_cons_of d1031_ok d1028_l4_ok
private def d1032 : DesubTree := (DG 1 0)
private theorem d1032_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 2) d1032 = true := rfl
private def d1028_l2 : List DesubTree := d1032 :: d1028_l3
private theorem d1028_l2_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 2 d1028_l2 = true := checkDesubChildren_cons_of d1032_ok d1028_l3_ok
private def d1033 : DesubTree := (DG 1 0)
private theorem d1033_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 1) d1033 = true := rfl
private def d1028_l1 : List DesubTree := d1033 :: d1028_l2
private theorem d1028_l1_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 1 d1028_l1 = true := checkDesubChildren_cons_of d1033_ok d1028_l2_ok
private def d1034 : DesubTree := (DG 1 0)
private theorem d1034_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 1).setS 1 0) d1034 = true := rfl
private def d1028_l0 : List DesubTree := d1034 :: d1028_l1
private theorem d1028_l0_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 1) 1 T 0 d1028_l0 = true := checkDesubChildren_cons_of d1034_ok d1028_l1_ok
private def d1028 : DesubTree := BS 1 d1028_l0
private theorem d1028_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 1) d1028 = true := checkDesubTree_branchS_of rfl d1028_l0_ok
private def d1012_l1 : List DesubTree := d1028 :: d1012_l2
private theorem d1012_l1_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 1 d1012_l1 = true := checkDesubChildren_cons_of d1028_ok d1012_l2_ok
private def d1035_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1035_tl_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 0) 1 T 4 d1035_tl = true := rfl
private def d1036 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d1036_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 0).setS 1 3) d1036 = true := rfl
private def d1035_l3 : List DesubTree := d1036 :: d1035_tl
private theorem d1035_l3_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 0) 1 T 3 d1035_l3 = true := checkDesubChildren_cons_of d1036_ok d1035_tl_ok
private def d1037 : DesubTree := (DG 1 0)
private theorem d1037_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 0).setS 1 2) d1037 = true := rfl
private def d1035_l2 : List DesubTree := d1037 :: d1035_l3
private theorem d1035_l2_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 0) 1 T 2 d1035_l2 = true := checkDesubChildren_cons_of d1037_ok d1035_l3_ok
private def d1038 : DesubTree := (DG 1 0)
private theorem d1038_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 0).setS 1 1) d1038 = true := rfl
private def d1035_l1 : List DesubTree := d1038 :: d1035_l2
private theorem d1035_l1_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 0) 1 T 1 d1035_l1 = true := checkDesubChildren_cons_of d1038_ok d1035_l2_ok
private def d1039 : DesubTree := (DG 1 0)
private theorem d1039_ok : checkDesubTree certSigmaS1Tbl st_2415 ((A0.setP 0 0).setS 1 0) d1039 = true := rfl
private def d1035_l0 : List DesubTree := d1039 :: d1035_l1
private theorem d1035_l0_ok : checkDesubChildren certSigmaS1Tbl st_2415 (A0.setP 0 0) 1 T 0 d1035_l0 = true := checkDesubChildren_cons_of d1039_ok d1035_l1_ok
private def d1035 : DesubTree := BS 1 d1035_l0
private theorem d1035_ok : checkDesubTree certSigmaS1Tbl st_2415 (A0.setP 0 0) d1035 = true := checkDesubTree_branchS_of rfl d1035_l0_ok
private def d1012_l0 : List DesubTree := d1035 :: d1012_l1
private theorem d1012_l0_ok : checkDesubChildren certSigmaS1Tbl st_2415 A0 0 F 0 d1012_l0 = true := checkDesubChildren_cons_of d1035_ok d1012_l1_ok
private def d1012 : DesubTree := BP 0 d1012_l0
private theorem d1012_ok : checkDesubTree certSigmaS1Tbl st_2415 A0 d1012 = true := checkDesubTree_branchP_of rfl d1012_l0_ok
private theorem st_2415_ok : ∃ st mv, certSigmaS1Tbl.get 2415 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2415) (mv := MD d1012) rfl (checkSigmaMove_desub_of rfl d1012_ok)

theorem sigmaS1P34_ok :
    ∀ i, 2341 ≤ i → i < 2416 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2378
  · 
    by_cases h1 : i < 2360
    · 
      by_cases h2 : i < 2349
      · 
        by_cases h3 : i < 2345
        · 
          by_cases h4 : i < 2343
          · 
            by_cases h5 : i < 2342
            · exact (by omega : 2341 = i) ▸ st_2341_ok
            · exact (by omega : 2342 = i) ▸ st_2342_ok
          · 
            by_cases h6 : i < 2344
            · exact (by omega : 2343 = i) ▸ st_2343_ok
            · exact (by omega : 2344 = i) ▸ st_2344_ok
        · 
          by_cases h7 : i < 2347
          · 
            by_cases h8 : i < 2346
            · exact (by omega : 2345 = i) ▸ st_2345_ok
            · exact (by omega : 2346 = i) ▸ st_2346_ok
          · 
            by_cases h9 : i < 2348
            · exact (by omega : 2347 = i) ▸ st_2347_ok
            · exact (by omega : 2348 = i) ▸ st_2348_ok
      · 
        by_cases h10 : i < 2354
        · 
          by_cases h11 : i < 2352
          · 
            by_cases h12 : i < 2350
            · exact (by omega : 2349 = i) ▸ st_2349_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2352; omega)
          · 
            by_cases h13 : i < 2353
            · exact (by omega : 2352 = i) ▸ st_2352_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2354; omega)
        · 
          by_cases h14 : i < 2357
          · 
            by_cases h15 : i < 2355
            · exact (by omega : 2354 = i) ▸ st_2354_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2357; omega)
          · 
            by_cases h16 : i < 2358
            · exact (by omega : 2357 = i) ▸ st_2357_ok
            · 
              by_cases h17 : i < 2359
              · exact (by omega : 2358 = i) ▸ st_2358_ok
              · exact (by omega : 2359 = i) ▸ st_2359_ok
    · 
      by_cases h18 : i < 2369
      · 
        by_cases h19 : i < 2364
        · 
          by_cases h20 : i < 2362
          · 
            by_cases h21 : i < 2361
            · exact (by omega : 2360 = i) ▸ st_2360_ok
            · exact (by omega : 2361 = i) ▸ st_2361_ok
          · 
            by_cases h22 : i < 2363
            · exact (by omega : 2362 = i) ▸ st_2362_ok
            · exact (by omega : 2363 = i) ▸ st_2363_ok
        · 
          by_cases h23 : i < 2366
          · 
            by_cases h24 : i < 2365
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2365; omega)
            · exact (by omega : 2365 = i) ▸ st_2365_ok
          · 
            by_cases h25 : i < 2367
            · exact (by omega : 2366 = i) ▸ st_2366_ok
            · 
              by_cases h26 : i < 2368
              · exact (by omega : 2367 = i) ▸ st_2367_ok
              · exact (by omega : 2368 = i) ▸ st_2368_ok
      · 
        by_cases h27 : i < 2373
        · 
          by_cases h28 : i < 2371
          · 
            by_cases h29 : i < 2370
            · exact (by omega : 2369 = i) ▸ st_2369_ok
            · exact (by omega : 2370 = i) ▸ st_2370_ok
          · 
            by_cases h30 : i < 2372
            · exact (by omega : 2371 = i) ▸ st_2371_ok
            · exact (by omega : 2372 = i) ▸ st_2372_ok
        · 
          by_cases h31 : i < 2375
          · 
            by_cases h32 : i < 2374
            · exact (by omega : 2373 = i) ▸ st_2373_ok
            · exact (by omega : 2374 = i) ▸ st_2374_ok
          · 
            by_cases h33 : i < 2376
            · exact (by omega : 2375 = i) ▸ st_2375_ok
            · 
              by_cases h34 : i < 2377
              · exact (by omega : 2376 = i) ▸ st_2376_ok
              · exact (by omega : 2377 = i) ▸ st_2377_ok
  · 
    by_cases h35 : i < 2398
    · 
      by_cases h36 : i < 2389
      · 
        by_cases h37 : i < 2383
        · 
          by_cases h38 : i < 2380
          · 
            by_cases h39 : i < 2379
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2379; omega)
            · exact (by omega : 2379 = i) ▸ st_2379_ok
          · 
            by_cases h40 : i < 2382
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2382; omega)
            · exact (by omega : 2382 = i) ▸ st_2382_ok
        · 
          by_cases h41 : i < 2386
          · 
            by_cases h42 : i < 2385
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2385; omega)
            · exact (by omega : 2385 = i) ▸ st_2385_ok
          · 
            by_cases h43 : i < 2387
            · exact (by omega : 2386 = i) ▸ st_2386_ok
            · 
              by_cases h44 : i < 2388
              · exact (by omega : 2387 = i) ▸ st_2387_ok
              · exact (by omega : 2388 = i) ▸ st_2388_ok
      · 
        by_cases h45 : i < 2393
        · 
          by_cases h46 : i < 2391
          · 
            by_cases h47 : i < 2390
            · exact (by omega : 2389 = i) ▸ st_2389_ok
            · exact (by omega : 2390 = i) ▸ st_2390_ok
          · 
            by_cases h48 : i < 2392
            · exact (by omega : 2391 = i) ▸ st_2391_ok
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2393; omega)
        · 
          by_cases h49 : i < 2395
          · 
            by_cases h50 : i < 2394
            · exact (by omega : 2393 = i) ▸ st_2393_ok
            · exact (by omega : 2394 = i) ▸ st_2394_ok
          · 
            by_cases h51 : i < 2396
            · exact (by omega : 2395 = i) ▸ st_2395_ok
            · 
              by_cases h52 : i < 2397
              · exact (by omega : 2396 = i) ▸ st_2396_ok
              · exact (by omega : 2397 = i) ▸ st_2397_ok
    · 
      by_cases h53 : i < 2407
      · 
        by_cases h54 : i < 2402
        · 
          by_cases h55 : i < 2400
          · 
            by_cases h56 : i < 2399
            · exact (by omega : 2398 = i) ▸ st_2398_ok
            · exact (by omega : 2399 = i) ▸ st_2399_ok
          · 
            by_cases h57 : i < 2401
            · exact (by omega : 2400 = i) ▸ st_2400_ok
            · exact (by omega : 2401 = i) ▸ st_2401_ok
        · 
          by_cases h58 : i < 2404
          · 
            by_cases h59 : i < 2403
            · exact (by omega : 2402 = i) ▸ st_2402_ok
            · exact (by omega : 2403 = i) ▸ st_2403_ok
          · 
            by_cases h60 : i < 2405
            · exact (by omega : 2404 = i) ▸ st_2404_ok
            · 
              by_cases h61 : i < 2406
              · exact (by omega : 2405 = i) ▸ st_2405_ok
              · exact (by omega : 2406 = i) ▸ st_2406_ok
      · 
        by_cases h62 : i < 2411
        · 
          by_cases h63 : i < 2409
          · 
            by_cases h64 : i < 2408
            · exact (by omega : 2407 = i) ▸ st_2407_ok
            · exact (by omega : 2408 = i) ▸ st_2408_ok
          · 
            by_cases h65 : i < 2410
            · exact (by omega : 2409 = i) ▸ st_2409_ok
            · exact (by omega : 2410 = i) ▸ st_2410_ok
        · 
          by_cases h66 : i < 2413
          · 
            by_cases h67 : i < 2412
            · exact (by omega : 2411 = i) ▸ st_2411_ok
            · exact (by omega : 2412 = i) ▸ st_2412_ok
          · 
            by_cases h68 : i < 2414
            · exact (by omega : 2413 = i) ▸ st_2413_ok
            · 
              by_cases h69 : i < 2415
              · exact (by omega : 2414 = i) ▸ st_2414_ok
              · exact (by omega : 2415 = i) ▸ st_2415_ok

end SigmaS1P34

end XYXAvoid
