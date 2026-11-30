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
# Pure-Kernel `W_sigma` Verification Part 36 for `S1` (states 2500..2590)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P36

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

private def st_2500 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T])] 7)
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 7 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 1)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 8 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 674 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 7) 1 T 0 d2_tl = true := rfl
private def d2 : DesubTree := BS 1 d2_tl
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 7) d2 = true := checkDesubTree_branchS_of rfl d2_tl_ok
private def d1_l7 : List DesubTree := d2 :: d1_tl
private theorem d1_l7_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 7 d1_l7 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 1)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 6) d3 = true := rfl
private def d1_l6 : List DesubTree := d3 :: d1_l7
private theorem d1_l6_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 6 d1_l6 = true := checkDesubChildren_cons_of d3_ok d1_l7_ok
private def d4 : DesubTree := (DG 2 1)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 5) d4 = true := rfl
private def d1_l5 : List DesubTree := d4 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 5 d1_l5 = true := checkDesubChildren_cons_of d4_ok d1_l6_ok
private def d5 : DesubTree := (DG 2 1)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 4) d5 = true := rfl
private def d1_l4 : List DesubTree := d5 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 4 d1_l4 = true := checkDesubChildren_cons_of d5_ok d1_l5_ok
private def d6 : DesubTree := (DG 2 1)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 3) d6 = true := rfl
private def d1_l3 : List DesubTree := d6 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 3 d1_l3 = true := checkDesubChildren_cons_of d6_ok d1_l4_ok
private def d7 : DesubTree := (DG 2 1)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 2) d7 = true := rfl
private def d1_l2 : List DesubTree := d7 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 2 d1_l2 = true := checkDesubChildren_cons_of d7_ok d1_l3_ok
private def d8 : DesubTree := (DG 2 1)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 1) d8 = true := rfl
private def d1_l1 : List DesubTree := d8 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 1 d1_l1 = true := checkDesubChildren_cons_of d8_ok d1_l2_ok
private def d9 : DesubTree := (DG 2 1)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2500 ((A0.setS 0 6).setP 1 0) d9 = true := rfl
private def d1_l0 : List DesubTree := d9 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl st_2500 (A0.setS 0 6) 1 F 0 d1_l0 = true := checkDesubChildren_cons_of d9_ok d1_l1_ok
private def d1 : DesubTree := BP 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 6) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 5) d10 = true := rfl
private def d0_l5 : List DesubTree := d10 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d10_ok d0_l6_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 4) d11 = true := rfl
private def d0_l4 : List DesubTree := d11 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d11_ok d0_l5_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 3) d12 = true := rfl
private def d0_l3 : List DesubTree := d12 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d12_ok d0_l4_ok
private def d13 : DesubTree := (DL 0)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 2) d13 = true := rfl
private def d0_l2 : List DesubTree := d13 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d13_ok d0_l3_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 1) d14 = true := rfl
private def d0_l1 : List DesubTree := d14 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d14_ok d0_l2_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2500 (A0.setS 0 0) d15 = true := rfl
private def d0_l0 : List DesubTree := d15 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_2500 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d15_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2500 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_2500_ok : ∃ st mv, certSigmaS1Tbl.get 2500 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2500) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_2501 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d16_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 7 d16_tl = true := rfl
private def d17_tl : List DesubTree := [(DG 2 1)]
private theorem d17_tl_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 8 d17_tl = true := rfl
private def d18_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2751 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 7) 1 T 0 d18_tl = true := rfl
private def d18 : DesubTree := BS 1 d18_tl
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 7) d18 = true := checkDesubTree_branchS_of rfl d18_tl_ok
private def d17_l7 : List DesubTree := d18 :: d17_tl
private theorem d17_l7_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 7 d17_l7 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d19 : DesubTree := (DG 2 1)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 6) d19 = true := rfl
private def d17_l6 : List DesubTree := d19 :: d17_l7
private theorem d17_l6_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 6 d17_l6 = true := checkDesubChildren_cons_of d19_ok d17_l7_ok
private def d20 : DesubTree := (DG 2 1)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 5) d20 = true := rfl
private def d17_l5 : List DesubTree := d20 :: d17_l6
private theorem d17_l5_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 5 d17_l5 = true := checkDesubChildren_cons_of d20_ok d17_l6_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 4) d21 = true := rfl
private def d17_l4 : List DesubTree := d21 :: d17_l5
private theorem d17_l4_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 4 d17_l4 = true := checkDesubChildren_cons_of d21_ok d17_l5_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 3) d22 = true := rfl
private def d17_l3 : List DesubTree := d22 :: d17_l4
private theorem d17_l3_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 3 d17_l3 = true := checkDesubChildren_cons_of d22_ok d17_l4_ok
private def d23 : DesubTree := (DG 2 1)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 2) d23 = true := rfl
private def d17_l2 : List DesubTree := d23 :: d17_l3
private theorem d17_l2_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 2 d17_l2 = true := checkDesubChildren_cons_of d23_ok d17_l3_ok
private def d24 : DesubTree := (DG 2 1)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 1) d24 = true := rfl
private def d17_l1 : List DesubTree := d24 :: d17_l2
private theorem d17_l1_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 1 d17_l1 = true := checkDesubChildren_cons_of d24_ok d17_l2_ok
private def d25 : DesubTree := (DG 2 1)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2501 ((A0.setS 0 6).setP 1 0) d25 = true := rfl
private def d17_l0 : List DesubTree := d25 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS1Tbl st_2501 (A0.setS 0 6) 1 F 0 d17_l0 = true := checkDesubChildren_cons_of d25_ok d17_l1_ok
private def d17 : DesubTree := BP 1 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 6) d17 = true := checkDesubTree_branchP_of rfl d17_l0_ok
private def d16_l6 : List DesubTree := d17 :: d16_tl
private theorem d16_l6_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 6 d16_l6 = true := checkDesubChildren_cons_of d17_ok d16_tl_ok
private def d26 : DesubTree := (DL 0)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 5) d26 = true := rfl
private def d16_l5 : List DesubTree := d26 :: d16_l6
private theorem d16_l5_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 5 d16_l5 = true := checkDesubChildren_cons_of d26_ok d16_l6_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 4) d27 = true := rfl
private def d16_l4 : List DesubTree := d27 :: d16_l5
private theorem d16_l4_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 4 d16_l4 = true := checkDesubChildren_cons_of d27_ok d16_l5_ok
private def d28 : DesubTree := (DL 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 3) d28 = true := rfl
private def d16_l3 : List DesubTree := d28 :: d16_l4
private theorem d16_l3_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 3 d16_l3 = true := checkDesubChildren_cons_of d28_ok d16_l4_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 2) d29 = true := rfl
private def d16_l2 : List DesubTree := d29 :: d16_l3
private theorem d16_l2_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 2 d16_l2 = true := checkDesubChildren_cons_of d29_ok d16_l3_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 1) d30 = true := rfl
private def d16_l1 : List DesubTree := d30 :: d16_l2
private theorem d16_l1_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 1 d16_l1 = true := checkDesubChildren_cons_of d30_ok d16_l2_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2501 (A0.setS 0 0) d31 = true := rfl
private def d16_l0 : List DesubTree := d31 :: d16_l1
private theorem d16_l0_ok : checkDesubChildren certSigmaS1Tbl st_2501 A0 0 T 0 d16_l0 = true := checkDesubChildren_cons_of d31_ok d16_l1_ok
private def d16 : DesubTree := BS 0 d16_l0
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2501 A0 d16 = true := checkDesubTree_branchS_of rfl d16_l0_ok
private theorem st_2501_ok : ∃ st mv, certSigmaS1Tbl.get 2501 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2501) (mv := MD d16) rfl (checkSigmaMove_desub_of rfl d16_ok)

private def st_2502 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d32_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d32_tl_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 7 d32_tl = true := rfl
private def d33_tl : List DesubTree := [(DG 2 1)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 8 d33_tl = true := rfl
private def d34_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 682 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 7) 1 T 0 d34_tl = true := rfl
private def d34 : DesubTree := BS 1 d34_tl
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 7) d34 = true := checkDesubTree_branchS_of rfl d34_tl_ok
private def d33_l7 : List DesubTree := d34 :: d33_tl
private theorem d33_l7_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 7 d33_l7 = true := checkDesubChildren_cons_of d34_ok d33_tl_ok
private def d35 : DesubTree := (DG 2 1)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 6) d35 = true := rfl
private def d33_l6 : List DesubTree := d35 :: d33_l7
private theorem d33_l6_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 6 d33_l6 = true := checkDesubChildren_cons_of d35_ok d33_l7_ok
private def d36 : DesubTree := (DG 2 1)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 5) d36 = true := rfl
private def d33_l5 : List DesubTree := d36 :: d33_l6
private theorem d33_l5_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 5 d33_l5 = true := checkDesubChildren_cons_of d36_ok d33_l6_ok
private def d37 : DesubTree := (DG 2 1)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 4) d37 = true := rfl
private def d33_l4 : List DesubTree := d37 :: d33_l5
private theorem d33_l4_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 4 d33_l4 = true := checkDesubChildren_cons_of d37_ok d33_l5_ok
private def d38 : DesubTree := (DG 2 1)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 3) d38 = true := rfl
private def d33_l3 : List DesubTree := d38 :: d33_l4
private theorem d33_l3_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 3 d33_l3 = true := checkDesubChildren_cons_of d38_ok d33_l4_ok
private def d39 : DesubTree := (DG 2 1)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 2) d39 = true := rfl
private def d33_l2 : List DesubTree := d39 :: d33_l3
private theorem d33_l2_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 2 d33_l2 = true := checkDesubChildren_cons_of d39_ok d33_l3_ok
private def d40 : DesubTree := (DG 2 1)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 1) d40 = true := rfl
private def d33_l1 : List DesubTree := d40 :: d33_l2
private theorem d33_l1_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 1 d33_l1 = true := checkDesubChildren_cons_of d40_ok d33_l2_ok
private def d41 : DesubTree := (DG 2 1)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2502 ((A0.setS 0 6).setP 1 0) d41 = true := rfl
private def d33_l0 : List DesubTree := d41 :: d33_l1
private theorem d33_l0_ok : checkDesubChildren certSigmaS1Tbl st_2502 (A0.setS 0 6) 1 F 0 d33_l0 = true := checkDesubChildren_cons_of d41_ok d33_l1_ok
private def d33 : DesubTree := BP 1 d33_l0
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 6) d33 = true := checkDesubTree_branchP_of rfl d33_l0_ok
private def d32_l6 : List DesubTree := d33 :: d32_tl
private theorem d32_l6_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 6 d32_l6 = true := checkDesubChildren_cons_of d33_ok d32_tl_ok
private def d42 : DesubTree := (DL 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 5) d42 = true := rfl
private def d32_l5 : List DesubTree := d42 :: d32_l6
private theorem d32_l5_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 5 d32_l5 = true := checkDesubChildren_cons_of d42_ok d32_l6_ok
private def d43 : DesubTree := (DL 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 4) d43 = true := rfl
private def d32_l4 : List DesubTree := d43 :: d32_l5
private theorem d32_l4_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 4 d32_l4 = true := checkDesubChildren_cons_of d43_ok d32_l5_ok
private def d44 : DesubTree := (DL 0)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 3) d44 = true := rfl
private def d32_l3 : List DesubTree := d44 :: d32_l4
private theorem d32_l3_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 3 d32_l3 = true := checkDesubChildren_cons_of d44_ok d32_l4_ok
private def d45 : DesubTree := (DL 0)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 2) d45 = true := rfl
private def d32_l2 : List DesubTree := d45 :: d32_l3
private theorem d32_l2_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 2 d32_l2 = true := checkDesubChildren_cons_of d45_ok d32_l3_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 1) d46 = true := rfl
private def d32_l1 : List DesubTree := d46 :: d32_l2
private theorem d32_l1_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 1 d32_l1 = true := checkDesubChildren_cons_of d46_ok d32_l2_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2502 (A0.setS 0 0) d47 = true := rfl
private def d32_l0 : List DesubTree := d47 :: d32_l1
private theorem d32_l0_ok : checkDesubChildren certSigmaS1Tbl st_2502 A0 0 T 0 d32_l0 = true := checkDesubChildren_cons_of d47_ok d32_l1_ok
private def d32 : DesubTree := BS 0 d32_l0
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2502 A0 d32 = true := checkDesubTree_branchS_of rfl d32_l0_ok
private theorem st_2502_ok : ∃ st mv, certSigmaS1Tbl.get 2502 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2502) (mv := MD d32) rfl (checkSigmaMove_desub_of rfl d32_ok)

private def st_2503 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d48_tl : List DesubTree := [(DR 0)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 8 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d49_tl_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 7 d49_tl = true := rfl
private def d50_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2714 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d50_tl_ok : checkDesubChildren certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 6) 2 F 0 d50_tl = true := rfl
private def d50 : DesubTree := BP 2 d50_tl
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 6) d50 = true := checkDesubTree_branchP_of rfl d50_tl_ok
private def d49_l6 : List DesubTree := d50 :: d49_tl
private theorem d49_l6_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 6 d49_l6 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 1 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 5) d51 = true := rfl
private def d49_l5 : List DesubTree := d51 :: d49_l6
private theorem d49_l5_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 5 d49_l5 = true := checkDesubChildren_cons_of d51_ok d49_l6_ok
private def d52 : DesubTree := (DG 1 0)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 4) d52 = true := rfl
private def d49_l4 : List DesubTree := d52 :: d49_l5
private theorem d49_l4_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 4 d49_l4 = true := checkDesubChildren_cons_of d52_ok d49_l5_ok
private def d53 : DesubTree := (DG 1 0)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 3) d53 = true := rfl
private def d49_l3 : List DesubTree := d53 :: d49_l4
private theorem d49_l3_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 3 d49_l3 = true := checkDesubChildren_cons_of d53_ok d49_l4_ok
private def d54 : DesubTree := (DG 1 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 2) d54 = true := rfl
private def d49_l2 : List DesubTree := d54 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 2 d49_l2 = true := checkDesubChildren_cons_of d54_ok d49_l3_ok
private def d55 : DesubTree := (DG 1 0)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 1) d55 = true := rfl
private def d49_l1 : List DesubTree := d55 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 1 d49_l1 = true := checkDesubChildren_cons_of d55_ok d49_l2_ok
private def d56 : DesubTree := (DG 1 0)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2503 ((A0.setP 0 7).setS 1 0) d56 = true := rfl
private def d49_l0 : List DesubTree := d56 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS1Tbl st_2503 (A0.setP 0 7) 1 T 0 d49_l0 = true := checkDesubChildren_cons_of d56_ok d49_l1_ok
private def d49 : DesubTree := BS 1 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 7) d49 = true := checkDesubTree_branchS_of rfl d49_l0_ok
private def d48_l7 : List DesubTree := d49 :: d48_tl
private theorem d48_l7_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 7 d48_l7 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d57 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 6) d57 = true := rfl
private def d48_l6 : List DesubTree := d57 :: d48_l7
private theorem d48_l6_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 6 d48_l6 = true := checkDesubChildren_cons_of d57_ok d48_l7_ok
private def d58 : DesubTree := (DR 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 5) d58 = true := rfl
private def d48_l5 : List DesubTree := d58 :: d48_l6
private theorem d48_l5_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 5 d48_l5 = true := checkDesubChildren_cons_of d58_ok d48_l6_ok
private def d59 : DesubTree := (DR 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 4) d59 = true := rfl
private def d48_l4 : List DesubTree := d59 :: d48_l5
private theorem d48_l4_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 4 d48_l4 = true := checkDesubChildren_cons_of d59_ok d48_l5_ok
private def d60 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 3) d60 = true := rfl
private def d48_l3 : List DesubTree := d60 :: d48_l4
private theorem d48_l3_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 3 d48_l3 = true := checkDesubChildren_cons_of d60_ok d48_l4_ok
private def d61 : DesubTree := (DR 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 2) d61 = true := rfl
private def d48_l2 : List DesubTree := d61 :: d48_l3
private theorem d48_l2_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 2 d48_l2 = true := checkDesubChildren_cons_of d61_ok d48_l3_ok
private def d62 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 1) d62 = true := rfl
private def d48_l1 : List DesubTree := d62 :: d48_l2
private theorem d48_l1_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 1 d48_l1 = true := checkDesubChildren_cons_of d62_ok d48_l2_ok
private def d63 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2503 (A0.setP 0 0) d63 = true := rfl
private def d48_l0 : List DesubTree := d63 :: d48_l1
private theorem d48_l0_ok : checkDesubChildren certSigmaS1Tbl st_2503 A0 0 F 0 d48_l0 = true := checkDesubChildren_cons_of d63_ok d48_l1_ok
private def d48 : DesubTree := BP 0 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2503 A0 d48 = true := checkDesubTree_branchP_of rfl d48_l0_ok
private theorem st_2503_ok : ∃ st mv, certSigmaS1Tbl.get 2503 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2503) (mv := MD d48) rfl (checkSigmaMove_desub_of rfl d48_ok)

private def st_2504 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d64_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2722 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d64_tl_ok : checkDesubChildren certSigmaS1Tbl st_2504 A0 0 T 0 d64_tl = true := rfl
private def d64 : DesubTree := BS 0 d64_tl
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2504 A0 d64 = true := checkDesubTree_branchS_of rfl d64_tl_ok
private theorem st_2504_ok : ∃ st mv, certSigmaS1Tbl.get 2504 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2504) (mv := MD d64) rfl (checkSigmaMove_desub_of rfl d64_ok)

private def st_2505 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d65_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2755 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d65_tl_ok : checkDesubChildren certSigmaS1Tbl st_2505 A0 0 T 0 d65_tl = true := rfl
private def d65 : DesubTree := BS 0 d65_tl
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2505 A0 d65 = true := checkDesubTree_branchS_of rfl d65_tl_ok
private theorem st_2505_ok : ∃ st mv, certSigmaS1Tbl.get 2505 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2505) (mv := MD d65) rfl (checkSigmaMove_desub_of rfl d65_ok)

private def st_2506 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d66_tl : List DesubTree := [(DR 0)]
private theorem d66_tl_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 8 d66_tl = true := rfl
private def d67_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 7 d67_tl = true := rfl
private def d68_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 636 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d68_tl_ok : checkDesubChildren certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 6) 2 F 0 d68_tl = true := rfl
private def d68 : DesubTree := BP 2 d68_tl
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 6) d68 = true := checkDesubTree_branchP_of rfl d68_tl_ok
private def d67_l6 : List DesubTree := d68 :: d67_tl
private theorem d67_l6_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 6 d67_l6 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (DG 1 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 5) d69 = true := rfl
private def d67_l5 : List DesubTree := d69 :: d67_l6
private theorem d67_l5_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 5 d67_l5 = true := checkDesubChildren_cons_of d69_ok d67_l6_ok
private def d70 : DesubTree := (DG 1 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 4) d70 = true := rfl
private def d67_l4 : List DesubTree := d70 :: d67_l5
private theorem d67_l4_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 4 d67_l4 = true := checkDesubChildren_cons_of d70_ok d67_l5_ok
private def d71 : DesubTree := (DG 1 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 3) d71 = true := rfl
private def d67_l3 : List DesubTree := d71 :: d67_l4
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 3 d67_l3 = true := checkDesubChildren_cons_of d71_ok d67_l4_ok
private def d72 : DesubTree := (DG 1 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 2) d72 = true := rfl
private def d67_l2 : List DesubTree := d72 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 2 d67_l2 = true := checkDesubChildren_cons_of d72_ok d67_l3_ok
private def d73 : DesubTree := (DG 1 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 1) d73 = true := rfl
private def d67_l1 : List DesubTree := d73 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 1 d67_l1 = true := checkDesubChildren_cons_of d73_ok d67_l2_ok
private def d74 : DesubTree := (DG 1 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2506 ((A0.setP 0 7).setS 1 0) d74 = true := rfl
private def d67_l0 : List DesubTree := d74 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl st_2506 (A0.setP 0 7) 1 T 0 d67_l0 = true := checkDesubChildren_cons_of d74_ok d67_l1_ok
private def d67 : DesubTree := BS 1 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 7) d67 = true := checkDesubTree_branchS_of rfl d67_l0_ok
private def d66_l7 : List DesubTree := d67 :: d66_tl
private theorem d66_l7_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 7 d66_l7 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d75 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 6) d75 = true := rfl
private def d66_l6 : List DesubTree := d75 :: d66_l7
private theorem d66_l6_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 6 d66_l6 = true := checkDesubChildren_cons_of d75_ok d66_l7_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 5) d76 = true := rfl
private def d66_l5 : List DesubTree := d76 :: d66_l6
private theorem d66_l5_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 5 d66_l5 = true := checkDesubChildren_cons_of d76_ok d66_l6_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 4) d77 = true := rfl
private def d66_l4 : List DesubTree := d77 :: d66_l5
private theorem d66_l4_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 4 d66_l4 = true := checkDesubChildren_cons_of d77_ok d66_l5_ok
private def d78 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 3) d78 = true := rfl
private def d66_l3 : List DesubTree := d78 :: d66_l4
private theorem d66_l3_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 3 d66_l3 = true := checkDesubChildren_cons_of d78_ok d66_l4_ok
private def d79 : DesubTree := (DR 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 2) d79 = true := rfl
private def d66_l2 : List DesubTree := d79 :: d66_l3
private theorem d66_l2_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 2 d66_l2 = true := checkDesubChildren_cons_of d79_ok d66_l3_ok
private def d80 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 1) d80 = true := rfl
private def d66_l1 : List DesubTree := d80 :: d66_l2
private theorem d66_l1_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 1 d66_l1 = true := checkDesubChildren_cons_of d80_ok d66_l2_ok
private def d81 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2506 (A0.setP 0 0) d81 = true := rfl
private def d66_l0 : List DesubTree := d81 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS1Tbl st_2506 A0 0 F 0 d66_l0 = true := checkDesubChildren_cons_of d81_ok d66_l1_ok
private def d66 : DesubTree := BP 0 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2506 A0 d66 = true := checkDesubTree_branchP_of rfl d66_l0_ok
private theorem st_2506_ok : ∃ st mv, certSigmaS1Tbl.get 2506 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2506) (mv := MD d66) rfl (checkSigmaMove_desub_of rfl d66_ok)

private def st_2507 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d82_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS1Tbl st_2507 A0 0 T 0 d82_tl = true := rfl
private def d82 : DesubTree := BS 0 d82_tl
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2507 A0 d82 = true := checkDesubTree_branchS_of rfl d82_tl_ok
private theorem st_2507_ok : ∃ st mv, certSigmaS1Tbl.get 2507 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2507) (mv := MD d82) rfl (checkSigmaMove_desub_of rfl d82_ok)

private def st_2508 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d83_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2757 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d83_tl_ok : checkDesubChildren certSigmaS1Tbl st_2508 A0 0 T 0 d83_tl = true := rfl
private def d83 : DesubTree := BS 0 d83_tl
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2508 A0 d83 = true := checkDesubTree_branchS_of rfl d83_tl_ok
private theorem st_2508_ok : ∃ st mv, certSigmaS1Tbl.get 2508 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2508) (mv := MD d83) rfl (checkSigmaMove_desub_of rfl d83_ok)

private def st_2509 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d84_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d84_tl_ok : checkDesubChildren certSigmaS1Tbl st_2509 A0 0 T 0 d84_tl = true := rfl
private def d84 : DesubTree := BS 0 d84_tl
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2509 A0 d84 = true := checkDesubTree_branchS_of rfl d84_tl_ok
private theorem st_2509_ok : ∃ st mv, certSigmaS1Tbl.get 2509 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2509) (mv := MD d84) rfl (checkSigmaMove_desub_of rfl d84_ok)

private def st_2510 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d85_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d85_tl_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 7 d85_tl = true := rfl
private def d86_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 5 d86_tl = true := rfl
private def d87_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 1025 2 0 1 0 [5,8,6,7,0,3,1,2,4])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 4) 1 T 0 d87_tl = true := rfl
private def d87 : DesubTree := BS 1 d87_tl
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 4) d87 = true := checkDesubTree_branchS_of rfl d87_tl_ok
private def d86_l4 : List DesubTree := d87 :: d86_tl
private theorem d86_l4_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 4 d86_l4 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d88 : DesubTree := (DG 3 1)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 3) d88 = true := rfl
private def d86_l3 : List DesubTree := d88 :: d86_l4
private theorem d86_l3_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 3 d86_l3 = true := checkDesubChildren_cons_of d88_ok d86_l4_ok
private def d89 : DesubTree := (DG 3 1)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 2) d89 = true := rfl
private def d86_l2 : List DesubTree := d89 :: d86_l3
private theorem d86_l2_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 2 d86_l2 = true := checkDesubChildren_cons_of d89_ok d86_l3_ok
private def d90 : DesubTree := (DG 3 1)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 1) d90 = true := rfl
private def d86_l1 : List DesubTree := d90 :: d86_l2
private theorem d86_l1_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 1 d86_l1 = true := checkDesubChildren_cons_of d90_ok d86_l2_ok
private def d91 : DesubTree := (DG 3 1)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2510 ((A0.setS 0 6).setP 2 0) d91 = true := rfl
private def d86_l0 : List DesubTree := d91 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS1Tbl st_2510 (A0.setS 0 6) 2 F 0 d86_l0 = true := checkDesubChildren_cons_of d91_ok d86_l1_ok
private def d86 : DesubTree := BP 2 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 6) d86 = true := checkDesubTree_branchP_of rfl d86_l0_ok
private def d85_l6 : List DesubTree := d86 :: d85_tl
private theorem d85_l6_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 6 d85_l6 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d92 : DesubTree := (DL 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 5) d92 = true := rfl
private def d85_l5 : List DesubTree := d92 :: d85_l6
private theorem d85_l5_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 5 d85_l5 = true := checkDesubChildren_cons_of d92_ok d85_l6_ok
private def d93 : DesubTree := (DL 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 4) d93 = true := rfl
private def d85_l4 : List DesubTree := d93 :: d85_l5
private theorem d85_l4_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 4 d85_l4 = true := checkDesubChildren_cons_of d93_ok d85_l5_ok
private def d94 : DesubTree := (DL 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 3) d94 = true := rfl
private def d85_l3 : List DesubTree := d94 :: d85_l4
private theorem d85_l3_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 3 d85_l3 = true := checkDesubChildren_cons_of d94_ok d85_l4_ok
private def d95 : DesubTree := (DL 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 2) d95 = true := rfl
private def d85_l2 : List DesubTree := d95 :: d85_l3
private theorem d85_l2_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 2 d85_l2 = true := checkDesubChildren_cons_of d95_ok d85_l3_ok
private def d96 : DesubTree := (DL 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 1) d96 = true := rfl
private def d85_l1 : List DesubTree := d96 :: d85_l2
private theorem d85_l1_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 1 d85_l1 = true := checkDesubChildren_cons_of d96_ok d85_l2_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2510 (A0.setS 0 0) d97 = true := rfl
private def d85_l0 : List DesubTree := d97 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS1Tbl st_2510 A0 0 T 0 d85_l0 = true := checkDesubChildren_cons_of d97_ok d85_l1_ok
private def d85 : DesubTree := BS 0 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2510 A0 d85 = true := checkDesubTree_branchS_of rfl d85_l0_ok
private theorem st_2510_ok : ∃ st mv, certSigmaS1Tbl.get 2510 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2510) (mv := MD d85) rfl (checkSigmaMove_desub_of rfl d85_ok)

private def st_2511 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def d98_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1278 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d98_tl_ok : checkDesubChildren certSigmaS1Tbl st_2511 A0 0 T 0 d98_tl = true := rfl
private def d98 : DesubTree := BS 0 d98_tl
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2511 A0 d98 = true := checkDesubTree_branchS_of rfl d98_tl_ok
private theorem st_2511_ok : ∃ st mv, certSigmaS1Tbl.get 2511 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2511) (mv := MD d98) rfl (checkSigmaMove_desub_of rfl d98_ok)

private def st_2512 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d99_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2743 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d99_tl_ok : checkDesubChildren certSigmaS1Tbl st_2512 A0 0 T 0 d99_tl = true := rfl
private def d99 : DesubTree := BS 0 d99_tl
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2512 A0 d99 = true := checkDesubTree_branchS_of rfl d99_tl_ok
private theorem st_2512_ok : ∃ st mv, certSigmaS1Tbl.get 2512 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2512) (mv := MD d99) rfl (checkSigmaMove_desub_of rfl d99_ok)

private def st_2513 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d100_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d100_tl_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 7 d100_tl = true := rfl
private def d101_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d101_tl_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 5 d101_tl = true := rfl
private def d102_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 688 2 0 1 0 [5,8,6,7,0,3,1,2,4])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d102_tl_ok : checkDesubChildren certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 4) 1 T 0 d102_tl = true := rfl
private def d102 : DesubTree := BS 1 d102_tl
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 4) d102 = true := checkDesubTree_branchS_of rfl d102_tl_ok
private def d101_l4 : List DesubTree := d102 :: d101_tl
private theorem d101_l4_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 4 d101_l4 = true := checkDesubChildren_cons_of d102_ok d101_tl_ok
private def d103 : DesubTree := (DG 3 1)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 3) d103 = true := rfl
private def d101_l3 : List DesubTree := d103 :: d101_l4
private theorem d101_l3_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 3 d101_l3 = true := checkDesubChildren_cons_of d103_ok d101_l4_ok
private def d104 : DesubTree := (DG 3 1)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 2) d104 = true := rfl
private def d101_l2 : List DesubTree := d104 :: d101_l3
private theorem d101_l2_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 2 d101_l2 = true := checkDesubChildren_cons_of d104_ok d101_l3_ok
private def d105 : DesubTree := (DG 3 1)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 1) d105 = true := rfl
private def d101_l1 : List DesubTree := d105 :: d101_l2
private theorem d101_l1_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 1 d101_l1 = true := checkDesubChildren_cons_of d105_ok d101_l2_ok
private def d106 : DesubTree := (DG 3 1)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2513 ((A0.setS 0 6).setP 2 0) d106 = true := rfl
private def d101_l0 : List DesubTree := d106 :: d101_l1
private theorem d101_l0_ok : checkDesubChildren certSigmaS1Tbl st_2513 (A0.setS 0 6) 2 F 0 d101_l0 = true := checkDesubChildren_cons_of d106_ok d101_l1_ok
private def d101 : DesubTree := BP 2 d101_l0
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 6) d101 = true := checkDesubTree_branchP_of rfl d101_l0_ok
private def d100_l6 : List DesubTree := d101 :: d100_tl
private theorem d100_l6_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 6 d100_l6 = true := checkDesubChildren_cons_of d101_ok d100_tl_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 5) d107 = true := rfl
private def d100_l5 : List DesubTree := d107 :: d100_l6
private theorem d100_l5_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 5 d100_l5 = true := checkDesubChildren_cons_of d107_ok d100_l6_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 4) d108 = true := rfl
private def d100_l4 : List DesubTree := d108 :: d100_l5
private theorem d100_l4_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 4 d100_l4 = true := checkDesubChildren_cons_of d108_ok d100_l5_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 3) d109 = true := rfl
private def d100_l3 : List DesubTree := d109 :: d100_l4
private theorem d100_l3_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 3 d100_l3 = true := checkDesubChildren_cons_of d109_ok d100_l4_ok
private def d110 : DesubTree := (DL 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 2) d110 = true := rfl
private def d100_l2 : List DesubTree := d110 :: d100_l3
private theorem d100_l2_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 2 d100_l2 = true := checkDesubChildren_cons_of d110_ok d100_l3_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 1) d111 = true := rfl
private def d100_l1 : List DesubTree := d111 :: d100_l2
private theorem d100_l1_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 1 d100_l1 = true := checkDesubChildren_cons_of d111_ok d100_l2_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2513 (A0.setS 0 0) d112 = true := rfl
private def d100_l0 : List DesubTree := d112 :: d100_l1
private theorem d100_l0_ok : checkDesubChildren certSigmaS1Tbl st_2513 A0 0 T 0 d100_l0 = true := checkDesubChildren_cons_of d112_ok d100_l1_ok
private def d100 : DesubTree := BS 0 d100_l0
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2513 A0 d100 = true := checkDesubTree_branchS_of rfl d100_l0_ok
private theorem st_2513_ok : ∃ st mv, certSigmaS1Tbl.get 2513 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2513) (mv := MD d100) rfl (checkSigmaMove_desub_of rfl d100_ok)

private def st_2514 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 3)
private def d113_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 681 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d113_tl_ok : checkDesubChildren certSigmaS1Tbl st_2514 A0 0 T 0 d113_tl = true := rfl
private def d113 : DesubTree := BS 0 d113_tl
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2514 A0 d113 = true := checkDesubTree_branchS_of rfl d113_tl_ok
private theorem st_2514_ok : ∃ st mv, certSigmaS1Tbl.get 2514 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2514) (mv := MD d113) rfl (checkSigmaMove_desub_of rfl d113_ok)

private def st_2515 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 3)
private def d114_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 684 0 1 0 0 [1,0,2,3,4,6,5])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS1Tbl st_2515 A0 0 T 0 d114_tl = true := rfl
private def d114 : DesubTree := BS 0 d114_tl
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2515 A0 d114 = true := checkDesubTree_branchS_of rfl d114_tl_ok
private theorem st_2515_ok : ∃ st mv, certSigmaS1Tbl.get 2515 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2515) (mv := MD d114) rfl (checkSigmaMove_desub_of rfl d114_ok)

private def st_2516 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d115_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2747 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d115_tl_ok : checkDesubChildren certSigmaS1Tbl st_2516 A0 0 T 0 d115_tl = true := rfl
private def d115 : DesubTree := BS 0 d115_tl
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2516 A0 d115 = true := checkDesubTree_branchS_of rfl d115_tl_ok
private theorem st_2516_ok : ∃ st mv, certSigmaS1Tbl.get 2516 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2516) (mv := MD d115) rfl (checkSigmaMove_desub_of rfl d115_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2731 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2517 sl0 = true := rfl

private def st_2518 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 15)
private def d116_tl : List DesubTree := [(DR 0)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 8 d116_tl = true := rfl
private def d117_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 7 d117_tl = true := rfl
private def d118_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d118_tl_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 5 d118_tl = true := rfl
private def d119_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 7 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 612 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 6) 1 F 0 d120_tl = true := rfl
private def d120 : DesubTree := BP 1 d120_tl
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 6) d120 = true := checkDesubTree_branchP_of rfl d120_tl_ok
private def d119_l6 : List DesubTree := d120 :: d119_tl
private theorem d119_l6_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 6 d119_l6 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d121 : DesubTree := (DG 1 1)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 5) d121 = true := rfl
private def d119_l5 : List DesubTree := d121 :: d119_l6
private theorem d119_l5_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 5 d119_l5 = true := checkDesubChildren_cons_of d121_ok d119_l6_ok
private def d122 : DesubTree := (DG 1 1)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 4) d122 = true := rfl
private def d119_l4 : List DesubTree := d122 :: d119_l5
private theorem d119_l4_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 4 d119_l4 = true := checkDesubChildren_cons_of d122_ok d119_l5_ok
private def d123 : DesubTree := (DG 1 1)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 3) d123 = true := rfl
private def d119_l3 : List DesubTree := d123 :: d119_l4
private theorem d119_l3_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 3 d119_l3 = true := checkDesubChildren_cons_of d123_ok d119_l4_ok
private def d124 : DesubTree := (DG 1 1)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 2) d124 = true := rfl
private def d119_l2 : List DesubTree := d124 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 2 d119_l2 = true := checkDesubChildren_cons_of d124_ok d119_l3_ok
private def d125 : DesubTree := (DG 1 1)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 1) d125 = true := rfl
private def d119_l1 : List DesubTree := d125 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 1 d119_l1 = true := checkDesubChildren_cons_of d125_ok d119_l2_ok
private def d126 : DesubTree := (DG 1 1)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2518 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 0) d126 = true := rfl
private def d119_l0 : List DesubTree := d126 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 0 d119_l0 = true := checkDesubChildren_cons_of d126_ok d119_l1_ok
private def d119 : DesubTree := BS 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 4) d119 = true := checkDesubTree_branchS_of rfl d119_l0_ok
private def d118_l4 : List DesubTree := d119 :: d118_tl
private theorem d118_l4_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 4 d118_l4 = true := checkDesubChildren_cons_of d119_ok d118_tl_ok
private def d127 : DesubTree := (DG 4 1)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 3) d127 = true := rfl
private def d118_l3 : List DesubTree := d127 :: d118_l4
private theorem d118_l3_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 3 d118_l3 = true := checkDesubChildren_cons_of d127_ok d118_l4_ok
private def d128 : DesubTree := (DG 4 1)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 2) d128 = true := rfl
private def d118_l2 : List DesubTree := d128 :: d118_l3
private theorem d118_l2_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 2 d118_l2 = true := checkDesubChildren_cons_of d128_ok d118_l3_ok
private def d129 : DesubTree := (DG 4 1)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 1) d129 = true := rfl
private def d118_l1 : List DesubTree := d129 :: d118_l2
private theorem d118_l1_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 1 d118_l1 = true := checkDesubChildren_cons_of d129_ok d118_l2_ok
private def d130 : DesubTree := (DG 4 1)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2518 (((A0.setP 0 7).setS 1 6).setP 2 0) d130 = true := rfl
private def d118_l0 : List DesubTree := d130 :: d118_l1
private theorem d118_l0_ok : checkDesubChildren certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) 2 F 0 d118_l0 = true := checkDesubChildren_cons_of d130_ok d118_l1_ok
private def d118 : DesubTree := BP 2 d118_l0
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 6) d118 = true := checkDesubTree_branchP_of rfl d118_l0_ok
private def d117_l6 : List DesubTree := d118 :: d117_tl
private theorem d117_l6_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 6 d117_l6 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d131 : DesubTree := (DG 0 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 5) d131 = true := rfl
private def d117_l5 : List DesubTree := d131 :: d117_l6
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 5 d117_l5 = true := checkDesubChildren_cons_of d131_ok d117_l6_ok
private def d132 : DesubTree := (DG 0 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 4) d132 = true := rfl
private def d117_l4 : List DesubTree := d132 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 4 d117_l4 = true := checkDesubChildren_cons_of d132_ok d117_l5_ok
private def d133 : DesubTree := (DG 0 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 3) d133 = true := rfl
private def d117_l3 : List DesubTree := d133 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 3 d117_l3 = true := checkDesubChildren_cons_of d133_ok d117_l4_ok
private def d134 : DesubTree := (DG 0 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 2) d134 = true := rfl
private def d117_l2 : List DesubTree := d134 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 2 d117_l2 = true := checkDesubChildren_cons_of d134_ok d117_l3_ok
private def d135 : DesubTree := (DG 0 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 1) d135 = true := rfl
private def d117_l1 : List DesubTree := d135 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 1 d117_l1 = true := checkDesubChildren_cons_of d135_ok d117_l2_ok
private def d136 : DesubTree := (DG 0 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2518 ((A0.setP 0 7).setS 1 0) d136 = true := rfl
private def d117_l0 : List DesubTree := d136 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl st_2518 (A0.setP 0 7) 1 T 0 d117_l0 = true := checkDesubChildren_cons_of d136_ok d117_l1_ok
private def d117 : DesubTree := BS 1 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 7) d117 = true := checkDesubTree_branchS_of rfl d117_l0_ok
private def d116_l7 : List DesubTree := d117 :: d116_tl
private theorem d116_l7_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 7 d116_l7 = true := checkDesubChildren_cons_of d117_ok d116_tl_ok
private def d137 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 6) d137 = true := rfl
private def d116_l6 : List DesubTree := d137 :: d116_l7
private theorem d116_l6_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 6 d116_l6 = true := checkDesubChildren_cons_of d137_ok d116_l7_ok
private def d138 : DesubTree := (DR 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 5) d138 = true := rfl
private def d116_l5 : List DesubTree := d138 :: d116_l6
private theorem d116_l5_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 5 d116_l5 = true := checkDesubChildren_cons_of d138_ok d116_l6_ok
private def d139 : DesubTree := (DR 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 4) d139 = true := rfl
private def d116_l4 : List DesubTree := d139 :: d116_l5
private theorem d116_l4_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 4 d116_l4 = true := checkDesubChildren_cons_of d139_ok d116_l5_ok
private def d140 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 3) d140 = true := rfl
private def d116_l3 : List DesubTree := d140 :: d116_l4
private theorem d116_l3_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 3 d116_l3 = true := checkDesubChildren_cons_of d140_ok d116_l4_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 2) d141 = true := rfl
private def d116_l2 : List DesubTree := d141 :: d116_l3
private theorem d116_l2_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 2 d116_l2 = true := checkDesubChildren_cons_of d141_ok d116_l3_ok
private def d142 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 1) d142 = true := rfl
private def d116_l1 : List DesubTree := d142 :: d116_l2
private theorem d116_l1_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 1 d116_l1 = true := checkDesubChildren_cons_of d142_ok d116_l2_ok
private def d143 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2518 (A0.setP 0 0) d143 = true := rfl
private def d116_l0 : List DesubTree := d143 :: d116_l1
private theorem d116_l0_ok : checkDesubChildren certSigmaS1Tbl st_2518 A0 0 F 0 d116_l0 = true := checkDesubChildren_cons_of d143_ok d116_l1_ok
private def d116 : DesubTree := BP 0 d116_l0
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2518 A0 d116 = true := checkDesubTree_branchP_of rfl d116_l0_ok
private theorem st_2518_ok : ∃ st mv, certSigmaS1Tbl.get 2518 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2518) (mv := MD d116) rfl (checkSigmaMove_desub_of rfl d116_ok)

private def st_2519 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d144_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 7 d144_tl = true := rfl
private def d145_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d145_tl_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 5 d145_tl = true := rfl
private def d146_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1012 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 4) 1 T 0 d146_tl = true := rfl
private def d146 : DesubTree := BS 1 d146_tl
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 4) d146 = true := checkDesubTree_branchS_of rfl d146_tl_ok
private def d145_l4 : List DesubTree := d146 :: d145_tl
private theorem d145_l4_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 4 d145_l4 = true := checkDesubChildren_cons_of d146_ok d145_tl_ok
private def d147 : DesubTree := (DG 2 1)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 3) d147 = true := rfl
private def d145_l3 : List DesubTree := d147 :: d145_l4
private theorem d145_l3_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 3 d145_l3 = true := checkDesubChildren_cons_of d147_ok d145_l4_ok
private def d148 : DesubTree := (DG 2 1)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 2) d148 = true := rfl
private def d145_l2 : List DesubTree := d148 :: d145_l3
private theorem d145_l2_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 2 d145_l2 = true := checkDesubChildren_cons_of d148_ok d145_l3_ok
private def d149 : DesubTree := (DG 2 1)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 1) d149 = true := rfl
private def d145_l1 : List DesubTree := d149 :: d145_l2
private theorem d145_l1_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 1 d145_l1 = true := checkDesubChildren_cons_of d149_ok d145_l2_ok
private def d150 : DesubTree := (DG 2 1)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2519 ((A0.setS 0 6).setP 1 0) d150 = true := rfl
private def d145_l0 : List DesubTree := d150 :: d145_l1
private theorem d145_l0_ok : checkDesubChildren certSigmaS1Tbl st_2519 (A0.setS 0 6) 1 F 0 d145_l0 = true := checkDesubChildren_cons_of d150_ok d145_l1_ok
private def d145 : DesubTree := BP 1 d145_l0
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 6) d145 = true := checkDesubTree_branchP_of rfl d145_l0_ok
private def d144_l6 : List DesubTree := d145 :: d144_tl
private theorem d144_l6_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 6 d144_l6 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d151 : DesubTree := (DL 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 5) d151 = true := rfl
private def d144_l5 : List DesubTree := d151 :: d144_l6
private theorem d144_l5_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 5 d144_l5 = true := checkDesubChildren_cons_of d151_ok d144_l6_ok
private def d152 : DesubTree := (DL 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 4) d152 = true := rfl
private def d144_l4 : List DesubTree := d152 :: d144_l5
private theorem d144_l4_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 4 d144_l4 = true := checkDesubChildren_cons_of d152_ok d144_l5_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 3) d153 = true := rfl
private def d144_l3 : List DesubTree := d153 :: d144_l4
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 3 d144_l3 = true := checkDesubChildren_cons_of d153_ok d144_l4_ok
private def d154 : DesubTree := (DL 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 2) d154 = true := rfl
private def d144_l2 : List DesubTree := d154 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 2 d144_l2 = true := checkDesubChildren_cons_of d154_ok d144_l3_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 1) d155 = true := rfl
private def d144_l1 : List DesubTree := d155 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 1 d144_l1 = true := checkDesubChildren_cons_of d155_ok d144_l2_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2519 (A0.setS 0 0) d156 = true := rfl
private def d144_l0 : List DesubTree := d156 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl st_2519 A0 0 T 0 d144_l0 = true := checkDesubChildren_cons_of d156_ok d144_l1_ok
private def d144 : DesubTree := BS 0 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2519 A0 d144 = true := checkDesubTree_branchS_of rfl d144_l0_ok
private theorem st_2519_ok : ∃ st mv, certSigmaS1Tbl.get 2519 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2519) (mv := MD d144) rfl (checkSigmaMove_desub_of rfl d144_ok)

private def st_2520 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 7)
private def d157_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d157_tl_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 7 d157_tl = true := rfl
private def d158_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d158_tl_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 5 d158_tl = true := rfl
private def d159_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d159_tl_ok : checkDesubChildren certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 4) 1 T 0 d159_tl = true := rfl
private def d159 : DesubTree := BS 1 d159_tl
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 4) d159 = true := checkDesubTree_branchS_of rfl d159_tl_ok
private def d158_l4 : List DesubTree := d159 :: d158_tl
private theorem d158_l4_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 4 d158_l4 = true := checkDesubChildren_cons_of d159_ok d158_tl_ok
private def d160 : DesubTree := (DG 2 1)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 3) d160 = true := rfl
private def d158_l3 : List DesubTree := d160 :: d158_l4
private theorem d158_l3_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 3 d158_l3 = true := checkDesubChildren_cons_of d160_ok d158_l4_ok
private def d161 : DesubTree := (DG 2 1)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 2) d161 = true := rfl
private def d158_l2 : List DesubTree := d161 :: d158_l3
private theorem d158_l2_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 2 d158_l2 = true := checkDesubChildren_cons_of d161_ok d158_l3_ok
private def d162 : DesubTree := (DG 2 1)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 1) d162 = true := rfl
private def d158_l1 : List DesubTree := d162 :: d158_l2
private theorem d158_l1_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 1 d158_l1 = true := checkDesubChildren_cons_of d162_ok d158_l2_ok
private def d163 : DesubTree := (DG 2 1)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2520 ((A0.setS 0 6).setP 1 0) d163 = true := rfl
private def d158_l0 : List DesubTree := d163 :: d158_l1
private theorem d158_l0_ok : checkDesubChildren certSigmaS1Tbl st_2520 (A0.setS 0 6) 1 F 0 d158_l0 = true := checkDesubChildren_cons_of d163_ok d158_l1_ok
private def d158 : DesubTree := BP 1 d158_l0
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 6) d158 = true := checkDesubTree_branchP_of rfl d158_l0_ok
private def d157_l6 : List DesubTree := d158 :: d157_tl
private theorem d157_l6_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 6 d157_l6 = true := checkDesubChildren_cons_of d158_ok d157_tl_ok
private def d164 : DesubTree := (DL 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 5) d164 = true := rfl
private def d157_l5 : List DesubTree := d164 :: d157_l6
private theorem d157_l5_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 5 d157_l5 = true := checkDesubChildren_cons_of d164_ok d157_l6_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 4) d165 = true := rfl
private def d157_l4 : List DesubTree := d165 :: d157_l5
private theorem d157_l4_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 4 d157_l4 = true := checkDesubChildren_cons_of d165_ok d157_l5_ok
private def d166 : DesubTree := (DL 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 3) d166 = true := rfl
private def d157_l3 : List DesubTree := d166 :: d157_l4
private theorem d157_l3_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 3 d157_l3 = true := checkDesubChildren_cons_of d166_ok d157_l4_ok
private def d167 : DesubTree := (DL 0)
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 2) d167 = true := rfl
private def d157_l2 : List DesubTree := d167 :: d157_l3
private theorem d157_l2_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 2 d157_l2 = true := checkDesubChildren_cons_of d167_ok d157_l3_ok
private def d168 : DesubTree := (DL 0)
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 1) d168 = true := rfl
private def d157_l1 : List DesubTree := d168 :: d157_l2
private theorem d157_l1_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 1 d157_l1 = true := checkDesubChildren_cons_of d168_ok d157_l2_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2520 (A0.setS 0 0) d169 = true := rfl
private def d157_l0 : List DesubTree := d169 :: d157_l1
private theorem d157_l0_ok : checkDesubChildren certSigmaS1Tbl st_2520 A0 0 T 0 d157_l0 = true := checkDesubChildren_cons_of d169_ok d157_l1_ok
private def d157 : DesubTree := BS 0 d157_l0
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2520 A0 d157 = true := checkDesubTree_branchS_of rfl d157_l0_ok
private theorem st_2520_ok : ∃ st mv, certSigmaS1Tbl.get 2520 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2520) (mv := MD d157) rfl (checkSigmaMove_desub_of rfl d157_ok)

private def st_2521 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d170_tl : List DesubTree := [(DR 0)]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 8 d170_tl = true := rfl
private def d171_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 7 d171_tl = true := rfl
private def d172_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 631 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d172_tl_ok : checkDesubChildren certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 6) 2 F 0 d172_tl = true := rfl
private def d172 : DesubTree := BP 2 d172_tl
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 6) d172 = true := checkDesubTree_branchP_of rfl d172_tl_ok
private def d171_l6 : List DesubTree := d172 :: d171_tl
private theorem d171_l6_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 6 d171_l6 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d173 : DesubTree := (DG 1 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 5) d173 = true := rfl
private def d171_l5 : List DesubTree := d173 :: d171_l6
private theorem d171_l5_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 5 d171_l5 = true := checkDesubChildren_cons_of d173_ok d171_l6_ok
private def d174 : DesubTree := (DG 1 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 4) d174 = true := rfl
private def d171_l4 : List DesubTree := d174 :: d171_l5
private theorem d171_l4_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 4 d171_l4 = true := checkDesubChildren_cons_of d174_ok d171_l5_ok
private def d175 : DesubTree := (DG 1 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 3) d175 = true := rfl
private def d171_l3 : List DesubTree := d175 :: d171_l4
private theorem d171_l3_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 3 d171_l3 = true := checkDesubChildren_cons_of d175_ok d171_l4_ok
private def d176 : DesubTree := (DG 1 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 2) d176 = true := rfl
private def d171_l2 : List DesubTree := d176 :: d171_l3
private theorem d171_l2_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 2 d171_l2 = true := checkDesubChildren_cons_of d176_ok d171_l3_ok
private def d177 : DesubTree := (DG 1 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 1) d177 = true := rfl
private def d171_l1 : List DesubTree := d177 :: d171_l2
private theorem d171_l1_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 1 d171_l1 = true := checkDesubChildren_cons_of d177_ok d171_l2_ok
private def d178 : DesubTree := (DG 1 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2521 ((A0.setP 0 7).setS 1 0) d178 = true := rfl
private def d171_l0 : List DesubTree := d178 :: d171_l1
private theorem d171_l0_ok : checkDesubChildren certSigmaS1Tbl st_2521 (A0.setP 0 7) 1 T 0 d171_l0 = true := checkDesubChildren_cons_of d178_ok d171_l1_ok
private def d171 : DesubTree := BS 1 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 7) d171 = true := checkDesubTree_branchS_of rfl d171_l0_ok
private def d170_l7 : List DesubTree := d171 :: d170_tl
private theorem d170_l7_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 7 d170_l7 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d179 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 6) d179 = true := rfl
private def d170_l6 : List DesubTree := d179 :: d170_l7
private theorem d170_l6_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 6 d170_l6 = true := checkDesubChildren_cons_of d179_ok d170_l7_ok
private def d180 : DesubTree := (DR 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 5) d180 = true := rfl
private def d170_l5 : List DesubTree := d180 :: d170_l6
private theorem d170_l5_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 5 d170_l5 = true := checkDesubChildren_cons_of d180_ok d170_l6_ok
private def d181 : DesubTree := (DR 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 4) d181 = true := rfl
private def d170_l4 : List DesubTree := d181 :: d170_l5
private theorem d170_l4_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 4 d170_l4 = true := checkDesubChildren_cons_of d181_ok d170_l5_ok
private def d182 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 3) d182 = true := rfl
private def d170_l3 : List DesubTree := d182 :: d170_l4
private theorem d170_l3_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 3 d170_l3 = true := checkDesubChildren_cons_of d182_ok d170_l4_ok
private def d183 : DesubTree := (DR 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 2) d183 = true := rfl
private def d170_l2 : List DesubTree := d183 :: d170_l3
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 2 d170_l2 = true := checkDesubChildren_cons_of d183_ok d170_l3_ok
private def d184 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 1) d184 = true := rfl
private def d170_l1 : List DesubTree := d184 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 1 d170_l1 = true := checkDesubChildren_cons_of d184_ok d170_l2_ok
private def d185 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2521 (A0.setP 0 0) d185 = true := rfl
private def d170_l0 : List DesubTree := d185 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl st_2521 A0 0 F 0 d170_l0 = true := checkDesubChildren_cons_of d185_ok d170_l1_ok
private def d170 : DesubTree := BP 0 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2521 A0 d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private theorem st_2521_ok : ∃ st mv, certSigmaS1Tbl.get 2521 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2521) (mv := MD d170) rfl (checkSigmaMove_desub_of rfl d170_ok)

private def st_2522 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d186_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 692 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d186_tl_ok : checkDesubChildren certSigmaS1Tbl st_2522 A0 0 T 0 d186_tl = true := rfl
private def d186 : DesubTree := BS 0 d186_tl
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2522 A0 d186 = true := checkDesubTree_branchS_of rfl d186_tl_ok
private theorem st_2522_ok : ∃ st mv, certSigmaS1Tbl.get 2522 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2522) (mv := MD d186) rfl (checkSigmaMove_desub_of rfl d186_ok)

private def st_2523 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d187_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1183 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS1Tbl st_2523 A0 0 T 0 d187_tl = true := rfl
private def d187 : DesubTree := BS 0 d187_tl
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2523 A0 d187 = true := checkDesubTree_branchS_of rfl d187_tl_ok
private theorem st_2523_ok : ∃ st mv, certSigmaS1Tbl.get 2523 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2523) (mv := MD d187) rfl (checkSigmaMove_desub_of rfl d187_ok)

private def st_2524 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d188_tl : List DesubTree := [(DR 0)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 8 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 7 d189_tl = true := rfl
private def d190_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2718 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 6) 2 F 0 d190_tl = true := rfl
private def d190 : DesubTree := BP 2 d190_tl
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 6) d190 = true := checkDesubTree_branchP_of rfl d190_tl_ok
private def d189_l6 : List DesubTree := d190 :: d189_tl
private theorem d189_l6_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 6 d189_l6 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d191 : DesubTree := (DG 1 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 5) d191 = true := rfl
private def d189_l5 : List DesubTree := d191 :: d189_l6
private theorem d189_l5_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 5 d189_l5 = true := checkDesubChildren_cons_of d191_ok d189_l6_ok
private def d192 : DesubTree := (DG 1 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 4) d192 = true := rfl
private def d189_l4 : List DesubTree := d192 :: d189_l5
private theorem d189_l4_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 4 d189_l4 = true := checkDesubChildren_cons_of d192_ok d189_l5_ok
private def d193 : DesubTree := (DG 1 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 3) d193 = true := rfl
private def d189_l3 : List DesubTree := d193 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 3 d189_l3 = true := checkDesubChildren_cons_of d193_ok d189_l4_ok
private def d194 : DesubTree := (DG 1 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 2) d194 = true := rfl
private def d189_l2 : List DesubTree := d194 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 2 d189_l2 = true := checkDesubChildren_cons_of d194_ok d189_l3_ok
private def d195 : DesubTree := (DG 1 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 1) d195 = true := rfl
private def d189_l1 : List DesubTree := d195 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 1 d189_l1 = true := checkDesubChildren_cons_of d195_ok d189_l2_ok
private def d196 : DesubTree := (DG 1 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2524 ((A0.setP 0 7).setS 1 0) d196 = true := rfl
private def d189_l0 : List DesubTree := d196 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS1Tbl st_2524 (A0.setP 0 7) 1 T 0 d189_l0 = true := checkDesubChildren_cons_of d196_ok d189_l1_ok
private def d189 : DesubTree := BS 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 7) d189 = true := checkDesubTree_branchS_of rfl d189_l0_ok
private def d188_l7 : List DesubTree := d189 :: d188_tl
private theorem d188_l7_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 7 d188_l7 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d197 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 6) d197 = true := rfl
private def d188_l6 : List DesubTree := d197 :: d188_l7
private theorem d188_l6_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 6 d188_l6 = true := checkDesubChildren_cons_of d197_ok d188_l7_ok
private def d198 : DesubTree := (DR 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 5) d198 = true := rfl
private def d188_l5 : List DesubTree := d198 :: d188_l6
private theorem d188_l5_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 5 d188_l5 = true := checkDesubChildren_cons_of d198_ok d188_l6_ok
private def d199 : DesubTree := (DR 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 4) d199 = true := rfl
private def d188_l4 : List DesubTree := d199 :: d188_l5
private theorem d188_l4_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 4 d188_l4 = true := checkDesubChildren_cons_of d199_ok d188_l5_ok
private def d200 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 3) d200 = true := rfl
private def d188_l3 : List DesubTree := d200 :: d188_l4
private theorem d188_l3_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 3 d188_l3 = true := checkDesubChildren_cons_of d200_ok d188_l4_ok
private def d201 : DesubTree := (DR 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 2) d201 = true := rfl
private def d188_l2 : List DesubTree := d201 :: d188_l3
private theorem d188_l2_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 2 d188_l2 = true := checkDesubChildren_cons_of d201_ok d188_l3_ok
private def d202 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 1) d202 = true := rfl
private def d188_l1 : List DesubTree := d202 :: d188_l2
private theorem d188_l1_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 1 d188_l1 = true := checkDesubChildren_cons_of d202_ok d188_l2_ok
private def d203 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2524 (A0.setP 0 0) d203 = true := rfl
private def d188_l0 : List DesubTree := d203 :: d188_l1
private theorem d188_l0_ok : checkDesubChildren certSigmaS1Tbl st_2524 A0 0 F 0 d188_l0 = true := checkDesubChildren_cons_of d203_ok d188_l1_ok
private def d188 : DesubTree := BP 0 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2524 A0 d188 = true := checkDesubTree_branchP_of rfl d188_l0_ok
private theorem st_2524_ok : ∃ st mv, certSigmaS1Tbl.get 2524 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2524) (mv := MD d188) rfl (checkSigmaMove_desub_of rfl d188_ok)

private def st_2525 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d204_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2739 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d204_tl_ok : checkDesubChildren certSigmaS1Tbl st_2525 A0 0 T 0 d204_tl = true := rfl
private def d204 : DesubTree := BS 0 d204_tl
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2525 A0 d204 = true := checkDesubTree_branchS_of rfl d204_tl_ok
private theorem st_2525_ok : ∃ st mv, certSigmaS1Tbl.get 2525 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2525) (mv := MD d204) rfl (checkSigmaMove_desub_of rfl d204_ok)

private def st_2526 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 7)
private def d205_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d205_tl_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 7 d205_tl = true := rfl
private def d206_tl : List DesubTree := [(DG 2 1)]
private theorem d206_tl_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 8 d206_tl = true := rfl
private def d207_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 673 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d207_tl_ok : checkDesubChildren certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 7) 1 T 0 d207_tl = true := rfl
private def d207 : DesubTree := BS 1 d207_tl
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 7) d207 = true := checkDesubTree_branchS_of rfl d207_tl_ok
private def d206_l7 : List DesubTree := d207 :: d206_tl
private theorem d206_l7_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 7 d206_l7 = true := checkDesubChildren_cons_of d207_ok d206_tl_ok
private def d208 : DesubTree := (DG 2 1)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 6) d208 = true := rfl
private def d206_l6 : List DesubTree := d208 :: d206_l7
private theorem d206_l6_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 6 d206_l6 = true := checkDesubChildren_cons_of d208_ok d206_l7_ok
private def d209 : DesubTree := (DG 2 1)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 5) d209 = true := rfl
private def d206_l5 : List DesubTree := d209 :: d206_l6
private theorem d206_l5_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 5 d206_l5 = true := checkDesubChildren_cons_of d209_ok d206_l6_ok
private def d210 : DesubTree := (DG 2 1)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 4) d210 = true := rfl
private def d206_l4 : List DesubTree := d210 :: d206_l5
private theorem d206_l4_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 4 d206_l4 = true := checkDesubChildren_cons_of d210_ok d206_l5_ok
private def d211 : DesubTree := (DG 2 1)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 3) d211 = true := rfl
private def d206_l3 : List DesubTree := d211 :: d206_l4
private theorem d206_l3_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 3 d206_l3 = true := checkDesubChildren_cons_of d211_ok d206_l4_ok
private def d212 : DesubTree := (DG 2 1)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 2) d212 = true := rfl
private def d206_l2 : List DesubTree := d212 :: d206_l3
private theorem d206_l2_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 2 d206_l2 = true := checkDesubChildren_cons_of d212_ok d206_l3_ok
private def d213 : DesubTree := (DG 2 1)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 1) d213 = true := rfl
private def d206_l1 : List DesubTree := d213 :: d206_l2
private theorem d206_l1_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 1 d206_l1 = true := checkDesubChildren_cons_of d213_ok d206_l2_ok
private def d214 : DesubTree := (DG 2 1)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2526 ((A0.setS 0 6).setP 1 0) d214 = true := rfl
private def d206_l0 : List DesubTree := d214 :: d206_l1
private theorem d206_l0_ok : checkDesubChildren certSigmaS1Tbl st_2526 (A0.setS 0 6) 1 F 0 d206_l0 = true := checkDesubChildren_cons_of d214_ok d206_l1_ok
private def d206 : DesubTree := BP 1 d206_l0
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 6) d206 = true := checkDesubTree_branchP_of rfl d206_l0_ok
private def d205_l6 : List DesubTree := d206 :: d205_tl
private theorem d205_l6_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 6 d205_l6 = true := checkDesubChildren_cons_of d206_ok d205_tl_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 5) d215 = true := rfl
private def d205_l5 : List DesubTree := d215 :: d205_l6
private theorem d205_l5_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 5 d205_l5 = true := checkDesubChildren_cons_of d215_ok d205_l6_ok
private def d216 : DesubTree := (DL 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 4) d216 = true := rfl
private def d205_l4 : List DesubTree := d216 :: d205_l5
private theorem d205_l4_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 4 d205_l4 = true := checkDesubChildren_cons_of d216_ok d205_l5_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 3) d217 = true := rfl
private def d205_l3 : List DesubTree := d217 :: d205_l4
private theorem d205_l3_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 3 d205_l3 = true := checkDesubChildren_cons_of d217_ok d205_l4_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 2) d218 = true := rfl
private def d205_l2 : List DesubTree := d218 :: d205_l3
private theorem d205_l2_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 2 d205_l2 = true := checkDesubChildren_cons_of d218_ok d205_l3_ok
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 1) d219 = true := rfl
private def d205_l1 : List DesubTree := d219 :: d205_l2
private theorem d205_l1_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 1 d205_l1 = true := checkDesubChildren_cons_of d219_ok d205_l2_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2526 (A0.setS 0 0) d220 = true := rfl
private def d205_l0 : List DesubTree := d220 :: d205_l1
private theorem d205_l0_ok : checkDesubChildren certSigmaS1Tbl st_2526 A0 0 T 0 d205_l0 = true := checkDesubChildren_cons_of d220_ok d205_l1_ok
private def d205 : DesubTree := BS 0 d205_l0
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2526 A0 d205 = true := checkDesubTree_branchS_of rfl d205_l0_ok
private theorem st_2526_ok : ∃ st mv, certSigmaS1Tbl.get 2526 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2526) (mv := MD d205) rfl (checkSigmaMove_desub_of rfl d205_ok)

private def st_2527 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 3)
private def d221_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 680 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d221_tl_ok : checkDesubChildren certSigmaS1Tbl st_2527 A0 0 T 0 d221_tl = true := rfl
private def d221 : DesubTree := BS 0 d221_tl
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2527 A0 d221 = true := checkDesubTree_branchS_of rfl d221_tl_ok
private theorem st_2527_ok : ∃ st mv, certSigmaS1Tbl.get 2527 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2527) (mv := MD d221) rfl (checkSigmaMove_desub_of rfl d221_ok)

private def st_2528 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def d222_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1274 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d222_tl_ok : checkDesubChildren certSigmaS1Tbl st_2528 A0 0 T 0 d222_tl = true := rfl
private def d222 : DesubTree := BS 0 d222_tl
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2528 A0 d222 = true := checkDesubTree_branchS_of rfl d222_tl_ok
private theorem st_2528_ok : ∃ st mv, certSigmaS1Tbl.get 2528 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2528) (mv := MD d222) rfl (checkSigmaMove_desub_of rfl d222_ok)

private def st_2529 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d223_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2725 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d223_tl_ok : checkDesubChildren certSigmaS1Tbl st_2529 A0 0 T 0 d223_tl = true := rfl
private def d223 : DesubTree := BS 0 d223_tl
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2529 A0 d223 = true := checkDesubTree_branchS_of rfl d223_tl_ok
private theorem st_2529_ok : ∃ st mv, certSigmaS1Tbl.get 2529 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2529) (mv := MD d223) rfl (checkSigmaMove_desub_of rfl d223_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2728 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2530 sl1 = true := rfl

private def st_2531 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d224_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d224_tl_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 7 d224_tl = true := rfl
private def d225_tl : List DesubTree := [(DG 2 1)]
private theorem d225_tl_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 8 d225_tl = true := rfl
private def d226_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2750 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d226_tl_ok : checkDesubChildren certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 7) 1 T 0 d226_tl = true := rfl
private def d226 : DesubTree := BS 1 d226_tl
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 7) d226 = true := checkDesubTree_branchS_of rfl d226_tl_ok
private def d225_l7 : List DesubTree := d226 :: d225_tl
private theorem d225_l7_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 7 d225_l7 = true := checkDesubChildren_cons_of d226_ok d225_tl_ok
private def d227 : DesubTree := (DG 2 1)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 6) d227 = true := rfl
private def d225_l6 : List DesubTree := d227 :: d225_l7
private theorem d225_l6_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 6 d225_l6 = true := checkDesubChildren_cons_of d227_ok d225_l7_ok
private def d228 : DesubTree := (DG 2 1)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 5) d228 = true := rfl
private def d225_l5 : List DesubTree := d228 :: d225_l6
private theorem d225_l5_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 5 d225_l5 = true := checkDesubChildren_cons_of d228_ok d225_l6_ok
private def d229 : DesubTree := (DG 2 1)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 4) d229 = true := rfl
private def d225_l4 : List DesubTree := d229 :: d225_l5
private theorem d225_l4_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 4 d225_l4 = true := checkDesubChildren_cons_of d229_ok d225_l5_ok
private def d230 : DesubTree := (DG 2 1)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 3) d230 = true := rfl
private def d225_l3 : List DesubTree := d230 :: d225_l4
private theorem d225_l3_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 3 d225_l3 = true := checkDesubChildren_cons_of d230_ok d225_l4_ok
private def d231 : DesubTree := (DG 2 1)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 2) d231 = true := rfl
private def d225_l2 : List DesubTree := d231 :: d225_l3
private theorem d225_l2_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 2 d225_l2 = true := checkDesubChildren_cons_of d231_ok d225_l3_ok
private def d232 : DesubTree := (DG 2 1)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 1) d232 = true := rfl
private def d225_l1 : List DesubTree := d232 :: d225_l2
private theorem d225_l1_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 1 d225_l1 = true := checkDesubChildren_cons_of d232_ok d225_l2_ok
private def d233 : DesubTree := (DG 2 1)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2531 ((A0.setS 0 6).setP 1 0) d233 = true := rfl
private def d225_l0 : List DesubTree := d233 :: d225_l1
private theorem d225_l0_ok : checkDesubChildren certSigmaS1Tbl st_2531 (A0.setS 0 6) 1 F 0 d225_l0 = true := checkDesubChildren_cons_of d233_ok d225_l1_ok
private def d225 : DesubTree := BP 1 d225_l0
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 6) d225 = true := checkDesubTree_branchP_of rfl d225_l0_ok
private def d224_l6 : List DesubTree := d225 :: d224_tl
private theorem d224_l6_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 6 d224_l6 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 5) d234 = true := rfl
private def d224_l5 : List DesubTree := d234 :: d224_l6
private theorem d224_l5_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 5 d224_l5 = true := checkDesubChildren_cons_of d234_ok d224_l6_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 4) d235 = true := rfl
private def d224_l4 : List DesubTree := d235 :: d224_l5
private theorem d224_l4_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 4 d224_l4 = true := checkDesubChildren_cons_of d235_ok d224_l5_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 3) d236 = true := rfl
private def d224_l3 : List DesubTree := d236 :: d224_l4
private theorem d224_l3_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 3 d224_l3 = true := checkDesubChildren_cons_of d236_ok d224_l4_ok
private def d237 : DesubTree := (DL 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 2) d237 = true := rfl
private def d224_l2 : List DesubTree := d237 :: d224_l3
private theorem d224_l2_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 2 d224_l2 = true := checkDesubChildren_cons_of d237_ok d224_l3_ok
private def d238 : DesubTree := (DL 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 1) d238 = true := rfl
private def d224_l1 : List DesubTree := d238 :: d224_l2
private theorem d224_l1_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 1 d224_l1 = true := checkDesubChildren_cons_of d238_ok d224_l2_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2531 (A0.setS 0 0) d239 = true := rfl
private def d224_l0 : List DesubTree := d239 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS1Tbl st_2531 A0 0 T 0 d224_l0 = true := checkDesubChildren_cons_of d239_ok d224_l1_ok
private def d224 : DesubTree := BS 0 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2531 A0 d224 = true := checkDesubTree_branchS_of rfl d224_l0_ok
private theorem st_2531_ok : ∃ st mv, certSigmaS1Tbl.get 2531 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2531) (mv := MD d224) rfl (checkSigmaMove_desub_of rfl d224_ok)

private def st_2532 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d240_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2752 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d240_tl_ok : checkDesubChildren certSigmaS1Tbl st_2532 A0 0 T 0 d240_tl = true := rfl
private def d240 : DesubTree := BS 0 d240_tl
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2532 A0 d240 = true := checkDesubTree_branchS_of rfl d240_tl_ok
private theorem st_2532_ok : ∃ st mv, certSigmaS1Tbl.get 2532 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2532) (mv := MD d240) rfl (checkSigmaMove_desub_of rfl d240_ok)

private def st_2533 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d241_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2742 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d241_tl_ok : checkDesubChildren certSigmaS1Tbl st_2533 A0 0 T 0 d241_tl = true := rfl
private def d241 : DesubTree := BS 0 d241_tl
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2533 A0 d241 = true := checkDesubTree_branchS_of rfl d241_tl_ok
private theorem st_2533_ok : ∃ st mv, certSigmaS1Tbl.get 2533 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2533) (mv := MD d241) rfl (checkSigmaMove_desub_of rfl d241_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2745 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2534 sl2 = true := rfl

private def st_2535 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d242_tl : List DesubTree := [(DR 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 8 d242_tl = true := rfl
private def d243_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d243_tl_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 7 d243_tl = true := rfl
private def d244_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d244_tl_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 5 d244_tl = true := rfl
private def d245_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d245_tl_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 7 d245_tl = true := rfl
private def d246_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DN (SW 611 2 3 0 1 [5,3,4,8,6,7,1,2,0])),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 6) 2 F 0 d246_tl = true := rfl
private def d246 : DesubTree := BP 2 d246_tl
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 6) d246 = true := checkDesubTree_branchP_of rfl d246_tl_ok
private def d245_l6 : List DesubTree := d246 :: d245_tl
private theorem d245_l6_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 6 d245_l6 = true := checkDesubChildren_cons_of d246_ok d245_tl_ok
private def d247 : DesubTree := (DG 2 1)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 5) d247 = true := rfl
private def d245_l5 : List DesubTree := d247 :: d245_l6
private theorem d245_l5_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 5 d245_l5 = true := checkDesubChildren_cons_of d247_ok d245_l6_ok
private def d248 : DesubTree := (DG 2 1)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 4) d248 = true := rfl
private def d245_l4 : List DesubTree := d248 :: d245_l5
private theorem d245_l4_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 4 d245_l4 = true := checkDesubChildren_cons_of d248_ok d245_l5_ok
private def d249 : DesubTree := (DG 2 1)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 3) d249 = true := rfl
private def d245_l3 : List DesubTree := d249 :: d245_l4
private theorem d245_l3_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 3 d245_l3 = true := checkDesubChildren_cons_of d249_ok d245_l4_ok
private def d250 : DesubTree := (DG 2 1)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 2) d250 = true := rfl
private def d245_l2 : List DesubTree := d250 :: d245_l3
private theorem d245_l2_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 2 d245_l2 = true := checkDesubChildren_cons_of d250_ok d245_l3_ok
private def d251 : DesubTree := (DG 2 1)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 1) d251 = true := rfl
private def d245_l1 : List DesubTree := d251 :: d245_l2
private theorem d245_l1_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 1 d245_l1 = true := checkDesubChildren_cons_of d251_ok d245_l2_ok
private def d252 : DesubTree := (DG 2 1)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2535 ((((A0.setP 0 7).setS 2 6).setP 3 4).setS 0 0) d252 = true := rfl
private def d245_l0 : List DesubTree := d252 :: d245_l1
private theorem d245_l0_ok : checkDesubChildren certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) 0 T 0 d245_l0 = true := checkDesubChildren_cons_of d252_ok d245_l1_ok
private def d245 : DesubTree := BS 0 d245_l0
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 4) d245 = true := checkDesubTree_branchS_of rfl d245_l0_ok
private def d244_l4 : List DesubTree := d245 :: d244_tl
private theorem d244_l4_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 4 d244_l4 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d253 : DesubTree := (DG 5 1)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 3) d253 = true := rfl
private def d244_l3 : List DesubTree := d253 :: d244_l4
private theorem d244_l3_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 3 d244_l3 = true := checkDesubChildren_cons_of d253_ok d244_l4_ok
private def d254 : DesubTree := (DG 5 1)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 2) d254 = true := rfl
private def d244_l2 : List DesubTree := d254 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 2 d244_l2 = true := checkDesubChildren_cons_of d254_ok d244_l3_ok
private def d255 : DesubTree := (DG 5 1)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 1) d255 = true := rfl
private def d244_l1 : List DesubTree := d255 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 1 d244_l1 = true := checkDesubChildren_cons_of d255_ok d244_l2_ok
private def d256 : DesubTree := (DG 5 1)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2535 (((A0.setP 0 7).setS 2 6).setP 3 0) d256 = true := rfl
private def d244_l0 : List DesubTree := d256 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) 3 F 0 d244_l0 = true := checkDesubChildren_cons_of d256_ok d244_l1_ok
private def d244 : DesubTree := BP 3 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 6) d244 = true := checkDesubTree_branchP_of rfl d244_l0_ok
private def d243_l6 : List DesubTree := d244 :: d243_tl
private theorem d243_l6_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 6 d243_l6 = true := checkDesubChildren_cons_of d244_ok d243_tl_ok
private def d257 : DesubTree := (DG 1 0)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 5) d257 = true := rfl
private def d243_l5 : List DesubTree := d257 :: d243_l6
private theorem d243_l5_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 5 d243_l5 = true := checkDesubChildren_cons_of d257_ok d243_l6_ok
private def d258 : DesubTree := (DG 1 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 4) d258 = true := rfl
private def d243_l4 : List DesubTree := d258 :: d243_l5
private theorem d243_l4_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 4 d243_l4 = true := checkDesubChildren_cons_of d258_ok d243_l5_ok
private def d259 : DesubTree := (DG 1 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 3) d259 = true := rfl
private def d243_l3 : List DesubTree := d259 :: d243_l4
private theorem d243_l3_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 3 d243_l3 = true := checkDesubChildren_cons_of d259_ok d243_l4_ok
private def d260 : DesubTree := (DG 1 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 2) d260 = true := rfl
private def d243_l2 : List DesubTree := d260 :: d243_l3
private theorem d243_l2_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 2 d243_l2 = true := checkDesubChildren_cons_of d260_ok d243_l3_ok
private def d261 : DesubTree := (DG 1 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 1) d261 = true := rfl
private def d243_l1 : List DesubTree := d261 :: d243_l2
private theorem d243_l1_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 1 d243_l1 = true := checkDesubChildren_cons_of d261_ok d243_l2_ok
private def d262 : DesubTree := (DG 1 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2535 ((A0.setP 0 7).setS 2 0) d262 = true := rfl
private def d243_l0 : List DesubTree := d262 :: d243_l1
private theorem d243_l0_ok : checkDesubChildren certSigmaS1Tbl st_2535 (A0.setP 0 7) 2 T 0 d243_l0 = true := checkDesubChildren_cons_of d262_ok d243_l1_ok
private def d243 : DesubTree := BS 2 d243_l0
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 7) d243 = true := checkDesubTree_branchS_of rfl d243_l0_ok
private def d242_l7 : List DesubTree := d243 :: d242_tl
private theorem d242_l7_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 7 d242_l7 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d263 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 6) d263 = true := rfl
private def d242_l6 : List DesubTree := d263 :: d242_l7
private theorem d242_l6_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 6 d242_l6 = true := checkDesubChildren_cons_of d263_ok d242_l7_ok
private def d264 : DesubTree := (DR 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 5) d264 = true := rfl
private def d242_l5 : List DesubTree := d264 :: d242_l6
private theorem d242_l5_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 5 d242_l5 = true := checkDesubChildren_cons_of d264_ok d242_l6_ok
private def d265 : DesubTree := (DR 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 4) d265 = true := rfl
private def d242_l4 : List DesubTree := d265 :: d242_l5
private theorem d242_l4_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 4 d242_l4 = true := checkDesubChildren_cons_of d265_ok d242_l5_ok
private def d266 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 3) d266 = true := rfl
private def d242_l3 : List DesubTree := d266 :: d242_l4
private theorem d242_l3_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 3 d242_l3 = true := checkDesubChildren_cons_of d266_ok d242_l4_ok
private def d267 : DesubTree := (DR 0)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 2) d267 = true := rfl
private def d242_l2 : List DesubTree := d267 :: d242_l3
private theorem d242_l2_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 2 d242_l2 = true := checkDesubChildren_cons_of d267_ok d242_l3_ok
private def d268 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 1) d268 = true := rfl
private def d242_l1 : List DesubTree := d268 :: d242_l2
private theorem d242_l1_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 1 d242_l1 = true := checkDesubChildren_cons_of d268_ok d242_l2_ok
private def d269 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2535 (A0.setP 0 0) d269 = true := rfl
private def d242_l0 : List DesubTree := d269 :: d242_l1
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl st_2535 A0 0 F 0 d242_l0 = true := checkDesubChildren_cons_of d269_ok d242_l1_ok
private def d242 : DesubTree := BP 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2535 A0 d242 = true := checkDesubTree_branchP_of rfl d242_l0_ok
private theorem st_2535_ok : ∃ st mv, certSigmaS1Tbl.get 2535 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2535) (mv := MD d242) rfl (checkSigmaMove_desub_of rfl d242_ok)

private def st_2536 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d270_tl : List DesubTree := [(DR 0)]
private theorem d270_tl_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 8 d270_tl = true := rfl
private def d271_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 7 d271_tl = true := rfl
private def d272_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2713 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d272_tl_ok : checkDesubChildren certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 6) 2 F 0 d272_tl = true := rfl
private def d272 : DesubTree := BP 2 d272_tl
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 6) d272 = true := checkDesubTree_branchP_of rfl d272_tl_ok
private def d271_l6 : List DesubTree := d272 :: d271_tl
private theorem d271_l6_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 6 d271_l6 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d273 : DesubTree := (DG 1 0)
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 5) d273 = true := rfl
private def d271_l5 : List DesubTree := d273 :: d271_l6
private theorem d271_l5_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 5 d271_l5 = true := checkDesubChildren_cons_of d273_ok d271_l6_ok
private def d274 : DesubTree := (DG 1 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 4) d274 = true := rfl
private def d271_l4 : List DesubTree := d274 :: d271_l5
private theorem d271_l4_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 4 d271_l4 = true := checkDesubChildren_cons_of d274_ok d271_l5_ok
private def d275 : DesubTree := (DG 1 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 3) d275 = true := rfl
private def d271_l3 : List DesubTree := d275 :: d271_l4
private theorem d271_l3_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 3 d271_l3 = true := checkDesubChildren_cons_of d275_ok d271_l4_ok
private def d276 : DesubTree := (DG 1 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 2) d276 = true := rfl
private def d271_l2 : List DesubTree := d276 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 2 d271_l2 = true := checkDesubChildren_cons_of d276_ok d271_l3_ok
private def d277 : DesubTree := (DG 1 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 1) d277 = true := rfl
private def d271_l1 : List DesubTree := d277 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 1 d271_l1 = true := checkDesubChildren_cons_of d277_ok d271_l2_ok
private def d278 : DesubTree := (DG 1 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2536 ((A0.setP 0 7).setS 1 0) d278 = true := rfl
private def d271_l0 : List DesubTree := d278 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl st_2536 (A0.setP 0 7) 1 T 0 d271_l0 = true := checkDesubChildren_cons_of d278_ok d271_l1_ok
private def d271 : DesubTree := BS 1 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 7) d271 = true := checkDesubTree_branchS_of rfl d271_l0_ok
private def d270_l7 : List DesubTree := d271 :: d270_tl
private theorem d270_l7_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 7 d270_l7 = true := checkDesubChildren_cons_of d271_ok d270_tl_ok
private def d279 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 6) d279 = true := rfl
private def d270_l6 : List DesubTree := d279 :: d270_l7
private theorem d270_l6_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 6 d270_l6 = true := checkDesubChildren_cons_of d279_ok d270_l7_ok
private def d280 : DesubTree := (DR 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 5) d280 = true := rfl
private def d270_l5 : List DesubTree := d280 :: d270_l6
private theorem d270_l5_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 5 d270_l5 = true := checkDesubChildren_cons_of d280_ok d270_l6_ok
private def d281 : DesubTree := (DR 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 4) d281 = true := rfl
private def d270_l4 : List DesubTree := d281 :: d270_l5
private theorem d270_l4_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 4 d270_l4 = true := checkDesubChildren_cons_of d281_ok d270_l5_ok
private def d282 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 3) d282 = true := rfl
private def d270_l3 : List DesubTree := d282 :: d270_l4
private theorem d270_l3_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 3 d270_l3 = true := checkDesubChildren_cons_of d282_ok d270_l4_ok
private def d283 : DesubTree := (DR 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 2) d283 = true := rfl
private def d270_l2 : List DesubTree := d283 :: d270_l3
private theorem d270_l2_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 2 d270_l2 = true := checkDesubChildren_cons_of d283_ok d270_l3_ok
private def d284 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 1) d284 = true := rfl
private def d270_l1 : List DesubTree := d284 :: d270_l2
private theorem d270_l1_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 1 d270_l1 = true := checkDesubChildren_cons_of d284_ok d270_l2_ok
private def d285 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2536 (A0.setP 0 0) d285 = true := rfl
private def d270_l0 : List DesubTree := d285 :: d270_l1
private theorem d270_l0_ok : checkDesubChildren certSigmaS1Tbl st_2536 A0 0 F 0 d270_l0 = true := checkDesubChildren_cons_of d285_ok d270_l1_ok
private def d270 : DesubTree := BP 0 d270_l0
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2536 A0 d270 = true := checkDesubTree_branchP_of rfl d270_l0_ok
private theorem st_2536_ok : ∃ st mv, certSigmaS1Tbl.get 2536 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2536) (mv := MD d270) rfl (checkSigmaMove_desub_of rfl d270_ok)

private def st_2537 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d286_tl : List DesubTree := [(DR 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 8 d286_tl = true := rfl
private def d287_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 7 d287_tl = true := rfl
private def d288_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 635 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d288_tl_ok : checkDesubChildren certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 6) 2 F 0 d288_tl = true := rfl
private def d288 : DesubTree := BP 2 d288_tl
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 6) d288 = true := checkDesubTree_branchP_of rfl d288_tl_ok
private def d287_l6 : List DesubTree := d288 :: d287_tl
private theorem d287_l6_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 6 d287_l6 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DG 1 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 5) d289 = true := rfl
private def d287_l5 : List DesubTree := d289 :: d287_l6
private theorem d287_l5_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 5 d287_l5 = true := checkDesubChildren_cons_of d289_ok d287_l6_ok
private def d290 : DesubTree := (DG 1 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 4) d290 = true := rfl
private def d287_l4 : List DesubTree := d290 :: d287_l5
private theorem d287_l4_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 4 d287_l4 = true := checkDesubChildren_cons_of d290_ok d287_l5_ok
private def d291 : DesubTree := (DG 1 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 3) d291 = true := rfl
private def d287_l3 : List DesubTree := d291 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 3 d287_l3 = true := checkDesubChildren_cons_of d291_ok d287_l4_ok
private def d292 : DesubTree := (DG 1 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 2) d292 = true := rfl
private def d287_l2 : List DesubTree := d292 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 2 d287_l2 = true := checkDesubChildren_cons_of d292_ok d287_l3_ok
private def d293 : DesubTree := (DG 1 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 1) d293 = true := rfl
private def d287_l1 : List DesubTree := d293 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 1 d287_l1 = true := checkDesubChildren_cons_of d293_ok d287_l2_ok
private def d294 : DesubTree := (DG 1 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2537 ((A0.setP 0 7).setS 1 0) d294 = true := rfl
private def d287_l0 : List DesubTree := d294 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl st_2537 (A0.setP 0 7) 1 T 0 d287_l0 = true := checkDesubChildren_cons_of d294_ok d287_l1_ok
private def d287 : DesubTree := BS 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 7) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d286_l7 : List DesubTree := d287 :: d286_tl
private theorem d286_l7_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 7 d286_l7 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d295 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 6) d295 = true := rfl
private def d286_l6 : List DesubTree := d295 :: d286_l7
private theorem d286_l6_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 6 d286_l6 = true := checkDesubChildren_cons_of d295_ok d286_l7_ok
private def d296 : DesubTree := (DR 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 5) d296 = true := rfl
private def d286_l5 : List DesubTree := d296 :: d286_l6
private theorem d286_l5_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 5 d286_l5 = true := checkDesubChildren_cons_of d296_ok d286_l6_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 4) d297 = true := rfl
private def d286_l4 : List DesubTree := d297 :: d286_l5
private theorem d286_l4_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 4 d286_l4 = true := checkDesubChildren_cons_of d297_ok d286_l5_ok
private def d298 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 3) d298 = true := rfl
private def d286_l3 : List DesubTree := d298 :: d286_l4
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 3 d286_l3 = true := checkDesubChildren_cons_of d298_ok d286_l4_ok
private def d299 : DesubTree := (DR 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 2) d299 = true := rfl
private def d286_l2 : List DesubTree := d299 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 2 d286_l2 = true := checkDesubChildren_cons_of d299_ok d286_l3_ok
private def d300 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 1) d300 = true := rfl
private def d286_l1 : List DesubTree := d300 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 1 d286_l1 = true := checkDesubChildren_cons_of d300_ok d286_l2_ok
private def d301 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2537 (A0.setP 0 0) d301 = true := rfl
private def d286_l0 : List DesubTree := d301 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl st_2537 A0 0 F 0 d286_l0 = true := checkDesubChildren_cons_of d301_ok d286_l1_ok
private def d286 : DesubTree := BP 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2537 A0 d286 = true := checkDesubTree_branchP_of rfl d286_l0_ok
private theorem st_2537_ok : ∃ st mv, certSigmaS1Tbl.get 2537 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2537) (mv := MD d286) rfl (checkSigmaMove_desub_of rfl d286_ok)

private def st_2538 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d302_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 7 d302_tl = true := rfl
private def d303_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 5 d303_tl = true := rfl
private def d304_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 999 1 2 0 0 [1,3,4,2,5,7,8,6,0])),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d304_tl_ok : checkDesubChildren certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 4) 2 T 0 d304_tl = true := rfl
private def d304 : DesubTree := BS 2 d304_tl
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 4) d304 = true := checkDesubTree_branchS_of rfl d304_tl_ok
private def d303_l4 : List DesubTree := d304 :: d303_tl
private theorem d303_l4_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 4 d303_l4 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d305 : DesubTree := (DR 1)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 3) d305 = true := rfl
private def d303_l3 : List DesubTree := d305 :: d303_l4
private theorem d303_l3_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 3 d303_l3 = true := checkDesubChildren_cons_of d305_ok d303_l4_ok
private def d306 : DesubTree := (DR 1)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 2) d306 = true := rfl
private def d303_l2 : List DesubTree := d306 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 2 d303_l2 = true := checkDesubChildren_cons_of d306_ok d303_l3_ok
private def d307 : DesubTree := (DR 1)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 1) d307 = true := rfl
private def d303_l1 : List DesubTree := d307 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 1 d303_l1 = true := checkDesubChildren_cons_of d307_ok d303_l2_ok
private def d308 : DesubTree := (DR 1)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2538 ((A0.setS 0 6).setP 1 0) d308 = true := rfl
private def d303_l0 : List DesubTree := d308 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS1Tbl st_2538 (A0.setS 0 6) 1 F 0 d303_l0 = true := checkDesubChildren_cons_of d308_ok d303_l1_ok
private def d303 : DesubTree := BP 1 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 6) d303 = true := checkDesubTree_branchP_of rfl d303_l0_ok
private def d302_l6 : List DesubTree := d303 :: d302_tl
private theorem d302_l6_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 6 d302_l6 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 5) d309 = true := rfl
private def d302_l5 : List DesubTree := d309 :: d302_l6
private theorem d302_l5_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 5 d302_l5 = true := checkDesubChildren_cons_of d309_ok d302_l6_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 4) d310 = true := rfl
private def d302_l4 : List DesubTree := d310 :: d302_l5
private theorem d302_l4_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 4 d302_l4 = true := checkDesubChildren_cons_of d310_ok d302_l5_ok
private def d311 : DesubTree := (DL 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 3) d311 = true := rfl
private def d302_l3 : List DesubTree := d311 :: d302_l4
private theorem d302_l3_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 3 d302_l3 = true := checkDesubChildren_cons_of d311_ok d302_l4_ok
private def d312 : DesubTree := (DL 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 2) d312 = true := rfl
private def d302_l2 : List DesubTree := d312 :: d302_l3
private theorem d302_l2_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 2 d302_l2 = true := checkDesubChildren_cons_of d312_ok d302_l3_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 1) d313 = true := rfl
private def d302_l1 : List DesubTree := d313 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 1 d302_l1 = true := checkDesubChildren_cons_of d313_ok d302_l2_ok
private def d314 : DesubTree := (DL 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2538 (A0.setS 0 0) d314 = true := rfl
private def d302_l0 : List DesubTree := d314 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl st_2538 A0 0 T 0 d302_l0 = true := checkDesubChildren_cons_of d314_ok d302_l1_ok
private def d302 : DesubTree := BS 0 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2538 A0 d302 = true := checkDesubTree_branchS_of rfl d302_l0_ok
private theorem st_2538_ok : ∃ st mv, certSigmaS1Tbl.get 2538 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2538) (mv := MD d302) rfl (checkSigmaMove_desub_of rfl d302_ok)

private def st_2539 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d315_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 7 d315_tl = true := rfl
private def d316_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 5 d316_tl = true := rfl
private def d317_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 686 1 2 0 0 [1,3,4,2,5,7,8,6,0])),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d317_tl_ok : checkDesubChildren certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 4) 2 T 0 d317_tl = true := rfl
private def d317 : DesubTree := BS 2 d317_tl
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 4) d317 = true := checkDesubTree_branchS_of rfl d317_tl_ok
private def d316_l4 : List DesubTree := d317 :: d316_tl
private theorem d316_l4_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 4 d316_l4 = true := checkDesubChildren_cons_of d317_ok d316_tl_ok
private def d318 : DesubTree := (DR 1)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 3) d318 = true := rfl
private def d316_l3 : List DesubTree := d318 :: d316_l4
private theorem d316_l3_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 3 d316_l3 = true := checkDesubChildren_cons_of d318_ok d316_l4_ok
private def d319 : DesubTree := (DR 1)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 2) d319 = true := rfl
private def d316_l2 : List DesubTree := d319 :: d316_l3
private theorem d316_l2_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 2 d316_l2 = true := checkDesubChildren_cons_of d319_ok d316_l3_ok
private def d320 : DesubTree := (DR 1)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 1) d320 = true := rfl
private def d316_l1 : List DesubTree := d320 :: d316_l2
private theorem d316_l1_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 1 d316_l1 = true := checkDesubChildren_cons_of d320_ok d316_l2_ok
private def d321 : DesubTree := (DR 1)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2539 ((A0.setS 0 6).setP 1 0) d321 = true := rfl
private def d316_l0 : List DesubTree := d321 :: d316_l1
private theorem d316_l0_ok : checkDesubChildren certSigmaS1Tbl st_2539 (A0.setS 0 6) 1 F 0 d316_l0 = true := checkDesubChildren_cons_of d321_ok d316_l1_ok
private def d316 : DesubTree := BP 1 d316_l0
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 6) d316 = true := checkDesubTree_branchP_of rfl d316_l0_ok
private def d315_l6 : List DesubTree := d316 :: d315_tl
private theorem d315_l6_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 6 d315_l6 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d322 : DesubTree := (DL 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 5) d322 = true := rfl
private def d315_l5 : List DesubTree := d322 :: d315_l6
private theorem d315_l5_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 5 d315_l5 = true := checkDesubChildren_cons_of d322_ok d315_l6_ok
private def d323 : DesubTree := (DL 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 4) d323 = true := rfl
private def d315_l4 : List DesubTree := d323 :: d315_l5
private theorem d315_l4_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 4 d315_l4 = true := checkDesubChildren_cons_of d323_ok d315_l5_ok
private def d324 : DesubTree := (DL 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 3) d324 = true := rfl
private def d315_l3 : List DesubTree := d324 :: d315_l4
private theorem d315_l3_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 3 d315_l3 = true := checkDesubChildren_cons_of d324_ok d315_l4_ok
private def d325 : DesubTree := (DL 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 2) d325 = true := rfl
private def d315_l2 : List DesubTree := d325 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 2 d315_l2 = true := checkDesubChildren_cons_of d325_ok d315_l3_ok
private def d326 : DesubTree := (DL 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 1) d326 = true := rfl
private def d315_l1 : List DesubTree := d326 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 1 d315_l1 = true := checkDesubChildren_cons_of d326_ok d315_l2_ok
private def d327 : DesubTree := (DL 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2539 (A0.setS 0 0) d327 = true := rfl
private def d315_l0 : List DesubTree := d327 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl st_2539 A0 0 T 0 d315_l0 = true := checkDesubChildren_cons_of d327_ok d315_l1_ok
private def d315 : DesubTree := BS 0 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2539 A0 d315 = true := checkDesubTree_branchS_of rfl d315_l0_ok
private theorem st_2539_ok : ∃ st mv, certSigmaS1Tbl.get 2539 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2539) (mv := MD d315) rfl (checkSigmaMove_desub_of rfl d315_ok)

private def st_2540 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d328_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl st_2540 A0 0 T 0 d328_tl = true := rfl
private def d328 : DesubTree := BS 0 d328_tl
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2540 A0 d328 = true := checkDesubTree_branchS_of rfl d328_tl_ok
private theorem st_2540_ok : ∃ st mv, certSigmaS1Tbl.get 2540 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2540) (mv := MD d328) rfl (checkSigmaMove_desub_of rfl d328_ok)

private def st_2541 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d329_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d329_tl_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 7 d329_tl = true := rfl
private def d330_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d330_tl_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 5 d330_tl = true := rfl
private def d331_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 672 2 0 1 0 [5,8,6,7,0,3,1,2,4])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 4) 1 T 0 d331_tl = true := rfl
private def d331 : DesubTree := BS 1 d331_tl
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 4) d331 = true := checkDesubTree_branchS_of rfl d331_tl_ok
private def d330_l4 : List DesubTree := d331 :: d330_tl
private theorem d330_l4_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 4 d330_l4 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d332 : DesubTree := (DG 3 1)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 3) d332 = true := rfl
private def d330_l3 : List DesubTree := d332 :: d330_l4
private theorem d330_l3_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 3 d330_l3 = true := checkDesubChildren_cons_of d332_ok d330_l4_ok
private def d333 : DesubTree := (DG 3 1)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 2) d333 = true := rfl
private def d330_l2 : List DesubTree := d333 :: d330_l3
private theorem d330_l2_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 2 d330_l2 = true := checkDesubChildren_cons_of d333_ok d330_l3_ok
private def d334 : DesubTree := (DG 3 1)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 1) d334 = true := rfl
private def d330_l1 : List DesubTree := d334 :: d330_l2
private theorem d330_l1_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 1 d330_l1 = true := checkDesubChildren_cons_of d334_ok d330_l2_ok
private def d335 : DesubTree := (DG 3 1)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2541 ((A0.setS 0 6).setP 2 0) d335 = true := rfl
private def d330_l0 : List DesubTree := d335 :: d330_l1
private theorem d330_l0_ok : checkDesubChildren certSigmaS1Tbl st_2541 (A0.setS 0 6) 2 F 0 d330_l0 = true := checkDesubChildren_cons_of d335_ok d330_l1_ok
private def d330 : DesubTree := BP 2 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 6) d330 = true := checkDesubTree_branchP_of rfl d330_l0_ok
private def d329_l6 : List DesubTree := d330 :: d329_tl
private theorem d329_l6_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 6 d329_l6 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d336 : DesubTree := (DL 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 5) d336 = true := rfl
private def d329_l5 : List DesubTree := d336 :: d329_l6
private theorem d329_l5_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 5 d329_l5 = true := checkDesubChildren_cons_of d336_ok d329_l6_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 4) d337 = true := rfl
private def d329_l4 : List DesubTree := d337 :: d329_l5
private theorem d329_l4_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 4 d329_l4 = true := checkDesubChildren_cons_of d337_ok d329_l5_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 3) d338 = true := rfl
private def d329_l3 : List DesubTree := d338 :: d329_l4
private theorem d329_l3_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 3 d329_l3 = true := checkDesubChildren_cons_of d338_ok d329_l4_ok
private def d339 : DesubTree := (DL 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 2) d339 = true := rfl
private def d329_l2 : List DesubTree := d339 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 2 d329_l2 = true := checkDesubChildren_cons_of d339_ok d329_l3_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 1) d340 = true := rfl
private def d329_l1 : List DesubTree := d340 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 1 d329_l1 = true := checkDesubChildren_cons_of d340_ok d329_l2_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2541 (A0.setS 0 0) d341 = true := rfl
private def d329_l0 : List DesubTree := d341 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS1Tbl st_2541 A0 0 T 0 d329_l0 = true := checkDesubChildren_cons_of d341_ok d329_l1_ok
private def d329 : DesubTree := BS 0 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2541 A0 d329 = true := checkDesubTree_branchS_of rfl d329_l0_ok
private theorem st_2541_ok : ∃ st mv, certSigmaS1Tbl.get 2541 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2541) (mv := MD d329) rfl (checkSigmaMove_desub_of rfl d329_ok)

private def st_2542 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d342_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 676 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS1Tbl st_2542 A0 0 T 0 d342_tl = true := rfl
private def d342 : DesubTree := BS 0 d342_tl
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2542 A0 d342 = true := checkDesubTree_branchS_of rfl d342_tl_ok
private theorem st_2542_ok : ∃ st mv, certSigmaS1Tbl.get 2542 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2542) (mv := MD d342) rfl (checkSigmaMove_desub_of rfl d342_ok)

private def st_2543 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d343_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2721 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d343_tl_ok : checkDesubChildren certSigmaS1Tbl st_2543 A0 0 T 0 d343_tl = true := rfl
private def d343 : DesubTree := BS 0 d343_tl
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2543 A0 d343 = true := checkDesubTree_branchS_of rfl d343_tl_ok
private theorem st_2543_ok : ∃ st mv, certSigmaS1Tbl.get 2543 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2543) (mv := MD d343) rfl (checkSigmaMove_desub_of rfl d343_ok)

private def st_2544 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d344_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 2),(DR 2),(DR 2),(BS 1 [(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 679 1 0 0 0 [2,3,5,6,4,0,1])),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d344_tl_ok : checkDesubChildren certSigmaS1Tbl st_2544 A0 0 T 0 d344_tl = true := rfl
private def d344 : DesubTree := BS 0 d344_tl
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2544 A0 d344 = true := checkDesubTree_branchS_of rfl d344_tl_ok
private theorem st_2544_ok : ∃ st mv, certSigmaS1Tbl.get 2544 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2544) (mv := MD d344) rfl (checkSigmaMove_desub_of rfl d344_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2730 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2545 sl3 = true := rfl

private def st_2546 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d345_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 2),(DR 2),(DR 2),(BS 1 [(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1270 1 0 0 0 [2,3,5,6,4,0,1])),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d345_tl_ok : checkDesubChildren certSigmaS1Tbl st_2546 A0 0 T 0 d345_tl = true := rfl
private def d345 : DesubTree := BS 0 d345_tl
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2546 A0 d345 = true := checkDesubTree_branchS_of rfl d345_tl_ok
private theorem st_2546_ok : ∃ st mv, certSigmaS1Tbl.get 2546 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2546) (mv := MD d345) rfl (checkSigmaMove_desub_of rfl d345_ok)

private def st_2547 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d346_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2732 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d346_tl_ok : checkDesubChildren certSigmaS1Tbl st_2547 A0 0 T 0 d346_tl = true := rfl
private def d346 : DesubTree := BS 0 d346_tl
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2547 A0 d346 = true := checkDesubTree_branchS_of rfl d346_tl_ok
private theorem st_2547_ok : ∃ st mv, certSigmaS1Tbl.get 2547 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2547) (mv := MD d346) rfl (checkSigmaMove_desub_of rfl d346_ok)

private def sl4 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2733 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2735 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2548 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1925 0 0 0 0 [0,1,2])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2550 sl5 = true := rfl

private def st_2551 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d347_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 7 d347_tl = true := rfl
private def d348_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d348_tl_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 5 d348_tl = true := rfl
private def d349_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 2749 2 0 1 0 [5,8,6,7,0,3,1,2,4])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d349_tl_ok : checkDesubChildren certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 4) 1 T 0 d349_tl = true := rfl
private def d349 : DesubTree := BS 1 d349_tl
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 4) d349 = true := checkDesubTree_branchS_of rfl d349_tl_ok
private def d348_l4 : List DesubTree := d349 :: d348_tl
private theorem d348_l4_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 4 d348_l4 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (DG 3 1)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 3) d350 = true := rfl
private def d348_l3 : List DesubTree := d350 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 3 d348_l3 = true := checkDesubChildren_cons_of d350_ok d348_l4_ok
private def d351 : DesubTree := (DG 3 1)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 2) d351 = true := rfl
private def d348_l2 : List DesubTree := d351 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 2 d348_l2 = true := checkDesubChildren_cons_of d351_ok d348_l3_ok
private def d352 : DesubTree := (DG 3 1)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 1) d352 = true := rfl
private def d348_l1 : List DesubTree := d352 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 1 d348_l1 = true := checkDesubChildren_cons_of d352_ok d348_l2_ok
private def d353 : DesubTree := (DG 3 1)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2551 ((A0.setS 0 6).setP 2 0) d353 = true := rfl
private def d348_l0 : List DesubTree := d353 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS1Tbl st_2551 (A0.setS 0 6) 2 F 0 d348_l0 = true := checkDesubChildren_cons_of d353_ok d348_l1_ok
private def d348 : DesubTree := BP 2 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 6) d348 = true := checkDesubTree_branchP_of rfl d348_l0_ok
private def d347_l6 : List DesubTree := d348 :: d347_tl
private theorem d347_l6_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 6 d347_l6 = true := checkDesubChildren_cons_of d348_ok d347_tl_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 5) d354 = true := rfl
private def d347_l5 : List DesubTree := d354 :: d347_l6
private theorem d347_l5_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 5 d347_l5 = true := checkDesubChildren_cons_of d354_ok d347_l6_ok
private def d355 : DesubTree := (DL 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 4) d355 = true := rfl
private def d347_l4 : List DesubTree := d355 :: d347_l5
private theorem d347_l4_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 4 d347_l4 = true := checkDesubChildren_cons_of d355_ok d347_l5_ok
private def d356 : DesubTree := (DL 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 3) d356 = true := rfl
private def d347_l3 : List DesubTree := d356 :: d347_l4
private theorem d347_l3_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 3 d347_l3 = true := checkDesubChildren_cons_of d356_ok d347_l4_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 2) d357 = true := rfl
private def d347_l2 : List DesubTree := d357 :: d347_l3
private theorem d347_l2_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 2 d347_l2 = true := checkDesubChildren_cons_of d357_ok d347_l3_ok
private def d358 : DesubTree := (DL 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 1) d358 = true := rfl
private def d347_l1 : List DesubTree := d358 :: d347_l2
private theorem d347_l1_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 1 d347_l1 = true := checkDesubChildren_cons_of d358_ok d347_l2_ok
private def d359 : DesubTree := (DL 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2551 (A0.setS 0 0) d359 = true := rfl
private def d347_l0 : List DesubTree := d359 :: d347_l1
private theorem d347_l0_ok : checkDesubChildren certSigmaS1Tbl st_2551 A0 0 T 0 d347_l0 = true := checkDesubChildren_cons_of d359_ok d347_l1_ok
private def d347 : DesubTree := BS 0 d347_l0
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2551 A0 d347 = true := checkDesubTree_branchS_of rfl d347_l0_ok
private theorem st_2551_ok : ∃ st mv, certSigmaS1Tbl.get 2551 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2551) (mv := MD d347) rfl (checkSigmaMove_desub_of rfl d347_ok)

private def st_2552 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d360_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2756 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d360_tl_ok : checkDesubChildren certSigmaS1Tbl st_2552 A0 0 T 0 d360_tl = true := rfl
private def d360 : DesubTree := BS 0 d360_tl
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2552 A0 d360 = true := checkDesubTree_branchS_of rfl d360_tl_ok
private theorem st_2552_ok : ∃ st mv, certSigmaS1Tbl.get 2552 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2552) (mv := MD d360) rfl (checkSigmaMove_desub_of rfl d360_ok)

private def st_2553 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d361_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2754 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d361_tl_ok : checkDesubChildren certSigmaS1Tbl st_2553 A0 0 T 0 d361_tl = true := rfl
private def d361 : DesubTree := BS 0 d361_tl
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2553 A0 d361 = true := checkDesubTree_branchS_of rfl d361_tl_ok
private theorem st_2553_ok : ∃ st mv, certSigmaS1Tbl.get 2553 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2553) (mv := MD d361) rfl (checkSigmaMove_desub_of rfl d361_ok)

private def st_2554 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d362_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 2),(DR 2),(DR 2),(BS 1 [(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1769 1 0 0 0 [2,3,5,6,4,0,1])),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS1Tbl st_2554 A0 0 T 0 d362_tl = true := rfl
private def d362 : DesubTree := BS 0 d362_tl
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2554 A0 d362 = true := checkDesubTree_branchS_of rfl d362_tl_ok
private theorem st_2554_ok : ∃ st mv, certSigmaS1Tbl.get 2554 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2554) (mv := MD d362) rfl (checkSigmaMove_desub_of rfl d362_ok)

private def st_2555 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 15)
private def d363_tl : List DesubTree := [(DR 0)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 8 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 7 d364_tl = true := rfl
private def d365_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 5 d365_tl = true := rfl
private def d366_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d366_tl_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 7 d366_tl = true := rfl
private def d367_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 610 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d367_tl_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 6) 1 F 0 d367_tl = true := rfl
private def d367 : DesubTree := BP 1 d367_tl
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 6) d367 = true := checkDesubTree_branchP_of rfl d367_tl_ok
private def d366_l6 : List DesubTree := d367 :: d366_tl
private theorem d366_l6_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 6 d366_l6 = true := checkDesubChildren_cons_of d367_ok d366_tl_ok
private def d368 : DesubTree := (DG 1 1)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 5) d368 = true := rfl
private def d366_l5 : List DesubTree := d368 :: d366_l6
private theorem d366_l5_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 5 d366_l5 = true := checkDesubChildren_cons_of d368_ok d366_l6_ok
private def d369 : DesubTree := (DG 1 1)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 4) d369 = true := rfl
private def d366_l4 : List DesubTree := d369 :: d366_l5
private theorem d366_l4_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 4 d366_l4 = true := checkDesubChildren_cons_of d369_ok d366_l5_ok
private def d370 : DesubTree := (DG 1 1)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 3) d370 = true := rfl
private def d366_l3 : List DesubTree := d370 :: d366_l4
private theorem d366_l3_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 3 d366_l3 = true := checkDesubChildren_cons_of d370_ok d366_l4_ok
private def d371 : DesubTree := (DG 1 1)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 2) d371 = true := rfl
private def d366_l2 : List DesubTree := d371 :: d366_l3
private theorem d366_l2_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 2 d366_l2 = true := checkDesubChildren_cons_of d371_ok d366_l3_ok
private def d372 : DesubTree := (DG 1 1)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 1) d372 = true := rfl
private def d366_l1 : List DesubTree := d372 :: d366_l2
private theorem d366_l1_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 1 d366_l1 = true := checkDesubChildren_cons_of d372_ok d366_l2_ok
private def d373 : DesubTree := (DG 1 1)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2555 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 0 0) d373 = true := rfl
private def d366_l0 : List DesubTree := d373 :: d366_l1
private theorem d366_l0_ok : checkDesubChildren certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) 0 T 0 d366_l0 = true := checkDesubChildren_cons_of d373_ok d366_l1_ok
private def d366 : DesubTree := BS 0 d366_l0
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 4) d366 = true := checkDesubTree_branchS_of rfl d366_l0_ok
private def d365_l4 : List DesubTree := d366 :: d365_tl
private theorem d365_l4_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 4 d365_l4 = true := checkDesubChildren_cons_of d366_ok d365_tl_ok
private def d374 : DesubTree := (DG 4 1)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 3) d374 = true := rfl
private def d365_l3 : List DesubTree := d374 :: d365_l4
private theorem d365_l3_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 3 d365_l3 = true := checkDesubChildren_cons_of d374_ok d365_l4_ok
private def d375 : DesubTree := (DG 4 1)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 2) d375 = true := rfl
private def d365_l2 : List DesubTree := d375 :: d365_l3
private theorem d365_l2_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 2 d365_l2 = true := checkDesubChildren_cons_of d375_ok d365_l3_ok
private def d376 : DesubTree := (DG 4 1)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 1) d376 = true := rfl
private def d365_l1 : List DesubTree := d376 :: d365_l2
private theorem d365_l1_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 1 d365_l1 = true := checkDesubChildren_cons_of d376_ok d365_l2_ok
private def d377 : DesubTree := (DG 4 1)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2555 (((A0.setP 0 7).setS 1 6).setP 2 0) d377 = true := rfl
private def d365_l0 : List DesubTree := d377 :: d365_l1
private theorem d365_l0_ok : checkDesubChildren certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) 2 F 0 d365_l0 = true := checkDesubChildren_cons_of d377_ok d365_l1_ok
private def d365 : DesubTree := BP 2 d365_l0
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 6) d365 = true := checkDesubTree_branchP_of rfl d365_l0_ok
private def d364_l6 : List DesubTree := d365 :: d364_tl
private theorem d364_l6_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 6 d364_l6 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d378 : DesubTree := (DG 0 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 5) d378 = true := rfl
private def d364_l5 : List DesubTree := d378 :: d364_l6
private theorem d364_l5_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 5 d364_l5 = true := checkDesubChildren_cons_of d378_ok d364_l6_ok
private def d379 : DesubTree := (DG 0 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 4) d379 = true := rfl
private def d364_l4 : List DesubTree := d379 :: d364_l5
private theorem d364_l4_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 4 d364_l4 = true := checkDesubChildren_cons_of d379_ok d364_l5_ok
private def d380 : DesubTree := (DG 0 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 3) d380 = true := rfl
private def d364_l3 : List DesubTree := d380 :: d364_l4
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 3 d364_l3 = true := checkDesubChildren_cons_of d380_ok d364_l4_ok
private def d381 : DesubTree := (DG 0 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 2) d381 = true := rfl
private def d364_l2 : List DesubTree := d381 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 2 d364_l2 = true := checkDesubChildren_cons_of d381_ok d364_l3_ok
private def d382 : DesubTree := (DG 0 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 1) d382 = true := rfl
private def d364_l1 : List DesubTree := d382 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 1 d364_l1 = true := checkDesubChildren_cons_of d382_ok d364_l2_ok
private def d383 : DesubTree := (DG 0 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2555 ((A0.setP 0 7).setS 1 0) d383 = true := rfl
private def d364_l0 : List DesubTree := d383 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl st_2555 (A0.setP 0 7) 1 T 0 d364_l0 = true := checkDesubChildren_cons_of d383_ok d364_l1_ok
private def d364 : DesubTree := BS 1 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 7) d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def d363_l7 : List DesubTree := d364 :: d363_tl
private theorem d363_l7_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 7 d363_l7 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d384 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 6) d384 = true := rfl
private def d363_l6 : List DesubTree := d384 :: d363_l7
private theorem d363_l6_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 6 d363_l6 = true := checkDesubChildren_cons_of d384_ok d363_l7_ok
private def d385 : DesubTree := (DR 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 5) d385 = true := rfl
private def d363_l5 : List DesubTree := d385 :: d363_l6
private theorem d363_l5_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 5 d363_l5 = true := checkDesubChildren_cons_of d385_ok d363_l6_ok
private def d386 : DesubTree := (DR 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 4) d386 = true := rfl
private def d363_l4 : List DesubTree := d386 :: d363_l5
private theorem d363_l4_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 4 d363_l4 = true := checkDesubChildren_cons_of d386_ok d363_l5_ok
private def d387 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 3) d387 = true := rfl
private def d363_l3 : List DesubTree := d387 :: d363_l4
private theorem d363_l3_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 3 d363_l3 = true := checkDesubChildren_cons_of d387_ok d363_l4_ok
private def d388 : DesubTree := (DR 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 2) d388 = true := rfl
private def d363_l2 : List DesubTree := d388 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 2 d363_l2 = true := checkDesubChildren_cons_of d388_ok d363_l3_ok
private def d389 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 1) d389 = true := rfl
private def d363_l1 : List DesubTree := d389 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 1 d363_l1 = true := checkDesubChildren_cons_of d389_ok d363_l2_ok
private def d390 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2555 (A0.setP 0 0) d390 = true := rfl
private def d363_l0 : List DesubTree := d390 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS1Tbl st_2555 A0 0 F 0 d363_l0 = true := checkDesubChildren_cons_of d390_ok d363_l1_ok
private def d363 : DesubTree := BP 0 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2555 A0 d363 = true := checkDesubTree_branchP_of rfl d363_l0_ok
private theorem st_2555_ok : ∃ st mv, certSigmaS1Tbl.get 2555 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2555) (mv := MD d363) rfl (checkSigmaMove_desub_of rfl d363_ok)

private def st_2556 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d391_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d391_tl_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 7 d391_tl = true := rfl
private def d392_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 5 d392_tl = true := rfl
private def d393_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2736 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 4) 1 T 0 d393_tl = true := rfl
private def d393 : DesubTree := BS 1 d393_tl
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 4) d393 = true := checkDesubTree_branchS_of rfl d393_tl_ok
private def d392_l4 : List DesubTree := d393 :: d392_tl
private theorem d392_l4_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 4 d392_l4 = true := checkDesubChildren_cons_of d393_ok d392_tl_ok
private def d394 : DesubTree := (DG 2 1)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 3) d394 = true := rfl
private def d392_l3 : List DesubTree := d394 :: d392_l4
private theorem d392_l3_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 3 d392_l3 = true := checkDesubChildren_cons_of d394_ok d392_l4_ok
private def d395 : DesubTree := (DG 2 1)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 2) d395 = true := rfl
private def d392_l2 : List DesubTree := d395 :: d392_l3
private theorem d392_l2_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 2 d392_l2 = true := checkDesubChildren_cons_of d395_ok d392_l3_ok
private def d396 : DesubTree := (DG 2 1)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 1) d396 = true := rfl
private def d392_l1 : List DesubTree := d396 :: d392_l2
private theorem d392_l1_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 1 d392_l1 = true := checkDesubChildren_cons_of d396_ok d392_l2_ok
private def d397 : DesubTree := (DG 2 1)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2556 ((A0.setS 0 6).setP 1 0) d397 = true := rfl
private def d392_l0 : List DesubTree := d397 :: d392_l1
private theorem d392_l0_ok : checkDesubChildren certSigmaS1Tbl st_2556 (A0.setS 0 6) 1 F 0 d392_l0 = true := checkDesubChildren_cons_of d397_ok d392_l1_ok
private def d392 : DesubTree := BP 1 d392_l0
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 6) d392 = true := checkDesubTree_branchP_of rfl d392_l0_ok
private def d391_l6 : List DesubTree := d392 :: d391_tl
private theorem d391_l6_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 6 d391_l6 = true := checkDesubChildren_cons_of d392_ok d391_tl_ok
private def d398 : DesubTree := (DL 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 5) d398 = true := rfl
private def d391_l5 : List DesubTree := d398 :: d391_l6
private theorem d391_l5_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 5 d391_l5 = true := checkDesubChildren_cons_of d398_ok d391_l6_ok
private def d399 : DesubTree := (DL 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 4) d399 = true := rfl
private def d391_l4 : List DesubTree := d399 :: d391_l5
private theorem d391_l4_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 4 d391_l4 = true := checkDesubChildren_cons_of d399_ok d391_l5_ok
private def d400 : DesubTree := (DL 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 3) d400 = true := rfl
private def d391_l3 : List DesubTree := d400 :: d391_l4
private theorem d391_l3_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 3 d391_l3 = true := checkDesubChildren_cons_of d400_ok d391_l4_ok
private def d401 : DesubTree := (DL 0)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 2) d401 = true := rfl
private def d391_l2 : List DesubTree := d401 :: d391_l3
private theorem d391_l2_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 2 d391_l2 = true := checkDesubChildren_cons_of d401_ok d391_l3_ok
private def d402 : DesubTree := (DL 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 1) d402 = true := rfl
private def d391_l1 : List DesubTree := d402 :: d391_l2
private theorem d391_l1_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 1 d391_l1 = true := checkDesubChildren_cons_of d402_ok d391_l2_ok
private def d403 : DesubTree := (DL 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2556 (A0.setS 0 0) d403 = true := rfl
private def d391_l0 : List DesubTree := d403 :: d391_l1
private theorem d391_l0_ok : checkDesubChildren certSigmaS1Tbl st_2556 A0 0 T 0 d391_l0 = true := checkDesubChildren_cons_of d403_ok d391_l1_ok
private def d391 : DesubTree := BS 0 d391_l0
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2556 A0 d391 = true := checkDesubTree_branchS_of rfl d391_l0_ok
private theorem st_2556_ok : ∃ st mv, certSigmaS1Tbl.get 2556 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2556) (mv := MD d391) rfl (checkSigmaMove_desub_of rfl d391_ok)

private def st_2557 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 7)
private def d404_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d404_tl_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 7 d404_tl = true := rfl
private def d405_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d405_tl_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 5 d405_tl = true := rfl
private def d406_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 685 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d406_tl_ok : checkDesubChildren certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 4) 1 T 0 d406_tl = true := rfl
private def d406 : DesubTree := BS 1 d406_tl
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 4) d406 = true := checkDesubTree_branchS_of rfl d406_tl_ok
private def d405_l4 : List DesubTree := d406 :: d405_tl
private theorem d405_l4_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 4 d405_l4 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d407 : DesubTree := (DG 2 1)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 3) d407 = true := rfl
private def d405_l3 : List DesubTree := d407 :: d405_l4
private theorem d405_l3_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 3 d405_l3 = true := checkDesubChildren_cons_of d407_ok d405_l4_ok
private def d408 : DesubTree := (DG 2 1)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 2) d408 = true := rfl
private def d405_l2 : List DesubTree := d408 :: d405_l3
private theorem d405_l2_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 2 d405_l2 = true := checkDesubChildren_cons_of d408_ok d405_l3_ok
private def d409 : DesubTree := (DG 2 1)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 1) d409 = true := rfl
private def d405_l1 : List DesubTree := d409 :: d405_l2
private theorem d405_l1_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 1 d405_l1 = true := checkDesubChildren_cons_of d409_ok d405_l2_ok
private def d410 : DesubTree := (DG 2 1)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2557 ((A0.setS 0 6).setP 1 0) d410 = true := rfl
private def d405_l0 : List DesubTree := d410 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS1Tbl st_2557 (A0.setS 0 6) 1 F 0 d405_l0 = true := checkDesubChildren_cons_of d410_ok d405_l1_ok
private def d405 : DesubTree := BP 1 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 6) d405 = true := checkDesubTree_branchP_of rfl d405_l0_ok
private def d404_l6 : List DesubTree := d405 :: d404_tl
private theorem d404_l6_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 6 d404_l6 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 5) d411 = true := rfl
private def d404_l5 : List DesubTree := d411 :: d404_l6
private theorem d404_l5_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 5 d404_l5 = true := checkDesubChildren_cons_of d411_ok d404_l6_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 4) d412 = true := rfl
private def d404_l4 : List DesubTree := d412 :: d404_l5
private theorem d404_l4_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 4 d404_l4 = true := checkDesubChildren_cons_of d412_ok d404_l5_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 3) d413 = true := rfl
private def d404_l3 : List DesubTree := d413 :: d404_l4
private theorem d404_l3_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 3 d404_l3 = true := checkDesubChildren_cons_of d413_ok d404_l4_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 2) d414 = true := rfl
private def d404_l2 : List DesubTree := d414 :: d404_l3
private theorem d404_l2_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 2 d404_l2 = true := checkDesubChildren_cons_of d414_ok d404_l3_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 1) d415 = true := rfl
private def d404_l1 : List DesubTree := d415 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 1 d404_l1 = true := checkDesubChildren_cons_of d415_ok d404_l2_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2557 (A0.setS 0 0) d416 = true := rfl
private def d404_l0 : List DesubTree := d416 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS1Tbl st_2557 A0 0 T 0 d404_l0 = true := checkDesubChildren_cons_of d416_ok d404_l1_ok
private def d404 : DesubTree := BS 0 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2557 A0 d404 = true := checkDesubTree_branchS_of rfl d404_l0_ok
private theorem st_2557_ok : ∃ st mv, certSigmaS1Tbl.get 2557 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2557) (mv := MD d404) rfl (checkSigmaMove_desub_of rfl d404_ok)

private def st_2558 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d417_tl : List DesubTree := [(DR 0)]
private theorem d417_tl_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 8 d417_tl = true := rfl
private def d418_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 7 d418_tl = true := rfl
private def d419_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 630 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 6) 2 F 0 d419_tl = true := rfl
private def d419 : DesubTree := BP 2 d419_tl
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 6) d419 = true := checkDesubTree_branchP_of rfl d419_tl_ok
private def d418_l6 : List DesubTree := d419 :: d418_tl
private theorem d418_l6_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 6 d418_l6 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d420 : DesubTree := (DG 1 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 5) d420 = true := rfl
private def d418_l5 : List DesubTree := d420 :: d418_l6
private theorem d418_l5_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 5 d418_l5 = true := checkDesubChildren_cons_of d420_ok d418_l6_ok
private def d421 : DesubTree := (DG 1 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 4) d421 = true := rfl
private def d418_l4 : List DesubTree := d421 :: d418_l5
private theorem d418_l4_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 4 d418_l4 = true := checkDesubChildren_cons_of d421_ok d418_l5_ok
private def d422 : DesubTree := (DG 1 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 3) d422 = true := rfl
private def d418_l3 : List DesubTree := d422 :: d418_l4
private theorem d418_l3_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 3 d418_l3 = true := checkDesubChildren_cons_of d422_ok d418_l4_ok
private def d423 : DesubTree := (DG 1 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 2) d423 = true := rfl
private def d418_l2 : List DesubTree := d423 :: d418_l3
private theorem d418_l2_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 2 d418_l2 = true := checkDesubChildren_cons_of d423_ok d418_l3_ok
private def d424 : DesubTree := (DG 1 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 1) d424 = true := rfl
private def d418_l1 : List DesubTree := d424 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 1 d418_l1 = true := checkDesubChildren_cons_of d424_ok d418_l2_ok
private def d425 : DesubTree := (DG 1 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2558 ((A0.setP 0 7).setS 1 0) d425 = true := rfl
private def d418_l0 : List DesubTree := d425 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS1Tbl st_2558 (A0.setP 0 7) 1 T 0 d418_l0 = true := checkDesubChildren_cons_of d425_ok d418_l1_ok
private def d418 : DesubTree := BS 1 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 7) d418 = true := checkDesubTree_branchS_of rfl d418_l0_ok
private def d417_l7 : List DesubTree := d418 :: d417_tl
private theorem d417_l7_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 7 d417_l7 = true := checkDesubChildren_cons_of d418_ok d417_tl_ok
private def d426 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 6) d426 = true := rfl
private def d417_l6 : List DesubTree := d426 :: d417_l7
private theorem d417_l6_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 6 d417_l6 = true := checkDesubChildren_cons_of d426_ok d417_l7_ok
private def d427 : DesubTree := (DR 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 5) d427 = true := rfl
private def d417_l5 : List DesubTree := d427 :: d417_l6
private theorem d417_l5_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 5 d417_l5 = true := checkDesubChildren_cons_of d427_ok d417_l6_ok
private def d428 : DesubTree := (DR 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 4) d428 = true := rfl
private def d417_l4 : List DesubTree := d428 :: d417_l5
private theorem d417_l4_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 4 d417_l4 = true := checkDesubChildren_cons_of d428_ok d417_l5_ok
private def d429 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 3) d429 = true := rfl
private def d417_l3 : List DesubTree := d429 :: d417_l4
private theorem d417_l3_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 3 d417_l3 = true := checkDesubChildren_cons_of d429_ok d417_l4_ok
private def d430 : DesubTree := (DR 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 2) d430 = true := rfl
private def d417_l2 : List DesubTree := d430 :: d417_l3
private theorem d417_l2_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 2 d417_l2 = true := checkDesubChildren_cons_of d430_ok d417_l3_ok
private def d431 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 1) d431 = true := rfl
private def d417_l1 : List DesubTree := d431 :: d417_l2
private theorem d417_l1_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 1 d417_l1 = true := checkDesubChildren_cons_of d431_ok d417_l2_ok
private def d432 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2558 (A0.setP 0 0) d432 = true := rfl
private def d417_l0 : List DesubTree := d432 :: d417_l1
private theorem d417_l0_ok : checkDesubChildren certSigmaS1Tbl st_2558 A0 0 F 0 d417_l0 = true := checkDesubChildren_cons_of d432_ok d417_l1_ok
private def d417 : DesubTree := BP 0 d417_l0
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2558 A0 d417 = true := checkDesubTree_branchP_of rfl d417_l0_ok
private theorem st_2558_ok : ∃ st mv, certSigmaS1Tbl.get 2558 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2558) (mv := MD d417) rfl (checkSigmaMove_desub_of rfl d417_ok)

private def st_2559 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d433_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 691 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS1Tbl st_2559 A0 0 T 0 d433_tl = true := rfl
private def d433 : DesubTree := BS 0 d433_tl
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2559 A0 d433 = true := checkDesubTree_branchS_of rfl d433_tl_ok
private theorem st_2559_ok : ∃ st mv, certSigmaS1Tbl.get 2559 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2559) (mv := MD d433) rfl (checkSigmaMove_desub_of rfl d433_ok)

private def st_2560 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d434_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2737 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl st_2560 A0 0 T 0 d434_tl = true := rfl
private def d434 : DesubTree := BS 0 d434_tl
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2560 A0 d434 = true := checkDesubTree_branchS_of rfl d434_tl_ok
private theorem st_2560_ok : ∃ st mv, certSigmaS1Tbl.get 2560 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2560) (mv := MD d434) rfl (checkSigmaMove_desub_of rfl d434_ok)

private def st_2561 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d435_tl : List DesubTree := [(DR 0)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 8 d435_tl = true := rfl
private def d436_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d436_tl_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 7 d436_tl = true := rfl
private def d437_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2717 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d437_tl_ok : checkDesubChildren certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 6) 2 F 0 d437_tl = true := rfl
private def d437 : DesubTree := BP 2 d437_tl
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 6) d437 = true := checkDesubTree_branchP_of rfl d437_tl_ok
private def d436_l6 : List DesubTree := d437 :: d436_tl
private theorem d436_l6_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 6 d436_l6 = true := checkDesubChildren_cons_of d437_ok d436_tl_ok
private def d438 : DesubTree := (DG 1 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 5) d438 = true := rfl
private def d436_l5 : List DesubTree := d438 :: d436_l6
private theorem d436_l5_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 5 d436_l5 = true := checkDesubChildren_cons_of d438_ok d436_l6_ok
private def d439 : DesubTree := (DG 1 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 4) d439 = true := rfl
private def d436_l4 : List DesubTree := d439 :: d436_l5
private theorem d436_l4_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 4 d436_l4 = true := checkDesubChildren_cons_of d439_ok d436_l5_ok
private def d440 : DesubTree := (DG 1 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 3) d440 = true := rfl
private def d436_l3 : List DesubTree := d440 :: d436_l4
private theorem d436_l3_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 3 d436_l3 = true := checkDesubChildren_cons_of d440_ok d436_l4_ok
private def d441 : DesubTree := (DG 1 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 2) d441 = true := rfl
private def d436_l2 : List DesubTree := d441 :: d436_l3
private theorem d436_l2_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 2 d436_l2 = true := checkDesubChildren_cons_of d441_ok d436_l3_ok
private def d442 : DesubTree := (DG 1 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 1) d442 = true := rfl
private def d436_l1 : List DesubTree := d442 :: d436_l2
private theorem d436_l1_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 1 d436_l1 = true := checkDesubChildren_cons_of d442_ok d436_l2_ok
private def d443 : DesubTree := (DG 1 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2561 ((A0.setP 0 7).setS 1 0) d443 = true := rfl
private def d436_l0 : List DesubTree := d443 :: d436_l1
private theorem d436_l0_ok : checkDesubChildren certSigmaS1Tbl st_2561 (A0.setP 0 7) 1 T 0 d436_l0 = true := checkDesubChildren_cons_of d443_ok d436_l1_ok
private def d436 : DesubTree := BS 1 d436_l0
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 7) d436 = true := checkDesubTree_branchS_of rfl d436_l0_ok
private def d435_l7 : List DesubTree := d436 :: d435_tl
private theorem d435_l7_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 7 d435_l7 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d444 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 6) d444 = true := rfl
private def d435_l6 : List DesubTree := d444 :: d435_l7
private theorem d435_l6_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 6 d435_l6 = true := checkDesubChildren_cons_of d444_ok d435_l7_ok
private def d445 : DesubTree := (DR 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 5) d445 = true := rfl
private def d435_l5 : List DesubTree := d445 :: d435_l6
private theorem d435_l5_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 5 d435_l5 = true := checkDesubChildren_cons_of d445_ok d435_l6_ok
private def d446 : DesubTree := (DR 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 4) d446 = true := rfl
private def d435_l4 : List DesubTree := d446 :: d435_l5
private theorem d435_l4_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 4 d435_l4 = true := checkDesubChildren_cons_of d446_ok d435_l5_ok
private def d447 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 3) d447 = true := rfl
private def d435_l3 : List DesubTree := d447 :: d435_l4
private theorem d435_l3_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 3 d435_l3 = true := checkDesubChildren_cons_of d447_ok d435_l4_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 2) d448 = true := rfl
private def d435_l2 : List DesubTree := d448 :: d435_l3
private theorem d435_l2_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 2 d435_l2 = true := checkDesubChildren_cons_of d448_ok d435_l3_ok
private def d449 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 1) d449 = true := rfl
private def d435_l1 : List DesubTree := d449 :: d435_l2
private theorem d435_l1_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 1 d435_l1 = true := checkDesubChildren_cons_of d449_ok d435_l2_ok
private def d450 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2561 (A0.setP 0 0) d450 = true := rfl
private def d435_l0 : List DesubTree := d450 :: d435_l1
private theorem d435_l0_ok : checkDesubChildren certSigmaS1Tbl st_2561 A0 0 F 0 d435_l0 = true := checkDesubChildren_cons_of d450_ok d435_l1_ok
private def d435 : DesubTree := BP 0 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2561 A0 d435 = true := checkDesubTree_branchP_of rfl d435_l0_ok
private theorem st_2561_ok : ∃ st mv, certSigmaS1Tbl.get 2561 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2561) (mv := MD d435) rfl (checkSigmaMove_desub_of rfl d435_ok)

private def st_2562 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d451_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2738 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d451_tl_ok : checkDesubChildren certSigmaS1Tbl st_2562 A0 0 T 0 d451_tl = true := rfl
private def d451 : DesubTree := BS 0 d451_tl
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2562 A0 d451 = true := checkDesubTree_branchS_of rfl d451_tl_ok
private theorem st_2562_ok : ∃ st mv, certSigmaS1Tbl.get 2562 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2562) (mv := MD d451) rfl (checkSigmaMove_desub_of rfl d451_ok)

private def st_2563 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 7)
private def d452_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d452_tl_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 7 d452_tl = true := rfl
private def d453_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 5 d453_tl = true := rfl
private def d454_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d454_tl_ok : checkDesubChildren certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 4) 1 T 0 d454_tl = true := rfl
private def d454 : DesubTree := BS 1 d454_tl
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 4) d454 = true := checkDesubTree_branchS_of rfl d454_tl_ok
private def d453_l4 : List DesubTree := d454 :: d453_tl
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 4 d453_l4 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DG 2 1)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 3) d455 = true := rfl
private def d453_l3 : List DesubTree := d455 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 3 d453_l3 = true := checkDesubChildren_cons_of d455_ok d453_l4_ok
private def d456 : DesubTree := (DG 2 1)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 2) d456 = true := rfl
private def d453_l2 : List DesubTree := d456 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 2 d453_l2 = true := checkDesubChildren_cons_of d456_ok d453_l3_ok
private def d457 : DesubTree := (DG 2 1)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 1) d457 = true := rfl
private def d453_l1 : List DesubTree := d457 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 1 d453_l1 = true := checkDesubChildren_cons_of d457_ok d453_l2_ok
private def d458 : DesubTree := (DG 2 1)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2563 ((A0.setS 0 6).setP 1 0) d458 = true := rfl
private def d453_l0 : List DesubTree := d458 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl st_2563 (A0.setS 0 6) 1 F 0 d453_l0 = true := checkDesubChildren_cons_of d458_ok d453_l1_ok
private def d453 : DesubTree := BP 1 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 6) d453 = true := checkDesubTree_branchP_of rfl d453_l0_ok
private def d452_l6 : List DesubTree := d453 :: d452_tl
private theorem d452_l6_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 6 d452_l6 = true := checkDesubChildren_cons_of d453_ok d452_tl_ok
private def d459 : DesubTree := (DL 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 5) d459 = true := rfl
private def d452_l5 : List DesubTree := d459 :: d452_l6
private theorem d452_l5_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 5 d452_l5 = true := checkDesubChildren_cons_of d459_ok d452_l6_ok
private def d460 : DesubTree := (DL 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 4) d460 = true := rfl
private def d452_l4 : List DesubTree := d460 :: d452_l5
private theorem d452_l4_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 4 d452_l4 = true := checkDesubChildren_cons_of d460_ok d452_l5_ok
private def d461 : DesubTree := (DL 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 3) d461 = true := rfl
private def d452_l3 : List DesubTree := d461 :: d452_l4
private theorem d452_l3_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 3 d452_l3 = true := checkDesubChildren_cons_of d461_ok d452_l4_ok
private def d462 : DesubTree := (DL 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 2) d462 = true := rfl
private def d452_l2 : List DesubTree := d462 :: d452_l3
private theorem d452_l2_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 2 d452_l2 = true := checkDesubChildren_cons_of d462_ok d452_l3_ok
private def d463 : DesubTree := (DL 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 1) d463 = true := rfl
private def d452_l1 : List DesubTree := d463 :: d452_l2
private theorem d452_l1_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 1 d452_l1 = true := checkDesubChildren_cons_of d463_ok d452_l2_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2563 (A0.setS 0 0) d464 = true := rfl
private def d452_l0 : List DesubTree := d464 :: d452_l1
private theorem d452_l0_ok : checkDesubChildren certSigmaS1Tbl st_2563 A0 0 T 0 d452_l0 = true := checkDesubChildren_cons_of d464_ok d452_l1_ok
private def d452 : DesubTree := BS 0 d452_l0
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2563 A0 d452 = true := checkDesubTree_branchS_of rfl d452_l0_ok
private theorem st_2563_ok : ∃ st mv, certSigmaS1Tbl.get 2563 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2563) (mv := MD d452) rfl (checkSigmaMove_desub_of rfl d452_ok)

private def st_2564 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 3)
private def d465_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 678 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d465_tl_ok : checkDesubChildren certSigmaS1Tbl st_2564 A0 0 T 0 d465_tl = true := rfl
private def d465 : DesubTree := BS 0 d465_tl
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2564 A0 d465 = true := checkDesubTree_branchS_of rfl d465_tl_ok
private theorem st_2564_ok : ∃ st mv, certSigmaS1Tbl.get 2564 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2564) (mv := MD d465) rfl (checkSigmaMove_desub_of rfl d465_ok)

private def st_2565 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 3)
private def d466_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2726 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS1Tbl st_2565 A0 0 T 0 d466_tl = true := rfl
private def d466 : DesubTree := BS 0 d466_tl
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2565 A0 d466 = true := checkDesubTree_branchS_of rfl d466_tl_ok
private theorem st_2565_ok : ∃ st mv, certSigmaS1Tbl.get 2565 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2565) (mv := MD d466) rfl (checkSigmaMove_desub_of rfl d466_ok)

private def st_2566 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d467_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2724 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d467_tl_ok : checkDesubChildren certSigmaS1Tbl st_2566 A0 0 T 0 d467_tl = true := rfl
private def d467 : DesubTree := BS 0 d467_tl
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2566 A0 d467 = true := checkDesubTree_branchS_of rfl d467_tl_ok
private theorem st_2566_ok : ∃ st mv, certSigmaS1Tbl.get 2566 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2566) (mv := MD d467) rfl (checkSigmaMove_desub_of rfl d467_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2727 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2567 sl6 = true := rfl

private def st_2568 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d468_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1266 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl st_2568 A0 0 T 0 d468_tl = true := rfl
private def d468 : DesubTree := BS 0 d468_tl
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2568 A0 d468 = true := checkDesubTree_branchS_of rfl d468_tl_ok
private theorem st_2568_ok : ∃ st mv, certSigmaS1Tbl.get 2568 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2568) (mv := MD d468) rfl (checkSigmaMove_desub_of rfl d468_ok)

private def st_2569 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d469_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d469_tl_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 7 d469_tl = true := rfl
private def d470_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 5 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 986 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d471_tl_ok : checkDesubChildren certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 4) 1 T 0 d471_tl = true := rfl
private def d471 : DesubTree := BS 1 d471_tl
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 4) d471 = true := checkDesubTree_branchS_of rfl d471_tl_ok
private def d470_l4 : List DesubTree := d471 :: d470_tl
private theorem d470_l4_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 4 d470_l4 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d472 : DesubTree := (DG 2 1)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 3) d472 = true := rfl
private def d470_l3 : List DesubTree := d472 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 3 d470_l3 = true := checkDesubChildren_cons_of d472_ok d470_l4_ok
private def d473 : DesubTree := (DG 2 1)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 2) d473 = true := rfl
private def d470_l2 : List DesubTree := d473 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 2 d470_l2 = true := checkDesubChildren_cons_of d473_ok d470_l3_ok
private def d474 : DesubTree := (DG 2 1)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 1) d474 = true := rfl
private def d470_l1 : List DesubTree := d474 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 1 d470_l1 = true := checkDesubChildren_cons_of d474_ok d470_l2_ok
private def d475 : DesubTree := (DG 2 1)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2569 ((A0.setS 0 6).setP 1 0) d475 = true := rfl
private def d470_l0 : List DesubTree := d475 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS1Tbl st_2569 (A0.setS 0 6) 1 F 0 d470_l0 = true := checkDesubChildren_cons_of d475_ok d470_l1_ok
private def d470 : DesubTree := BP 1 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 6) d470 = true := checkDesubTree_branchP_of rfl d470_l0_ok
private def d469_l6 : List DesubTree := d470 :: d469_tl
private theorem d469_l6_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 6 d469_l6 = true := checkDesubChildren_cons_of d470_ok d469_tl_ok
private def d476 : DesubTree := (DL 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 5) d476 = true := rfl
private def d469_l5 : List DesubTree := d476 :: d469_l6
private theorem d469_l5_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 5 d469_l5 = true := checkDesubChildren_cons_of d476_ok d469_l6_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 4) d477 = true := rfl
private def d469_l4 : List DesubTree := d477 :: d469_l5
private theorem d469_l4_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 4 d469_l4 = true := checkDesubChildren_cons_of d477_ok d469_l5_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 3) d478 = true := rfl
private def d469_l3 : List DesubTree := d478 :: d469_l4
private theorem d469_l3_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 3 d469_l3 = true := checkDesubChildren_cons_of d478_ok d469_l4_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 2) d479 = true := rfl
private def d469_l2 : List DesubTree := d479 :: d469_l3
private theorem d469_l2_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 2 d469_l2 = true := checkDesubChildren_cons_of d479_ok d469_l3_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 1) d480 = true := rfl
private def d469_l1 : List DesubTree := d480 :: d469_l2
private theorem d469_l1_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 1 d469_l1 = true := checkDesubChildren_cons_of d480_ok d469_l2_ok
private def d481 : DesubTree := (DL 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2569 (A0.setS 0 0) d481 = true := rfl
private def d469_l0 : List DesubTree := d481 :: d469_l1
private theorem d469_l0_ok : checkDesubChildren certSigmaS1Tbl st_2569 A0 0 T 0 d469_l0 = true := checkDesubChildren_cons_of d481_ok d469_l1_ok
private def d469 : DesubTree := BS 0 d469_l0
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2569 A0 d469 = true := checkDesubTree_branchS_of rfl d469_l0_ok
private theorem st_2569_ok : ∃ st mv, certSigmaS1Tbl.get 2569 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2569) (mv := MD d469) rfl (checkSigmaMove_desub_of rfl d469_ok)

private def st_2570 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d482_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1179 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl st_2570 A0 0 T 0 d482_tl = true := rfl
private def d482 : DesubTree := BS 0 d482_tl
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2570 A0 d482 = true := checkDesubTree_branchS_of rfl d482_tl_ok
private theorem st_2570_ok : ∃ st mv, certSigmaS1Tbl.get 2570 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2570) (mv := MD d482) rfl (checkSigmaMove_desub_of rfl d482_ok)

private def st_2571 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d483_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2741 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS1Tbl st_2571 A0 0 T 0 d483_tl = true := rfl
private def d483 : DesubTree := BS 0 d483_tl
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2571 A0 d483 = true := checkDesubTree_branchS_of rfl d483_tl_ok
private theorem st_2571_ok : ∃ st mv, certSigmaS1Tbl.get 2571 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2571) (mv := MD d483) rfl (checkSigmaMove_desub_of rfl d483_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2744 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2729 0 0 0 0 [0,1,2])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2572 sl7 = true := rfl

private def st_2574 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d484_tl : List DesubTree := []
private theorem d484_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 9 d484_tl = true := rfl
private def d485_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 8) 2 T 1 d485_tl = true := rfl
private def d486_tl : List DesubTree := []
private theorem d486_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 9 d486_tl = true := rfl
private def d487_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 8) 0 T 1 d487_tl = true := rfl
private def d488_tl : List DesubTree := [(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) 2 F 4 d488_tl = true := rfl
private def d489 : DesubTree := (DG 1 1)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0).setP 2 3) d489 = true := rfl
private def d488_l3 : List DesubTree := d489 :: d488_tl
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) 2 F 3 d488_l3 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (DG 1 1)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0).setP 2 2) d490 = true := rfl
private def d488_l2 : List DesubTree := d490 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) 2 F 2 d488_l2 = true := checkDesubChildren_cons_of d490_ok d488_l3_ok
private def d491 : DesubTree := (DG 1 1)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0).setP 2 1) d491 = true := rfl
private def d488_l1 : List DesubTree := d491 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) 2 F 1 d488_l1 = true := checkDesubChildren_cons_of d491_ok d488_l2_ok
private def d492 : DesubTree := (DG 1 1)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0).setP 2 0) d492 = true := rfl
private def d488_l0 : List DesubTree := d492 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) 2 F 0 d488_l0 = true := checkDesubChildren_cons_of d492_ok d488_l1_ok
private def d488 : DesubTree := BP 2 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 8).setS 0 0) d488 = true := checkDesubTree_branchP_of rfl d488_l0_ok
private def d487_l0 : List DesubTree := d488 :: d487_tl
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 8) 0 T 0 d487_l0 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d487 : DesubTree := BS 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 8) d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def d486_l8 : List DesubTree := d487 :: d486_tl
private theorem d486_l8_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 8 d486_l8 = true := checkDesubChildren_cons_of d487_ok d486_tl_ok
private def d493 : DesubTree := (DG 5 1)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 7) d493 = true := rfl
private def d486_l7 : List DesubTree := d493 :: d486_l8
private theorem d486_l7_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 7 d486_l7 = true := checkDesubChildren_cons_of d493_ok d486_l8_ok
private def d494 : DesubTree := (DG 5 1)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 6) d494 = true := rfl
private def d486_l6 : List DesubTree := d494 :: d486_l7
private theorem d486_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 6 d486_l6 = true := checkDesubChildren_cons_of d494_ok d486_l7_ok
private def d495_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d495_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 5) 0 T 1 d495_tl = true := rfl
private def d496_tl : List DesubTree := [(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d496_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) 2 F 4 d496_tl = true := rfl
private def d497 : DesubTree := (DG 1 1)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0).setP 2 3) d497 = true := rfl
private def d496_l3 : List DesubTree := d497 :: d496_tl
private theorem d496_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) 2 F 3 d496_l3 = true := checkDesubChildren_cons_of d497_ok d496_tl_ok
private def d498 : DesubTree := (DG 1 1)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0).setP 2 2) d498 = true := rfl
private def d496_l2 : List DesubTree := d498 :: d496_l3
private theorem d496_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) 2 F 2 d496_l2 = true := checkDesubChildren_cons_of d498_ok d496_l3_ok
private def d499 : DesubTree := (DG 1 1)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0).setP 2 1) d499 = true := rfl
private def d496_l1 : List DesubTree := d499 :: d496_l2
private theorem d496_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) 2 F 1 d496_l1 = true := checkDesubChildren_cons_of d499_ok d496_l2_ok
private def d500 : DesubTree := (DG 1 1)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0).setP 2 0) d500 = true := rfl
private def d496_l0 : List DesubTree := d500 :: d496_l1
private theorem d496_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) 2 F 0 d496_l0 = true := checkDesubChildren_cons_of d500_ok d496_l1_ok
private def d496 : DesubTree := BP 2 d496_l0
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 8).setS 2 0).setP 3 5).setS 0 0) d496 = true := checkDesubTree_branchP_of rfl d496_l0_ok
private def d495_l0 : List DesubTree := d496 :: d495_tl
private theorem d495_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 5) 0 T 0 d495_l0 = true := checkDesubChildren_cons_of d496_ok d495_tl_ok
private def d495 : DesubTree := BS 0 d495_l0
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 5) d495 = true := checkDesubTree_branchS_of rfl d495_l0_ok
private def d486_l5 : List DesubTree := d495 :: d486_l6
private theorem d486_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 5 d486_l5 = true := checkDesubChildren_cons_of d495_ok d486_l6_ok
private def d501 : DesubTree := (DG 5 1)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 4) d501 = true := rfl
private def d486_l4 : List DesubTree := d501 :: d486_l5
private theorem d486_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 4 d486_l4 = true := checkDesubChildren_cons_of d501_ok d486_l5_ok
private def d502 : DesubTree := (DG 5 1)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 3) d502 = true := rfl
private def d486_l3 : List DesubTree := d502 :: d486_l4
private theorem d486_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 3 d486_l3 = true := checkDesubChildren_cons_of d502_ok d486_l4_ok
private def d503 : DesubTree := (DG 5 1)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 2) d503 = true := rfl
private def d486_l2 : List DesubTree := d503 :: d486_l3
private theorem d486_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 2 d486_l2 = true := checkDesubChildren_cons_of d503_ok d486_l3_ok
private def d504 : DesubTree := (DG 5 1)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 1) d504 = true := rfl
private def d486_l1 : List DesubTree := d504 :: d486_l2
private theorem d486_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 1 d486_l1 = true := checkDesubChildren_cons_of d504_ok d486_l2_ok
private def d505 : DesubTree := (DG 5 1)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 8).setS 2 0).setP 3 0) d505 = true := rfl
private def d486_l0 : List DesubTree := d505 :: d486_l1
private theorem d486_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) 3 F 0 d486_l0 = true := checkDesubChildren_cons_of d505_ok d486_l1_ok
private def d486 : DesubTree := BP 3 d486_l0
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 8).setS 2 0) d486 = true := checkDesubTree_branchP_of rfl d486_l0_ok
private def d485_l0 : List DesubTree := d486 :: d485_tl
private theorem d485_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 8) 2 T 0 d485_l0 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d485 : DesubTree := BS 2 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 8) d485 = true := checkDesubTree_branchS_of rfl d485_l0_ok
private def d484_l8 : List DesubTree := d485 :: d484_tl
private theorem d484_l8_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 8 d484_l8 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d506 : DesubTree := (DR 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 7) d506 = true := rfl
private def d484_l7 : List DesubTree := d506 :: d484_l8
private theorem d484_l7_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 7 d484_l7 = true := checkDesubChildren_cons_of d506_ok d484_l8_ok
private def d507 : DesubTree := (DR 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 6) d507 = true := rfl
private def d484_l6 : List DesubTree := d507 :: d484_l7
private theorem d484_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 6 d484_l6 = true := checkDesubChildren_cons_of d507_ok d484_l7_ok
private def d508_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 5) 2 T 1 d508_tl = true := rfl
private def d509_tl : List DesubTree := []
private theorem d509_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 9 d509_tl = true := rfl
private def d510_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d510_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 8) 0 T 1 d510_tl = true := rfl
private def d511_tl : List DesubTree := [(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d511_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) 2 F 4 d511_tl = true := rfl
private def d512 : DesubTree := (DG 1 1)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0).setP 2 3) d512 = true := rfl
private def d511_l3 : List DesubTree := d512 :: d511_tl
private theorem d511_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) 2 F 3 d511_l3 = true := checkDesubChildren_cons_of d512_ok d511_tl_ok
private def d513 : DesubTree := (DG 1 1)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0).setP 2 2) d513 = true := rfl
private def d511_l2 : List DesubTree := d513 :: d511_l3
private theorem d511_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) 2 F 2 d511_l2 = true := checkDesubChildren_cons_of d513_ok d511_l3_ok
private def d514 : DesubTree := (DG 1 1)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0).setP 2 1) d514 = true := rfl
private def d511_l1 : List DesubTree := d514 :: d511_l2
private theorem d511_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) 2 F 1 d511_l1 = true := checkDesubChildren_cons_of d514_ok d511_l2_ok
private def d515 : DesubTree := (DG 1 1)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0).setP 2 0) d515 = true := rfl
private def d511_l0 : List DesubTree := d515 :: d511_l1
private theorem d511_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) 2 F 0 d511_l0 = true := checkDesubChildren_cons_of d515_ok d511_l1_ok
private def d511 : DesubTree := BP 2 d511_l0
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 8).setS 0 0) d511 = true := checkDesubTree_branchP_of rfl d511_l0_ok
private def d510_l0 : List DesubTree := d511 :: d510_tl
private theorem d510_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 8) 0 T 0 d510_l0 = true := checkDesubChildren_cons_of d511_ok d510_tl_ok
private def d510 : DesubTree := BS 0 d510_l0
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 8) d510 = true := checkDesubTree_branchS_of rfl d510_l0_ok
private def d509_l8 : List DesubTree := d510 :: d509_tl
private theorem d509_l8_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 8 d509_l8 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d516 : DesubTree := (DG 5 1)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 7) d516 = true := rfl
private def d509_l7 : List DesubTree := d516 :: d509_l8
private theorem d509_l7_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 7 d509_l7 = true := checkDesubChildren_cons_of d516_ok d509_l8_ok
private def d517 : DesubTree := (DG 5 1)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 6) d517 = true := rfl
private def d509_l6 : List DesubTree := d517 :: d509_l7
private theorem d509_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 6 d509_l6 = true := checkDesubChildren_cons_of d517_ok d509_l7_ok
private def d518_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d518_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 5) 0 T 1 d518_tl = true := rfl
private def d519_tl : List DesubTree := [(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d519_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) 2 F 4 d519_tl = true := rfl
private def d520 : DesubTree := (DG 1 1)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0).setP 2 3) d520 = true := rfl
private def d519_l3 : List DesubTree := d520 :: d519_tl
private theorem d519_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) 2 F 3 d519_l3 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d521 : DesubTree := (DG 1 1)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0).setP 2 2) d521 = true := rfl
private def d519_l2 : List DesubTree := d521 :: d519_l3
private theorem d519_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) 2 F 2 d519_l2 = true := checkDesubChildren_cons_of d521_ok d519_l3_ok
private def d522 : DesubTree := (DG 1 1)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0).setP 2 1) d522 = true := rfl
private def d519_l1 : List DesubTree := d522 :: d519_l2
private theorem d519_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) 2 F 1 d519_l1 = true := checkDesubChildren_cons_of d522_ok d519_l2_ok
private def d523 : DesubTree := (DG 1 1)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2574 (((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0).setP 2 0) d523 = true := rfl
private def d519_l0 : List DesubTree := d523 :: d519_l1
private theorem d519_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) 2 F 0 d519_l0 = true := checkDesubChildren_cons_of d523_ok d519_l1_ok
private def d519 : DesubTree := BP 2 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 5).setS 2 0).setP 3 5).setS 0 0) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d518_l0 : List DesubTree := d519 :: d518_tl
private theorem d518_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 5) 0 T 0 d518_l0 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d518 : DesubTree := BS 0 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 5) d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private def d509_l5 : List DesubTree := d518 :: d509_l6
private theorem d509_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 5 d509_l5 = true := checkDesubChildren_cons_of d518_ok d509_l6_ok
private def d524 : DesubTree := (DG 5 1)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 4) d524 = true := rfl
private def d509_l4 : List DesubTree := d524 :: d509_l5
private theorem d509_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 4 d509_l4 = true := checkDesubChildren_cons_of d524_ok d509_l5_ok
private def d525 : DesubTree := (DG 5 1)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 3) d525 = true := rfl
private def d509_l3 : List DesubTree := d525 :: d509_l4
private theorem d509_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 3 d509_l3 = true := checkDesubChildren_cons_of d525_ok d509_l4_ok
private def d526 : DesubTree := (DG 5 1)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 2) d526 = true := rfl
private def d509_l2 : List DesubTree := d526 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 2 d509_l2 = true := checkDesubChildren_cons_of d526_ok d509_l3_ok
private def d527 : DesubTree := (DG 5 1)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 1) d527 = true := rfl
private def d509_l1 : List DesubTree := d527 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 1 d509_l1 = true := checkDesubChildren_cons_of d527_ok d509_l2_ok
private def d528 : DesubTree := (DG 5 1)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 5).setS 2 0).setP 3 0) d528 = true := rfl
private def d509_l0 : List DesubTree := d528 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) 3 F 0 d509_l0 = true := checkDesubChildren_cons_of d528_ok d509_l1_ok
private def d509 : DesubTree := BP 3 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 5).setS 2 0) d509 = true := checkDesubTree_branchP_of rfl d509_l0_ok
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 5) 2 T 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BS 2 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 5) d508 = true := checkDesubTree_branchS_of rfl d508_l0_ok
private def d484_l5 : List DesubTree := d508 :: d484_l6
private theorem d484_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 5 d484_l5 = true := checkDesubChildren_cons_of d508_ok d484_l6_ok
private def d529_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d529_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 7 d529_tl = true := rfl
private def d530_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d530_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 5 d530_tl = true := rfl
private def d531_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d531_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 7 d531_tl = true := rfl
private def d532_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DN (SW 609 0 2 3 1 [1,2,0,3,5,4,6,8,7])),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d532_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 6) 2 F 0 d532_tl = true := rfl
private def d532 : DesubTree := BP 2 d532_tl
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 6) d532 = true := checkDesubTree_branchP_of rfl d532_tl_ok
private def d531_l6 : List DesubTree := d532 :: d531_tl
private theorem d531_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 6 d531_l6 = true := checkDesubChildren_cons_of d532_ok d531_tl_ok
private def d533 : DesubTree := (DG 2 1)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 5) d533 = true := rfl
private def d531_l5 : List DesubTree := d533 :: d531_l6
private theorem d531_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 5 d531_l5 = true := checkDesubChildren_cons_of d533_ok d531_l6_ok
private def d534 : DesubTree := (DG 2 1)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 4) d534 = true := rfl
private def d531_l4 : List DesubTree := d534 :: d531_l5
private theorem d531_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 4 d531_l4 = true := checkDesubChildren_cons_of d534_ok d531_l5_ok
private def d535 : DesubTree := (DG 2 1)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 3) d535 = true := rfl
private def d531_l3 : List DesubTree := d535 :: d531_l4
private theorem d531_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 3 d531_l3 = true := checkDesubChildren_cons_of d535_ok d531_l4_ok
private def d536 : DesubTree := (DG 2 1)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 2) d536 = true := rfl
private def d531_l2 : List DesubTree := d536 :: d531_l3
private theorem d531_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 2 d531_l2 = true := checkDesubChildren_cons_of d536_ok d531_l3_ok
private def d537 : DesubTree := (DG 2 1)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 1) d537 = true := rfl
private def d531_l1 : List DesubTree := d537 :: d531_l2
private theorem d531_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 1 d531_l1 = true := checkDesubChildren_cons_of d537_ok d531_l2_ok
private def d538 : DesubTree := (DG 2 1)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 4).setS 2 6).setP 3 4).setS 0 0) d538 = true := rfl
private def d531_l0 : List DesubTree := d538 :: d531_l1
private theorem d531_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) 0 T 0 d531_l0 = true := checkDesubChildren_cons_of d538_ok d531_l1_ok
private def d531 : DesubTree := BS 0 d531_l0
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 4) d531 = true := checkDesubTree_branchS_of rfl d531_l0_ok
private def d530_l4 : List DesubTree := d531 :: d530_tl
private theorem d530_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 4 d530_l4 = true := checkDesubChildren_cons_of d531_ok d530_tl_ok
private def d539 : DesubTree := (DG 5 1)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 3) d539 = true := rfl
private def d530_l3 : List DesubTree := d539 :: d530_l4
private theorem d530_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 3 d530_l3 = true := checkDesubChildren_cons_of d539_ok d530_l4_ok
private def d540 : DesubTree := (DG 5 1)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 2) d540 = true := rfl
private def d530_l2 : List DesubTree := d540 :: d530_l3
private theorem d530_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 2 d530_l2 = true := checkDesubChildren_cons_of d540_ok d530_l3_ok
private def d541 : DesubTree := (DG 5 1)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 1) d541 = true := rfl
private def d530_l1 : List DesubTree := d541 :: d530_l2
private theorem d530_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 1 d530_l1 = true := checkDesubChildren_cons_of d541_ok d530_l2_ok
private def d542 : DesubTree := (DG 5 1)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 4).setS 2 6).setP 3 0) d542 = true := rfl
private def d530_l0 : List DesubTree := d542 :: d530_l1
private theorem d530_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) 3 F 0 d530_l0 = true := checkDesubChildren_cons_of d542_ok d530_l1_ok
private def d530 : DesubTree := BP 3 d530_l0
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 6) d530 = true := checkDesubTree_branchP_of rfl d530_l0_ok
private def d529_l6 : List DesubTree := d530 :: d529_tl
private theorem d529_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 6 d529_l6 = true := checkDesubChildren_cons_of d530_ok d529_tl_ok
private def d543 : DesubTree := (DG 1 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 5) d543 = true := rfl
private def d529_l5 : List DesubTree := d543 :: d529_l6
private theorem d529_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 5 d529_l5 = true := checkDesubChildren_cons_of d543_ok d529_l6_ok
private def d544 : DesubTree := (DG 1 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 4) d544 = true := rfl
private def d529_l4 : List DesubTree := d544 :: d529_l5
private theorem d529_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 4 d529_l4 = true := checkDesubChildren_cons_of d544_ok d529_l5_ok
private def d545 : DesubTree := (DG 1 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 3) d545 = true := rfl
private def d529_l3 : List DesubTree := d545 :: d529_l4
private theorem d529_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 3 d529_l3 = true := checkDesubChildren_cons_of d545_ok d529_l4_ok
private def d546 : DesubTree := (DG 1 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 2) d546 = true := rfl
private def d529_l2 : List DesubTree := d546 :: d529_l3
private theorem d529_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 2 d529_l2 = true := checkDesubChildren_cons_of d546_ok d529_l3_ok
private def d547 : DesubTree := (DG 1 0)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 1) d547 = true := rfl
private def d529_l1 : List DesubTree := d547 :: d529_l2
private theorem d529_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 1 d529_l1 = true := checkDesubChildren_cons_of d547_ok d529_l2_ok
private def d548 : DesubTree := (DG 1 0)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 4).setS 2 0) d548 = true := rfl
private def d529_l0 : List DesubTree := d548 :: d529_l1
private theorem d529_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 4) 2 T 0 d529_l0 = true := checkDesubChildren_cons_of d548_ok d529_l1_ok
private def d529 : DesubTree := BS 2 d529_l0
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 4) d529 = true := checkDesubTree_branchS_of rfl d529_l0_ok
private def d484_l4 : List DesubTree := d529 :: d484_l5
private theorem d484_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 4 d484_l4 = true := checkDesubChildren_cons_of d529_ok d484_l5_ok
private def d549_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d549_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 3) 2 T 2 d549_tl = true := rfl
private def d550_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d550_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) 3 F 4 d550_tl = true := rfl
private def d551 : DesubTree := (BS 0 [(DG 2 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 3).setS 2 1).setP 3 3) d551 = true := rfl
private def d550_l3 : List DesubTree := d551 :: d550_tl
private theorem d550_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) 3 F 3 d550_l3 = true := checkDesubChildren_cons_of d551_ok d550_tl_ok
private def d552 : DesubTree := (DG 5 1)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 3).setS 2 1).setP 3 2) d552 = true := rfl
private def d550_l2 : List DesubTree := d552 :: d550_l3
private theorem d550_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) 3 F 2 d550_l2 = true := checkDesubChildren_cons_of d552_ok d550_l3_ok
private def d553 : DesubTree := (DG 5 1)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 3).setS 2 1).setP 3 1) d553 = true := rfl
private def d550_l1 : List DesubTree := d553 :: d550_l2
private theorem d550_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) 3 F 1 d550_l1 = true := checkDesubChildren_cons_of d553_ok d550_l2_ok
private def d554 : DesubTree := (DG 5 1)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 3).setS 2 1).setP 3 0) d554 = true := rfl
private def d550_l0 : List DesubTree := d554 :: d550_l1
private theorem d550_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) 3 F 0 d550_l0 = true := checkDesubChildren_cons_of d554_ok d550_l1_ok
private def d550 : DesubTree := BP 3 d550_l0
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 1) d550 = true := checkDesubTree_branchP_of rfl d550_l0_ok
private def d549_l1 : List DesubTree := d550 :: d549_tl
private theorem d549_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 3) 2 T 1 d549_l1 = true := checkDesubChildren_cons_of d550_ok d549_tl_ok
private def d555 : DesubTree := (DG 1 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 3).setS 2 0) d555 = true := rfl
private def d549_l0 : List DesubTree := d555 :: d549_l1
private theorem d549_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 3) 2 T 0 d549_l0 = true := checkDesubChildren_cons_of d555_ok d549_l1_ok
private def d549 : DesubTree := BS 2 d549_l0
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 3) d549 = true := checkDesubTree_branchS_of rfl d549_l0_ok
private def d484_l3 : List DesubTree := d549 :: d484_l4
private theorem d484_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 3 d484_l3 = true := checkDesubChildren_cons_of d549_ok d484_l4_ok
private def d556_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d556_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 8 d556_tl = true := rfl
private def d557_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d557_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 7) 3 F 3 d557_tl = true := rfl
private def d558_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 5 d558_tl = true := rfl
private def d559 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 7).setP 3 2).setS 0 4) d559 = true := rfl
private def d558_l4 : List DesubTree := d559 :: d558_tl
private theorem d558_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 4 d558_l4 = true := checkDesubChildren_cons_of d559_ok d558_tl_ok
private def d560 : DesubTree := (DG 2 1)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 7).setP 3 2).setS 0 3) d560 = true := rfl
private def d558_l3 : List DesubTree := d560 :: d558_l4
private theorem d558_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 3 d558_l3 = true := checkDesubChildren_cons_of d560_ok d558_l4_ok
private def d561 : DesubTree := (DG 2 1)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 7).setP 3 2).setS 0 2) d561 = true := rfl
private def d558_l2 : List DesubTree := d561 :: d558_l3
private theorem d558_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 2 d558_l2 = true := checkDesubChildren_cons_of d561_ok d558_l3_ok
private def d562 : DesubTree := (DG 2 1)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 7).setP 3 2).setS 0 1) d562 = true := rfl
private def d558_l1 : List DesubTree := d562 :: d558_l2
private theorem d558_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 1 d558_l1 = true := checkDesubChildren_cons_of d562_ok d558_l2_ok
private def d563 : DesubTree := (DG 2 1)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 7).setP 3 2).setS 0 0) d563 = true := rfl
private def d558_l0 : List DesubTree := d563 :: d558_l1
private theorem d558_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) 0 T 0 d558_l0 = true := checkDesubChildren_cons_of d563_ok d558_l1_ok
private def d558 : DesubTree := BS 0 d558_l0
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 2) d558 = true := checkDesubTree_branchS_of rfl d558_l0_ok
private def d557_l2 : List DesubTree := d558 :: d557_tl
private theorem d557_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 7) 3 F 2 d557_l2 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d564 : DesubTree := (DG 5 1)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 1) d564 = true := rfl
private def d557_l1 : List DesubTree := d564 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 7) 3 F 1 d557_l1 = true := checkDesubChildren_cons_of d564_ok d557_l2_ok
private def d565 : DesubTree := (DG 5 1)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 7).setP 3 0) d565 = true := rfl
private def d557_l0 : List DesubTree := d565 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 7) 3 F 0 d557_l0 = true := checkDesubChildren_cons_of d565_ok d557_l1_ok
private def d557 : DesubTree := BP 3 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 7) d557 = true := checkDesubTree_branchP_of rfl d557_l0_ok
private def d556_l7 : List DesubTree := d557 :: d556_tl
private theorem d556_l7_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 7 d556_l7 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d566 : DesubTree := (DG 1 0)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 6) d566 = true := rfl
private def d556_l6 : List DesubTree := d566 :: d556_l7
private theorem d556_l6_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 6 d556_l6 = true := checkDesubChildren_cons_of d566_ok d556_l7_ok
private def d567 : DesubTree := (DG 1 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 5) d567 = true := rfl
private def d556_l5 : List DesubTree := d567 :: d556_l6
private theorem d556_l5_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 5 d556_l5 = true := checkDesubChildren_cons_of d567_ok d556_l6_ok
private def d568_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 4) 3 F 3 d568_tl = true := rfl
private def d569_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 5 d569_tl = true := rfl
private def d570 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 4).setP 3 2).setS 0 4) d570 = true := rfl
private def d569_l4 : List DesubTree := d570 :: d569_tl
private theorem d569_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 4 d569_l4 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DG 2 1)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 4).setP 3 2).setS 0 3) d571 = true := rfl
private def d569_l3 : List DesubTree := d571 :: d569_l4
private theorem d569_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 3 d569_l3 = true := checkDesubChildren_cons_of d571_ok d569_l4_ok
private def d572 : DesubTree := (DG 2 1)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 4).setP 3 2).setS 0 2) d572 = true := rfl
private def d569_l2 : List DesubTree := d572 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 2 d569_l2 = true := checkDesubChildren_cons_of d572_ok d569_l3_ok
private def d573 : DesubTree := (DG 2 1)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 4).setP 3 2).setS 0 1) d573 = true := rfl
private def d569_l1 : List DesubTree := d573 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 1 d569_l1 = true := checkDesubChildren_cons_of d573_ok d569_l2_ok
private def d574 : DesubTree := (DG 2 1)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2574 ((((A0.setP 0 2).setS 2 4).setP 3 2).setS 0 0) d574 = true := rfl
private def d569_l0 : List DesubTree := d574 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) 0 T 0 d569_l0 = true := checkDesubChildren_cons_of d574_ok d569_l1_ok
private def d569 : DesubTree := BS 0 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 2) d569 = true := checkDesubTree_branchS_of rfl d569_l0_ok
private def d568_l2 : List DesubTree := d569 :: d568_tl
private theorem d568_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 4) 3 F 2 d568_l2 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d575 : DesubTree := (DG 5 1)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 1) d575 = true := rfl
private def d568_l1 : List DesubTree := d575 :: d568_l2
private theorem d568_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 4) 3 F 1 d568_l1 = true := checkDesubChildren_cons_of d575_ok d568_l2_ok
private def d576 : DesubTree := (DG 5 1)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2574 (((A0.setP 0 2).setS 2 4).setP 3 0) d576 = true := rfl
private def d568_l0 : List DesubTree := d576 :: d568_l1
private theorem d568_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 4) 3 F 0 d568_l0 = true := checkDesubChildren_cons_of d576_ok d568_l1_ok
private def d568 : DesubTree := BP 3 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 4) d568 = true := checkDesubTree_branchP_of rfl d568_l0_ok
private def d556_l4 : List DesubTree := d568 :: d556_l5
private theorem d556_l4_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 4 d556_l4 = true := checkDesubChildren_cons_of d568_ok d556_l5_ok
private def d577 : DesubTree := (DG 1 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 3) d577 = true := rfl
private def d556_l3 : List DesubTree := d577 :: d556_l4
private theorem d556_l3_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 3 d556_l3 = true := checkDesubChildren_cons_of d577_ok d556_l4_ok
private def d578 : DesubTree := (DG 1 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 2) d578 = true := rfl
private def d556_l2 : List DesubTree := d578 :: d556_l3
private theorem d556_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 2 d556_l2 = true := checkDesubChildren_cons_of d578_ok d556_l3_ok
private def d579 : DesubTree := (DG 1 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 1) d579 = true := rfl
private def d556_l1 : List DesubTree := d579 :: d556_l2
private theorem d556_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 1 d556_l1 = true := checkDesubChildren_cons_of d579_ok d556_l2_ok
private def d580 : DesubTree := (DG 1 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2574 ((A0.setP 0 2).setS 2 0) d580 = true := rfl
private def d556_l0 : List DesubTree := d580 :: d556_l1
private theorem d556_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 (A0.setP 0 2) 2 T 0 d556_l0 = true := checkDesubChildren_cons_of d580_ok d556_l1_ok
private def d556 : DesubTree := BS 2 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 2) d556 = true := checkDesubTree_branchS_of rfl d556_l0_ok
private def d484_l2 : List DesubTree := d556 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 2 d484_l2 = true := checkDesubChildren_cons_of d556_ok d484_l3_ok
private def d581 : DesubTree := (DR 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 1) d581 = true := rfl
private def d484_l1 : List DesubTree := d581 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 1 d484_l1 = true := checkDesubChildren_cons_of d581_ok d484_l2_ok
private def d582 : DesubTree := (DR 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2574 (A0.setP 0 0) d582 = true := rfl
private def d484_l0 : List DesubTree := d582 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS1Tbl st_2574 A0 0 F 0 d484_l0 = true := checkDesubChildren_cons_of d582_ok d484_l1_ok
private def d484 : DesubTree := BP 0 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2574 A0 d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private theorem st_2574_ok : ∃ st mv, certSigmaS1Tbl.get 2574 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2574) (mv := MD d484) rfl (checkSigmaMove_desub_of rfl d484_ok)

private def st_2575 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d583_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 6 d583_tl = true := rfl
private def d584 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 5) d584 = true := rfl
private def d583_l5 : List DesubTree := d584 :: d583_tl
private theorem d583_l5_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 5 d583_l5 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d585_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 7 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2712 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 6) 2 F 0 d586_tl = true := rfl
private def d586 : DesubTree := BP 2 d586_tl
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 6) d586 = true := checkDesubTree_branchP_of rfl d586_tl_ok
private def d585_l6 : List DesubTree := d586 :: d585_tl
private theorem d585_l6_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 6 d585_l6 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d587 : DesubTree := (DG 1 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 5) d587 = true := rfl
private def d585_l5 : List DesubTree := d587 :: d585_l6
private theorem d585_l5_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 5 d585_l5 = true := checkDesubChildren_cons_of d587_ok d585_l6_ok
private def d588 : DesubTree := (DG 1 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 4) d588 = true := rfl
private def d585_l4 : List DesubTree := d588 :: d585_l5
private theorem d585_l4_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 4 d585_l4 = true := checkDesubChildren_cons_of d588_ok d585_l5_ok
private def d589 : DesubTree := (DG 1 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 3) d589 = true := rfl
private def d585_l3 : List DesubTree := d589 :: d585_l4
private theorem d585_l3_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 3 d585_l3 = true := checkDesubChildren_cons_of d589_ok d585_l4_ok
private def d590 : DesubTree := (DG 1 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 2) d590 = true := rfl
private def d585_l2 : List DesubTree := d590 :: d585_l3
private theorem d585_l2_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 2 d585_l2 = true := checkDesubChildren_cons_of d590_ok d585_l3_ok
private def d591 : DesubTree := (DG 1 0)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 1) d591 = true := rfl
private def d585_l1 : List DesubTree := d591 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 1 d585_l1 = true := checkDesubChildren_cons_of d591_ok d585_l2_ok
private def d592 : DesubTree := (DG 1 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 4).setS 1 0) d592 = true := rfl
private def d585_l0 : List DesubTree := d592 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 4) 1 T 0 d585_l0 = true := checkDesubChildren_cons_of d592_ok d585_l1_ok
private def d585 : DesubTree := BS 1 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 4) d585 = true := checkDesubTree_branchS_of rfl d585_l0_ok
private def d583_l4 : List DesubTree := d585 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 4 d583_l4 = true := checkDesubChildren_cons_of d585_ok d583_l5_ok
private def d593 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 3) d593 = true := rfl
private def d583_l3 : List DesubTree := d593 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 3 d583_l3 = true := checkDesubChildren_cons_of d593_ok d583_l4_ok
private def d594_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d594_tl_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 5 d594_tl = true := rfl
private def d595 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 2).setS 1 4) d595 = true := rfl
private def d594_l4 : List DesubTree := d595 :: d594_tl
private theorem d594_l4_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 4 d594_l4 = true := checkDesubChildren_cons_of d595_ok d594_tl_ok
private def d596 : DesubTree := (DG 1 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 2).setS 1 3) d596 = true := rfl
private def d594_l3 : List DesubTree := d596 :: d594_l4
private theorem d594_l3_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 3 d594_l3 = true := checkDesubChildren_cons_of d596_ok d594_l4_ok
private def d597 : DesubTree := (DG 1 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 2).setS 1 2) d597 = true := rfl
private def d594_l2 : List DesubTree := d597 :: d594_l3
private theorem d594_l2_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 2 d594_l2 = true := checkDesubChildren_cons_of d597_ok d594_l3_ok
private def d598 : DesubTree := (DG 1 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 2).setS 1 1) d598 = true := rfl
private def d594_l1 : List DesubTree := d598 :: d594_l2
private theorem d594_l1_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 1 d594_l1 = true := checkDesubChildren_cons_of d598_ok d594_l2_ok
private def d599 : DesubTree := (DG 1 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2575 ((A0.setP 0 2).setS 1 0) d599 = true := rfl
private def d594_l0 : List DesubTree := d599 :: d594_l1
private theorem d594_l0_ok : checkDesubChildren certSigmaS1Tbl st_2575 (A0.setP 0 2) 1 T 0 d594_l0 = true := checkDesubChildren_cons_of d599_ok d594_l1_ok
private def d594 : DesubTree := BS 1 d594_l0
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 2) d594 = true := checkDesubTree_branchS_of rfl d594_l0_ok
private def d583_l2 : List DesubTree := d594 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 2 d583_l2 = true := checkDesubChildren_cons_of d594_ok d583_l3_ok
private def d600 : DesubTree := (DR 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 1) d600 = true := rfl
private def d583_l1 : List DesubTree := d600 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 1 d583_l1 = true := checkDesubChildren_cons_of d600_ok d583_l2_ok
private def d601 : DesubTree := (DR 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2575 (A0.setP 0 0) d601 = true := rfl
private def d583_l0 : List DesubTree := d601 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS1Tbl st_2575 A0 0 F 0 d583_l0 = true := checkDesubChildren_cons_of d601_ok d583_l1_ok
private def d583 : DesubTree := BP 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2575 A0 d583 = true := checkDesubTree_branchP_of rfl d583_l0_ok
private theorem st_2575_ok : ∃ st mv, certSigmaS1Tbl.get 2575 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2575) (mv := MD d583) rfl (checkSigmaMove_desub_of rfl d583_ok)

private def st_2576 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d602_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d602_tl_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 6 d602_tl = true := rfl
private def d603 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 5) d603 = true := rfl
private def d602_l5 : List DesubTree := d603 :: d602_tl
private theorem d602_l5_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 5 d602_l5 = true := checkDesubChildren_cons_of d603_ok d602_tl_ok
private def d604_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 7 d604_tl = true := rfl
private def d605_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 634 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d605_tl_ok : checkDesubChildren certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 6) 2 F 0 d605_tl = true := rfl
private def d605 : DesubTree := BP 2 d605_tl
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 6) d605 = true := checkDesubTree_branchP_of rfl d605_tl_ok
private def d604_l6 : List DesubTree := d605 :: d604_tl
private theorem d604_l6_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 6 d604_l6 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d606 : DesubTree := (DG 1 0)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 5) d606 = true := rfl
private def d604_l5 : List DesubTree := d606 :: d604_l6
private theorem d604_l5_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 5 d604_l5 = true := checkDesubChildren_cons_of d606_ok d604_l6_ok
private def d607 : DesubTree := (DG 1 0)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 4) d607 = true := rfl
private def d604_l4 : List DesubTree := d607 :: d604_l5
private theorem d604_l4_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 4 d604_l4 = true := checkDesubChildren_cons_of d607_ok d604_l5_ok
private def d608 : DesubTree := (DG 1 0)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 3) d608 = true := rfl
private def d604_l3 : List DesubTree := d608 :: d604_l4
private theorem d604_l3_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 3 d604_l3 = true := checkDesubChildren_cons_of d608_ok d604_l4_ok
private def d609 : DesubTree := (DG 1 0)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 2) d609 = true := rfl
private def d604_l2 : List DesubTree := d609 :: d604_l3
private theorem d604_l2_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 2 d604_l2 = true := checkDesubChildren_cons_of d609_ok d604_l3_ok
private def d610 : DesubTree := (DG 1 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 1) d610 = true := rfl
private def d604_l1 : List DesubTree := d610 :: d604_l2
private theorem d604_l1_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 1 d604_l1 = true := checkDesubChildren_cons_of d610_ok d604_l2_ok
private def d611 : DesubTree := (DG 1 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 4).setS 1 0) d611 = true := rfl
private def d604_l0 : List DesubTree := d611 :: d604_l1
private theorem d604_l0_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 4) 1 T 0 d604_l0 = true := checkDesubChildren_cons_of d611_ok d604_l1_ok
private def d604 : DesubTree := BS 1 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 4) d604 = true := checkDesubTree_branchS_of rfl d604_l0_ok
private def d602_l4 : List DesubTree := d604 :: d602_l5
private theorem d602_l4_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 4 d602_l4 = true := checkDesubChildren_cons_of d604_ok d602_l5_ok
private def d612 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 3) d612 = true := rfl
private def d602_l3 : List DesubTree := d612 :: d602_l4
private theorem d602_l3_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 3 d602_l3 = true := checkDesubChildren_cons_of d612_ok d602_l4_ok
private def d613_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d613_tl_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 5 d613_tl = true := rfl
private def d614 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 2).setS 1 4) d614 = true := rfl
private def d613_l4 : List DesubTree := d614 :: d613_tl
private theorem d613_l4_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 4 d613_l4 = true := checkDesubChildren_cons_of d614_ok d613_tl_ok
private def d615 : DesubTree := (DG 1 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 2).setS 1 3) d615 = true := rfl
private def d613_l3 : List DesubTree := d615 :: d613_l4
private theorem d613_l3_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 3 d613_l3 = true := checkDesubChildren_cons_of d615_ok d613_l4_ok
private def d616 : DesubTree := (DG 1 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 2).setS 1 2) d616 = true := rfl
private def d613_l2 : List DesubTree := d616 :: d613_l3
private theorem d613_l2_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 2 d613_l2 = true := checkDesubChildren_cons_of d616_ok d613_l3_ok
private def d617 : DesubTree := (DG 1 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 2).setS 1 1) d617 = true := rfl
private def d613_l1 : List DesubTree := d617 :: d613_l2
private theorem d613_l1_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 1 d613_l1 = true := checkDesubChildren_cons_of d617_ok d613_l2_ok
private def d618 : DesubTree := (DG 1 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2576 ((A0.setP 0 2).setS 1 0) d618 = true := rfl
private def d613_l0 : List DesubTree := d618 :: d613_l1
private theorem d613_l0_ok : checkDesubChildren certSigmaS1Tbl st_2576 (A0.setP 0 2) 1 T 0 d613_l0 = true := checkDesubChildren_cons_of d618_ok d613_l1_ok
private def d613 : DesubTree := BS 1 d613_l0
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 2) d613 = true := checkDesubTree_branchS_of rfl d613_l0_ok
private def d602_l2 : List DesubTree := d613 :: d602_l3
private theorem d602_l2_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 2 d602_l2 = true := checkDesubChildren_cons_of d613_ok d602_l3_ok
private def d619 : DesubTree := (DR 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 1) d619 = true := rfl
private def d602_l1 : List DesubTree := d619 :: d602_l2
private theorem d602_l1_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 1 d602_l1 = true := checkDesubChildren_cons_of d619_ok d602_l2_ok
private def d620 : DesubTree := (DR 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2576 (A0.setP 0 0) d620 = true := rfl
private def d602_l0 : List DesubTree := d620 :: d602_l1
private theorem d602_l0_ok : checkDesubChildren certSigmaS1Tbl st_2576 A0 0 F 0 d602_l0 = true := checkDesubChildren_cons_of d620_ok d602_l1_ok
private def d602 : DesubTree := BP 0 d602_l0
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2576 A0 d602 = true := checkDesubTree_branchP_of rfl d602_l0_ok
private theorem st_2576_ok : ∃ st mv, certSigmaS1Tbl.get 2576 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2576) (mv := MD d602) rfl (checkSigmaMove_desub_of rfl d602_ok)

private def st_2577 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d621_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d621_tl_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 7 d621_tl = true := rfl
private def d622_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 5 d622_tl = true := rfl
private def d623_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 670 1 2 0 0 [1,3,4,2,5,7,8,6,0])),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d623_tl_ok : checkDesubChildren certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 4) 2 T 0 d623_tl = true := rfl
private def d623 : DesubTree := BS 2 d623_tl
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 4) d623 = true := checkDesubTree_branchS_of rfl d623_tl_ok
private def d622_l4 : List DesubTree := d623 :: d622_tl
private theorem d622_l4_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 4 d622_l4 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (DR 1)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 3) d624 = true := rfl
private def d622_l3 : List DesubTree := d624 :: d622_l4
private theorem d622_l3_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 3 d622_l3 = true := checkDesubChildren_cons_of d624_ok d622_l4_ok
private def d625 : DesubTree := (DR 1)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 2) d625 = true := rfl
private def d622_l2 : List DesubTree := d625 :: d622_l3
private theorem d622_l2_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 2 d622_l2 = true := checkDesubChildren_cons_of d625_ok d622_l3_ok
private def d626 : DesubTree := (DR 1)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 1) d626 = true := rfl
private def d622_l1 : List DesubTree := d626 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 1 d622_l1 = true := checkDesubChildren_cons_of d626_ok d622_l2_ok
private def d627 : DesubTree := (DR 1)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2577 ((A0.setS 0 6).setP 1 0) d627 = true := rfl
private def d622_l0 : List DesubTree := d627 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS1Tbl st_2577 (A0.setS 0 6) 1 F 0 d622_l0 = true := checkDesubChildren_cons_of d627_ok d622_l1_ok
private def d622 : DesubTree := BP 1 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 6) d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private def d621_l6 : List DesubTree := d622 :: d621_tl
private theorem d621_l6_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 6 d621_l6 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d628 : DesubTree := (DL 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 5) d628 = true := rfl
private def d621_l5 : List DesubTree := d628 :: d621_l6
private theorem d621_l5_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 5 d621_l5 = true := checkDesubChildren_cons_of d628_ok d621_l6_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 4) d629 = true := rfl
private def d621_l4 : List DesubTree := d629 :: d621_l5
private theorem d621_l4_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 4 d621_l4 = true := checkDesubChildren_cons_of d629_ok d621_l5_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 3) d630 = true := rfl
private def d621_l3 : List DesubTree := d630 :: d621_l4
private theorem d621_l3_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 3 d621_l3 = true := checkDesubChildren_cons_of d630_ok d621_l4_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 2) d631 = true := rfl
private def d621_l2 : List DesubTree := d631 :: d621_l3
private theorem d621_l2_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 2 d621_l2 = true := checkDesubChildren_cons_of d631_ok d621_l3_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 1) d632 = true := rfl
private def d621_l1 : List DesubTree := d632 :: d621_l2
private theorem d621_l1_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 1 d621_l1 = true := checkDesubChildren_cons_of d632_ok d621_l2_ok
private def d633 : DesubTree := (DL 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2577 (A0.setS 0 0) d633 = true := rfl
private def d621_l0 : List DesubTree := d633 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS1Tbl st_2577 A0 0 T 0 d621_l0 = true := checkDesubChildren_cons_of d633_ok d621_l1_ok
private def d621 : DesubTree := BS 0 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2577 A0 d621 = true := checkDesubTree_branchS_of rfl d621_l0_ok
private theorem st_2577_ok : ∃ st mv, certSigmaS1Tbl.get 2577 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2577) (mv := MD d621) rfl (checkSigmaMove_desub_of rfl d621_ok)

private def st_2578 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d634_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d634_tl_ok : checkDesubChildren certSigmaS1Tbl st_2578 A0 0 T 0 d634_tl = true := rfl
private def d634 : DesubTree := BS 0 d634_tl
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2578 A0 d634 = true := checkDesubTree_branchS_of rfl d634_tl_ok
private theorem st_2578_ok : ∃ st mv, certSigmaS1Tbl.get 2578 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2578) (mv := MD d634) rfl (checkSigmaMove_desub_of rfl d634_ok)

private def st_2579 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d635_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d635_tl_ok : checkDesubChildren certSigmaS1Tbl st_2579 A0 0 T 0 d635_tl = true := rfl
private def d635 : DesubTree := BS 0 d635_tl
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2579 A0 d635 = true := checkDesubTree_branchS_of rfl d635_tl_ok
private theorem st_2579_ok : ∃ st mv, certSigmaS1Tbl.get 2579 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2579) (mv := MD d635) rfl (checkSigmaMove_desub_of rfl d635_ok)

private def st_2580 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d636_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 2),(DR 2),(DR 2),(DR 2),(BS 1 [(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(DL 2),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1262 1 0 0 0 [2,3,5,6,4,0,1])),(DR 0)]),(DL 2),(DL 2),(DL 2),(DL 2)]),(DR 2),(DR 2),(DR 2),(DR 2)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d636_tl_ok : checkDesubChildren certSigmaS1Tbl st_2580 A0 0 T 0 d636_tl = true := rfl
private def d636 : DesubTree := BS 0 d636_tl
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2580 A0 d636 = true := checkDesubTree_branchS_of rfl d636_tl_ok
private theorem st_2580_ok : ∃ st mv, certSigmaS1Tbl.get 2580 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2580) (mv := MD d636) rfl (checkSigmaMove_desub_of rfl d636_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1281 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2734 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 2581 sl8 = true := rfl

private def st_2583 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d637_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d637_tl_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 7 d637_tl = true := rfl
private def d638_tl : List DesubTree := [(DR 1),(DR 1),(DR 1),(DR 1)]
private theorem d638_tl_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 5 d638_tl = true := rfl
private def d639_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 2 [(DR 5),(DR 5),(DR 5),(DR 5),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(DL 1),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 970 1 2 0 0 [1,3,4,2,5,7,8,6,0])),(DR 0)]),(DL 1),(DL 1),(DL 1),(DL 1)]),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d639_tl_ok : checkDesubChildren certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 4) 2 T 0 d639_tl = true := rfl
private def d639 : DesubTree := BS 2 d639_tl
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 4) d639 = true := checkDesubTree_branchS_of rfl d639_tl_ok
private def d638_l4 : List DesubTree := d639 :: d638_tl
private theorem d638_l4_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 4 d638_l4 = true := checkDesubChildren_cons_of d639_ok d638_tl_ok
private def d640 : DesubTree := (DR 1)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 3) d640 = true := rfl
private def d638_l3 : List DesubTree := d640 :: d638_l4
private theorem d638_l3_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 3 d638_l3 = true := checkDesubChildren_cons_of d640_ok d638_l4_ok
private def d641 : DesubTree := (DR 1)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 2) d641 = true := rfl
private def d638_l2 : List DesubTree := d641 :: d638_l3
private theorem d638_l2_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 2 d638_l2 = true := checkDesubChildren_cons_of d641_ok d638_l3_ok
private def d642 : DesubTree := (DR 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 1) d642 = true := rfl
private def d638_l1 : List DesubTree := d642 :: d638_l2
private theorem d638_l1_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 1 d638_l1 = true := checkDesubChildren_cons_of d642_ok d638_l2_ok
private def d643 : DesubTree := (DR 1)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2583 ((A0.setS 0 6).setP 1 0) d643 = true := rfl
private def d638_l0 : List DesubTree := d643 :: d638_l1
private theorem d638_l0_ok : checkDesubChildren certSigmaS1Tbl st_2583 (A0.setS 0 6) 1 F 0 d638_l0 = true := checkDesubChildren_cons_of d643_ok d638_l1_ok
private def d638 : DesubTree := BP 1 d638_l0
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 6) d638 = true := checkDesubTree_branchP_of rfl d638_l0_ok
private def d637_l6 : List DesubTree := d638 :: d637_tl
private theorem d637_l6_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 6 d637_l6 = true := checkDesubChildren_cons_of d638_ok d637_tl_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 5) d644 = true := rfl
private def d637_l5 : List DesubTree := d644 :: d637_l6
private theorem d637_l5_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 5 d637_l5 = true := checkDesubChildren_cons_of d644_ok d637_l6_ok
private def d645 : DesubTree := (DL 0)
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 4) d645 = true := rfl
private def d637_l4 : List DesubTree := d645 :: d637_l5
private theorem d637_l4_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 4 d637_l4 = true := checkDesubChildren_cons_of d645_ok d637_l5_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 3) d646 = true := rfl
private def d637_l3 : List DesubTree := d646 :: d637_l4
private theorem d637_l3_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 3 d637_l3 = true := checkDesubChildren_cons_of d646_ok d637_l4_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 2) d647 = true := rfl
private def d637_l2 : List DesubTree := d647 :: d637_l3
private theorem d637_l2_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 2 d637_l2 = true := checkDesubChildren_cons_of d647_ok d637_l3_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 1) d648 = true := rfl
private def d637_l1 : List DesubTree := d648 :: d637_l2
private theorem d637_l1_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 1 d637_l1 = true := checkDesubChildren_cons_of d648_ok d637_l2_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2583 (A0.setS 0 0) d649 = true := rfl
private def d637_l0 : List DesubTree := d649 :: d637_l1
private theorem d637_l0_ok : checkDesubChildren certSigmaS1Tbl st_2583 A0 0 T 0 d637_l0 = true := checkDesubChildren_cons_of d649_ok d637_l1_ok
private def d637 : DesubTree := BS 0 d637_l0
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2583 A0 d637 = true := checkDesubTree_branchS_of rfl d637_l0_ok
private theorem st_2583_ok : ∃ st mv, certSigmaS1Tbl.get 2583 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2583) (mv := MD d637) rfl (checkSigmaMove_desub_of rfl d637_ok)

private def st_2584 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d650_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1195 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d650_tl_ok : checkDesubChildren certSigmaS1Tbl st_2584 A0 0 T 0 d650_tl = true := rfl
private def d650 : DesubTree := BS 0 d650_tl
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2584 A0 d650 = true := checkDesubTree_branchS_of rfl d650_tl_ok
private theorem st_2584_ok : ∃ st mv, certSigmaS1Tbl.get 2584 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2584) (mv := MD d650) rfl (checkSigmaMove_desub_of rfl d650_ok)

private def st_2585 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d651_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS1Tbl st_2585 A0 0 T 0 d651_tl = true := rfl
private def d651 : DesubTree := BS 0 d651_tl
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2585 A0 d651 = true := checkDesubTree_branchS_of rfl d651_tl_ok
private theorem st_2585_ok : ∃ st mv, certSigmaS1Tbl.get 2585 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2585) (mv := MD d651) rfl (checkSigmaMove_desub_of rfl d651_ok)

private def st_2586 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 15)
private def d652_tl : List DesubTree := []
private theorem d652_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 9 d652_tl = true := rfl
private def d653_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 8) 1 T 1 d653_tl = true := rfl
private def d654_tl : List DesubTree := []
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 9 d654_tl = true := rfl
private def d655_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 1 d655_tl = true := rfl
private def d656_tl : List DesubTree := []
private theorem d656_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 9 d656_tl = true := rfl
private def d657_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d657_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 8) 2 T 1 d657_tl = true := rfl
private def d658 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 614 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 615 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 8).setS 2 0) d658 = true := rfl
private def d657_l0 : List DesubTree := d658 :: d657_tl
private theorem d657_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 8) 2 T 0 d657_l0 = true := checkDesubChildren_cons_of d658_ok d657_tl_ok
private def d657 : DesubTree := BS 2 d657_l0
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 8) d657 = true := checkDesubTree_branchS_of rfl d657_l0_ok
private def d656_l8 : List DesubTree := d657 :: d656_tl
private theorem d656_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 8 d656_l8 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d659 : DesubTree := (DG 0 1)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 7) d659 = true := rfl
private def d656_l7 : List DesubTree := d659 :: d656_l8
private theorem d656_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 7 d656_l7 = true := checkDesubChildren_cons_of d659_ok d656_l8_ok
private def d660 : DesubTree := (DG 0 1)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 6) d660 = true := rfl
private def d656_l6 : List DesubTree := d660 :: d656_l7
private theorem d656_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 6 d656_l6 = true := checkDesubChildren_cons_of d660_ok d656_l7_ok
private def d661_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 5) 2 T 1 d661_tl = true := rfl
private def d662 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 5).setS 2 0) d662 = true := rfl
private def d661_l0 : List DesubTree := d662 :: d661_tl
private theorem d661_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 5) 2 T 0 d661_l0 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d661 : DesubTree := BS 2 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 5) d661 = true := checkDesubTree_branchS_of rfl d661_l0_ok
private def d656_l5 : List DesubTree := d661 :: d656_l6
private theorem d656_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 5 d656_l5 = true := checkDesubChildren_cons_of d661_ok d656_l6_ok
private def d663 : DesubTree := (DG 0 1)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 4) d663 = true := rfl
private def d656_l4 : List DesubTree := d663 :: d656_l5
private theorem d656_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 4 d656_l4 = true := checkDesubChildren_cons_of d663_ok d656_l5_ok
private def d664 : DesubTree := (DG 0 1)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 3) d664 = true := rfl
private def d656_l3 : List DesubTree := d664 :: d656_l4
private theorem d656_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 3 d656_l3 = true := checkDesubChildren_cons_of d664_ok d656_l4_ok
private def d665 : DesubTree := (DG 0 1)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 2) d665 = true := rfl
private def d656_l2 : List DesubTree := d665 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 2 d656_l2 = true := checkDesubChildren_cons_of d665_ok d656_l3_ok
private def d666 : DesubTree := (DG 0 1)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 1) d666 = true := rfl
private def d656_l1 : List DesubTree := d666 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 1 d656_l1 = true := checkDesubChildren_cons_of d666_ok d656_l2_ok
private def d667 : DesubTree := (DG 0 1)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0).setP 1 0) d667 = true := rfl
private def d656_l0 : List DesubTree := d667 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) 1 F 0 d656_l0 = true := checkDesubChildren_cons_of d667_ok d656_l1_ok
private def d656 : DesubTree := BP 1 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) d656 = true := checkDesubTree_branchP_of rfl d656_l0_ok
private def d655_l0 : List DesubTree := d656 :: d655_tl
private theorem d655_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 0 d655_l0 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d655 : DesubTree := BS 0 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 8) d655 = true := checkDesubTree_branchS_of rfl d655_l0_ok
private def d654_l8 : List DesubTree := d655 :: d654_tl
private theorem d654_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 8 d654_l8 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d668 : DesubTree := (DG 4 1)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 7) d668 = true := rfl
private def d654_l7 : List DesubTree := d668 :: d654_l8
private theorem d654_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 7 d654_l7 = true := checkDesubChildren_cons_of d668_ok d654_l8_ok
private def d669 : DesubTree := (DG 4 1)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 6) d669 = true := rfl
private def d654_l6 : List DesubTree := d669 :: d654_l7
private theorem d654_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 6 d654_l6 = true := checkDesubChildren_cons_of d669_ok d654_l7_ok
private def d670_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 1 d670_tl = true := rfl
private def d671_tl : List DesubTree := []
private theorem d671_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 9 d671_tl = true := rfl
private def d672_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d672_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 8) 2 T 1 d672_tl = true := rfl
private def d673 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 2 0 1 3 [6,7,8,1,0,2,4,3,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 8).setS 2 0) d673 = true := rfl
private def d672_l0 : List DesubTree := d673 :: d672_tl
private theorem d672_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 8) 2 T 0 d672_l0 = true := checkDesubChildren_cons_of d673_ok d672_tl_ok
private def d672 : DesubTree := BS 2 d672_l0
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 8) d672 = true := checkDesubTree_branchS_of rfl d672_l0_ok
private def d671_l8 : List DesubTree := d672 :: d671_tl
private theorem d671_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 8 d671_l8 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d674 : DesubTree := (DG 0 1)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 7) d674 = true := rfl
private def d671_l7 : List DesubTree := d674 :: d671_l8
private theorem d671_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 7 d671_l7 = true := checkDesubChildren_cons_of d674_ok d671_l8_ok
private def d675 : DesubTree := (DG 0 1)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 6) d675 = true := rfl
private def d671_l6 : List DesubTree := d675 :: d671_l7
private theorem d671_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 6 d671_l6 = true := checkDesubChildren_cons_of d675_ok d671_l7_ok
private def d676_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d676_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 5) 2 T 1 d676_tl = true := rfl
private def d677 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 5).setS 2 0) d677 = true := rfl
private def d676_l0 : List DesubTree := d677 :: d676_tl
private theorem d676_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 5) 2 T 0 d676_l0 = true := checkDesubChildren_cons_of d677_ok d676_tl_ok
private def d676 : DesubTree := BS 2 d676_l0
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 5) d676 = true := checkDesubTree_branchS_of rfl d676_l0_ok
private def d671_l5 : List DesubTree := d676 :: d671_l6
private theorem d671_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 5 d671_l5 = true := checkDesubChildren_cons_of d676_ok d671_l6_ok
private def d678 : DesubTree := (DG 0 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 4) d678 = true := rfl
private def d671_l4 : List DesubTree := d678 :: d671_l5
private theorem d671_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 4 d671_l4 = true := checkDesubChildren_cons_of d678_ok d671_l5_ok
private def d679 : DesubTree := (DG 0 1)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 3) d679 = true := rfl
private def d671_l3 : List DesubTree := d679 :: d671_l4
private theorem d671_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 3 d671_l3 = true := checkDesubChildren_cons_of d679_ok d671_l4_ok
private def d680 : DesubTree := (DG 0 1)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 2) d680 = true := rfl
private def d671_l2 : List DesubTree := d680 :: d671_l3
private theorem d671_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 2 d671_l2 = true := checkDesubChildren_cons_of d680_ok d671_l3_ok
private def d681 : DesubTree := (DG 0 1)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 1) d681 = true := rfl
private def d671_l1 : List DesubTree := d681 :: d671_l2
private theorem d671_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 1 d671_l1 = true := checkDesubChildren_cons_of d681_ok d671_l2_ok
private def d682 : DesubTree := (DG 0 1)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0).setP 1 0) d682 = true := rfl
private def d671_l0 : List DesubTree := d682 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) 1 F 0 d671_l0 = true := checkDesubChildren_cons_of d682_ok d671_l1_ok
private def d671 : DesubTree := BP 1 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) d671 = true := checkDesubTree_branchP_of rfl d671_l0_ok
private def d670_l0 : List DesubTree := d671 :: d670_tl
private theorem d670_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 0 d670_l0 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d670 : DesubTree := BS 0 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 5) d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private def d654_l5 : List DesubTree := d670 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 5 d654_l5 = true := checkDesubChildren_cons_of d670_ok d654_l6_ok
private def d683 : DesubTree := (DG 4 1)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 4) d683 = true := rfl
private def d654_l4 : List DesubTree := d683 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 4 d654_l4 = true := checkDesubChildren_cons_of d683_ok d654_l5_ok
private def d684 : DesubTree := (DG 4 1)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 3) d684 = true := rfl
private def d654_l3 : List DesubTree := d684 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 3 d654_l3 = true := checkDesubChildren_cons_of d684_ok d654_l4_ok
private def d685 : DesubTree := (DG 4 1)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 2) d685 = true := rfl
private def d654_l2 : List DesubTree := d685 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 2 d654_l2 = true := checkDesubChildren_cons_of d685_ok d654_l3_ok
private def d686 : DesubTree := (DG 4 1)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 1) d686 = true := rfl
private def d654_l1 : List DesubTree := d686 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 1 d654_l1 = true := checkDesubChildren_cons_of d686_ok d654_l2_ok
private def d687 : DesubTree := (DG 4 1)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 8).setS 1 0).setP 2 0) d687 = true := rfl
private def d654_l0 : List DesubTree := d687 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) 2 F 0 d654_l0 = true := checkDesubChildren_cons_of d687_ok d654_l1_ok
private def d654 : DesubTree := BP 2 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 8).setS 1 0) d654 = true := checkDesubTree_branchP_of rfl d654_l0_ok
private def d653_l0 : List DesubTree := d654 :: d653_tl
private theorem d653_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 8) 1 T 0 d653_l0 = true := checkDesubChildren_cons_of d654_ok d653_tl_ok
private def d653 : DesubTree := BS 1 d653_l0
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 8) d653 = true := checkDesubTree_branchS_of rfl d653_l0_ok
private def d652_l8 : List DesubTree := d653 :: d652_tl
private theorem d652_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 8 d652_l8 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d688 : DesubTree := (DR 0)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 7) d688 = true := rfl
private def d652_l7 : List DesubTree := d688 :: d652_l8
private theorem d652_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 7 d652_l7 = true := checkDesubChildren_cons_of d688_ok d652_l8_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 6) d689 = true := rfl
private def d652_l6 : List DesubTree := d689 :: d652_l7
private theorem d652_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 6 d652_l6 = true := checkDesubChildren_cons_of d689_ok d652_l7_ok
private def d690_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 5) 1 T 1 d690_tl = true := rfl
private def d691_tl : List DesubTree := []
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 9 d691_tl = true := rfl
private def d692_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 1 d692_tl = true := rfl
private def d693_tl : List DesubTree := []
private theorem d693_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 9 d693_tl = true := rfl
private def d694_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d694_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 8) 2 T 1 d694_tl = true := rfl
private def d695 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 612 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 613 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 8).setS 2 0) d695 = true := rfl
private def d694_l0 : List DesubTree := d695 :: d694_tl
private theorem d694_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 8) 2 T 0 d694_l0 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d694 : DesubTree := BS 2 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 8) d694 = true := checkDesubTree_branchS_of rfl d694_l0_ok
private def d693_l8 : List DesubTree := d694 :: d693_tl
private theorem d693_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 8 d693_l8 = true := checkDesubChildren_cons_of d694_ok d693_tl_ok
private def d696 : DesubTree := (DG 0 1)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 7) d696 = true := rfl
private def d693_l7 : List DesubTree := d696 :: d693_l8
private theorem d693_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 7 d693_l7 = true := checkDesubChildren_cons_of d696_ok d693_l8_ok
private def d697 : DesubTree := (DG 0 1)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 6) d697 = true := rfl
private def d693_l6 : List DesubTree := d697 :: d693_l7
private theorem d693_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 6 d693_l6 = true := checkDesubChildren_cons_of d697_ok d693_l7_ok
private def d698_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 5) 2 T 1 d698_tl = true := rfl
private def d699 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 5).setS 2 0) d699 = true := rfl
private def d698_l0 : List DesubTree := d699 :: d698_tl
private theorem d698_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 5) 2 T 0 d698_l0 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d698 : DesubTree := BS 2 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 5) d698 = true := checkDesubTree_branchS_of rfl d698_l0_ok
private def d693_l5 : List DesubTree := d698 :: d693_l6
private theorem d693_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 5 d693_l5 = true := checkDesubChildren_cons_of d698_ok d693_l6_ok
private def d700 : DesubTree := (DG 0 1)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 4) d700 = true := rfl
private def d693_l4 : List DesubTree := d700 :: d693_l5
private theorem d693_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 4 d693_l4 = true := checkDesubChildren_cons_of d700_ok d693_l5_ok
private def d701 : DesubTree := (DG 0 1)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 3) d701 = true := rfl
private def d693_l3 : List DesubTree := d701 :: d693_l4
private theorem d693_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 3 d693_l3 = true := checkDesubChildren_cons_of d701_ok d693_l4_ok
private def d702 : DesubTree := (DG 0 1)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 2) d702 = true := rfl
private def d693_l2 : List DesubTree := d702 :: d693_l3
private theorem d693_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 2 d693_l2 = true := checkDesubChildren_cons_of d702_ok d693_l3_ok
private def d703 : DesubTree := (DG 0 1)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 1) d703 = true := rfl
private def d693_l1 : List DesubTree := d703 :: d693_l2
private theorem d693_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 1 d693_l1 = true := checkDesubChildren_cons_of d703_ok d693_l2_ok
private def d704 : DesubTree := (DG 0 1)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0).setP 1 0) d704 = true := rfl
private def d693_l0 : List DesubTree := d704 :: d693_l1
private theorem d693_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) 1 F 0 d693_l0 = true := checkDesubChildren_cons_of d704_ok d693_l1_ok
private def d693 : DesubTree := BP 1 d693_l0
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) d693 = true := checkDesubTree_branchP_of rfl d693_l0_ok
private def d692_l0 : List DesubTree := d693 :: d692_tl
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 0 d692_l0 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d692 : DesubTree := BS 0 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 8) d692 = true := checkDesubTree_branchS_of rfl d692_l0_ok
private def d691_l8 : List DesubTree := d692 :: d691_tl
private theorem d691_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 8 d691_l8 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d705 : DesubTree := (DG 4 1)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 7) d705 = true := rfl
private def d691_l7 : List DesubTree := d705 :: d691_l8
private theorem d691_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 7 d691_l7 = true := checkDesubChildren_cons_of d705_ok d691_l8_ok
private def d706 : DesubTree := (DG 4 1)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 6) d706 = true := rfl
private def d691_l6 : List DesubTree := d706 :: d691_l7
private theorem d691_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 6 d691_l6 = true := checkDesubChildren_cons_of d706_ok d691_l7_ok
private def d707_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 1 d707_tl = true := rfl
private def d708_tl : List DesubTree := []
private theorem d708_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 9 d708_tl = true := rfl
private def d709_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 8) 2 T 1 d709_tl = true := rfl
private def d710 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 610 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 611 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 8).setS 2 0) d710 = true := rfl
private def d709_l0 : List DesubTree := d710 :: d709_tl
private theorem d709_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 8) 2 T 0 d709_l0 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d709 : DesubTree := BS 2 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 8) d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private def d708_l8 : List DesubTree := d709 :: d708_tl
private theorem d708_l8_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 8 d708_l8 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d711 : DesubTree := (DG 0 1)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 7) d711 = true := rfl
private def d708_l7 : List DesubTree := d711 :: d708_l8
private theorem d708_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 7 d708_l7 = true := checkDesubChildren_cons_of d711_ok d708_l8_ok
private def d712 : DesubTree := (DG 0 1)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 6) d712 = true := rfl
private def d708_l6 : List DesubTree := d712 :: d708_l7
private theorem d708_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 6 d708_l6 = true := checkDesubChildren_cons_of d712_ok d708_l7_ok
private def d713_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d713_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 5) 2 T 1 d713_tl = true := rfl
private def d714 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 608 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(BS 3 [(DN (SW 609 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 5).setS 2 0) d714 = true := rfl
private def d713_l0 : List DesubTree := d714 :: d713_tl
private theorem d713_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 5) 2 T 0 d713_l0 = true := checkDesubChildren_cons_of d714_ok d713_tl_ok
private def d713 : DesubTree := BS 2 d713_l0
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 5) d713 = true := checkDesubTree_branchS_of rfl d713_l0_ok
private def d708_l5 : List DesubTree := d713 :: d708_l6
private theorem d708_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 5 d708_l5 = true := checkDesubChildren_cons_of d713_ok d708_l6_ok
private def d715 : DesubTree := (DG 0 1)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 4) d715 = true := rfl
private def d708_l4 : List DesubTree := d715 :: d708_l5
private theorem d708_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 4 d708_l4 = true := checkDesubChildren_cons_of d715_ok d708_l5_ok
private def d716 : DesubTree := (DG 0 1)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 3) d716 = true := rfl
private def d708_l3 : List DesubTree := d716 :: d708_l4
private theorem d708_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 3 d708_l3 = true := checkDesubChildren_cons_of d716_ok d708_l4_ok
private def d717 : DesubTree := (DG 0 1)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 2) d717 = true := rfl
private def d708_l2 : List DesubTree := d717 :: d708_l3
private theorem d708_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 2 d708_l2 = true := checkDesubChildren_cons_of d717_ok d708_l3_ok
private def d718 : DesubTree := (DG 0 1)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 1) d718 = true := rfl
private def d708_l1 : List DesubTree := d718 :: d708_l2
private theorem d708_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 1 d708_l1 = true := checkDesubChildren_cons_of d718_ok d708_l2_ok
private def d719 : DesubTree := (DG 0 1)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0).setP 1 0) d719 = true := rfl
private def d708_l0 : List DesubTree := d719 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) 1 F 0 d708_l0 = true := checkDesubChildren_cons_of d719_ok d708_l1_ok
private def d708 : DesubTree := BP 1 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) d708 = true := checkDesubTree_branchP_of rfl d708_l0_ok
private def d707_l0 : List DesubTree := d708 :: d707_tl
private theorem d707_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 0 d707_l0 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d707 : DesubTree := BS 0 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 5) d707 = true := checkDesubTree_branchS_of rfl d707_l0_ok
private def d691_l5 : List DesubTree := d707 :: d691_l6
private theorem d691_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 5 d691_l5 = true := checkDesubChildren_cons_of d707_ok d691_l6_ok
private def d720 : DesubTree := (DG 4 1)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 4) d720 = true := rfl
private def d691_l4 : List DesubTree := d720 :: d691_l5
private theorem d691_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 4 d691_l4 = true := checkDesubChildren_cons_of d720_ok d691_l5_ok
private def d721 : DesubTree := (DG 4 1)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 3) d721 = true := rfl
private def d691_l3 : List DesubTree := d721 :: d691_l4
private theorem d691_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 3 d691_l3 = true := checkDesubChildren_cons_of d721_ok d691_l4_ok
private def d722 : DesubTree := (DG 4 1)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 2) d722 = true := rfl
private def d691_l2 : List DesubTree := d722 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 2 d691_l2 = true := checkDesubChildren_cons_of d722_ok d691_l3_ok
private def d723 : DesubTree := (DG 4 1)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 1) d723 = true := rfl
private def d691_l1 : List DesubTree := d723 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 1 d691_l1 = true := checkDesubChildren_cons_of d723_ok d691_l2_ok
private def d724 : DesubTree := (DG 4 1)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 5).setS 1 0).setP 2 0) d724 = true := rfl
private def d691_l0 : List DesubTree := d724 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) 2 F 0 d691_l0 = true := checkDesubChildren_cons_of d724_ok d691_l1_ok
private def d691 : DesubTree := BP 2 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 5).setS 1 0) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d690_l0 : List DesubTree := d691 :: d690_tl
private theorem d690_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 5) 1 T 0 d690_l0 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d690 : DesubTree := BS 1 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 5) d690 = true := checkDesubTree_branchS_of rfl d690_l0_ok
private def d652_l5 : List DesubTree := d690 :: d652_l6
private theorem d652_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 5 d652_l5 = true := checkDesubChildren_cons_of d690_ok d652_l6_ok
private def d725_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 7 d725_tl = true := rfl
private def d726_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 5 d726_tl = true := rfl
private def d727_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d727_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 7 d727_tl = true := rfl
private def d728_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 608 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 6) 1 F 0 d728_tl = true := rfl
private def d728 : DesubTree := BP 1 d728_tl
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 6) d728 = true := checkDesubTree_branchP_of rfl d728_tl_ok
private def d727_l6 : List DesubTree := d728 :: d727_tl
private theorem d727_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 6 d727_l6 = true := checkDesubChildren_cons_of d728_ok d727_tl_ok
private def d729 : DesubTree := (DG 1 1)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 5) d729 = true := rfl
private def d727_l5 : List DesubTree := d729 :: d727_l6
private theorem d727_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 5 d727_l5 = true := checkDesubChildren_cons_of d729_ok d727_l6_ok
private def d730 : DesubTree := (DG 1 1)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 4) d730 = true := rfl
private def d727_l4 : List DesubTree := d730 :: d727_l5
private theorem d727_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 4 d727_l4 = true := checkDesubChildren_cons_of d730_ok d727_l5_ok
private def d731 : DesubTree := (DG 1 1)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 3) d731 = true := rfl
private def d727_l3 : List DesubTree := d731 :: d727_l4
private theorem d727_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 3 d727_l3 = true := checkDesubChildren_cons_of d731_ok d727_l4_ok
private def d732 : DesubTree := (DG 1 1)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 2) d732 = true := rfl
private def d727_l2 : List DesubTree := d732 :: d727_l3
private theorem d727_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 2 d727_l2 = true := checkDesubChildren_cons_of d732_ok d727_l3_ok
private def d733 : DesubTree := (DG 1 1)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 1) d733 = true := rfl
private def d727_l1 : List DesubTree := d733 :: d727_l2
private theorem d727_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 1 d727_l1 = true := checkDesubChildren_cons_of d733_ok d727_l2_ok
private def d734 : DesubTree := (DG 1 1)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 4).setS 1 6).setP 2 4).setS 0 0) d734 = true := rfl
private def d727_l0 : List DesubTree := d734 :: d727_l1
private theorem d727_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) 0 T 0 d727_l0 = true := checkDesubChildren_cons_of d734_ok d727_l1_ok
private def d727 : DesubTree := BS 0 d727_l0
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 4) d727 = true := checkDesubTree_branchS_of rfl d727_l0_ok
private def d726_l4 : List DesubTree := d727 :: d726_tl
private theorem d726_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 4 d726_l4 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d735 : DesubTree := (DG 4 1)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 3) d735 = true := rfl
private def d726_l3 : List DesubTree := d735 :: d726_l4
private theorem d726_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 3 d726_l3 = true := checkDesubChildren_cons_of d735_ok d726_l4_ok
private def d736 : DesubTree := (DG 4 1)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 2) d736 = true := rfl
private def d726_l2 : List DesubTree := d736 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 2 d726_l2 = true := checkDesubChildren_cons_of d736_ok d726_l3_ok
private def d737 : DesubTree := (DG 4 1)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 1) d737 = true := rfl
private def d726_l1 : List DesubTree := d737 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 1 d726_l1 = true := checkDesubChildren_cons_of d737_ok d726_l2_ok
private def d738 : DesubTree := (DG 4 1)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 4).setS 1 6).setP 2 0) d738 = true := rfl
private def d726_l0 : List DesubTree := d738 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) 2 F 0 d726_l0 = true := checkDesubChildren_cons_of d738_ok d726_l1_ok
private def d726 : DesubTree := BP 2 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 6) d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private def d725_l6 : List DesubTree := d726 :: d725_tl
private theorem d725_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 6 d725_l6 = true := checkDesubChildren_cons_of d726_ok d725_tl_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 5) d739 = true := rfl
private def d725_l5 : List DesubTree := d739 :: d725_l6
private theorem d725_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 5 d725_l5 = true := checkDesubChildren_cons_of d739_ok d725_l6_ok
private def d740 : DesubTree := (DG 0 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 4) d740 = true := rfl
private def d725_l4 : List DesubTree := d740 :: d725_l5
private theorem d725_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 4 d725_l4 = true := checkDesubChildren_cons_of d740_ok d725_l5_ok
private def d741 : DesubTree := (DG 0 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 3) d741 = true := rfl
private def d725_l3 : List DesubTree := d741 :: d725_l4
private theorem d725_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 3 d725_l3 = true := checkDesubChildren_cons_of d741_ok d725_l4_ok
private def d742 : DesubTree := (DG 0 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 2) d742 = true := rfl
private def d725_l2 : List DesubTree := d742 :: d725_l3
private theorem d725_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 2 d725_l2 = true := checkDesubChildren_cons_of d742_ok d725_l3_ok
private def d743 : DesubTree := (DG 0 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 1) d743 = true := rfl
private def d725_l1 : List DesubTree := d743 :: d725_l2
private theorem d725_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 1 d725_l1 = true := checkDesubChildren_cons_of d743_ok d725_l2_ok
private def d744 : DesubTree := (DG 0 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 4).setS 1 0) d744 = true := rfl
private def d725_l0 : List DesubTree := d744 :: d725_l1
private theorem d725_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 4) 1 T 0 d725_l0 = true := checkDesubChildren_cons_of d744_ok d725_l1_ok
private def d725 : DesubTree := BS 1 d725_l0
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 4) d725 = true := checkDesubTree_branchS_of rfl d725_l0_ok
private def d652_l4 : List DesubTree := d725 :: d652_l5
private theorem d652_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 4 d652_l4 = true := checkDesubChildren_cons_of d725_ok d652_l5_ok
private def d745_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d745_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 3) 1 T 2 d745_tl = true := rfl
private def d746_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) 2 F 4 d746_tl = true := rfl
private def d747_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 3) 0 T 2 d747_tl = true := rfl
private def d748_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 3).setS 1 1).setP 2 3).setS 0 1) 1 F 0 d748_tl = true := rfl
private def d748 : DesubTree := BP 1 d748_tl
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 3).setS 1 1).setP 2 3).setS 0 1) d748 = true := checkDesubTree_branchP_of rfl d748_tl_ok
private def d747_l1 : List DesubTree := d748 :: d747_tl
private theorem d747_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 3) 0 T 1 d747_l1 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d749 : DesubTree := (DG 1 1)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 3).setS 1 1).setP 2 3).setS 0 0) d749 = true := rfl
private def d747_l0 : List DesubTree := d749 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 3) 0 T 0 d747_l0 = true := checkDesubChildren_cons_of d749_ok d747_l1_ok
private def d747 : DesubTree := BS 0 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 3) d747 = true := checkDesubTree_branchS_of rfl d747_l0_ok
private def d746_l3 : List DesubTree := d747 :: d746_tl
private theorem d746_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) 2 F 3 d746_l3 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d750 : DesubTree := (DG 4 1)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 2) d750 = true := rfl
private def d746_l2 : List DesubTree := d750 :: d746_l3
private theorem d746_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) 2 F 2 d746_l2 = true := checkDesubChildren_cons_of d750_ok d746_l3_ok
private def d751 : DesubTree := (DG 4 1)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 1) d751 = true := rfl
private def d746_l1 : List DesubTree := d751 :: d746_l2
private theorem d746_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) 2 F 1 d746_l1 = true := checkDesubChildren_cons_of d751_ok d746_l2_ok
private def d752 : DesubTree := (DG 4 1)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 3).setS 1 1).setP 2 0) d752 = true := rfl
private def d746_l0 : List DesubTree := d752 :: d746_l1
private theorem d746_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) 2 F 0 d746_l0 = true := checkDesubChildren_cons_of d752_ok d746_l1_ok
private def d746 : DesubTree := BP 2 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 1) d746 = true := checkDesubTree_branchP_of rfl d746_l0_ok
private def d745_l1 : List DesubTree := d746 :: d745_tl
private theorem d745_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 3) 1 T 1 d745_l1 = true := checkDesubChildren_cons_of d746_ok d745_tl_ok
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 3).setS 1 0) d753 = true := rfl
private def d745_l0 : List DesubTree := d753 :: d745_l1
private theorem d745_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 3) 1 T 0 d745_l0 = true := checkDesubChildren_cons_of d753_ok d745_l1_ok
private def d745 : DesubTree := BS 1 d745_l0
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 3) d745 = true := checkDesubTree_branchS_of rfl d745_l0_ok
private def d652_l3 : List DesubTree := d745 :: d652_l4
private theorem d652_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 3 d652_l3 = true := checkDesubChildren_cons_of d745_ok d652_l4_ok
private def d754_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 8 d754_tl = true := rfl
private def d755_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d755_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 7) 2 F 3 d755_tl = true := rfl
private def d756_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d756_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 8 d756_tl = true := rfl
private def d757_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d757_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7) 1 F 3 d757_tl = true := rfl
private def d758_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 606 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 607 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d758_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 5 d758_tl = true := rfl
private def d759 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 2 3 0 1 [8,6,7,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DN (SW 605 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2).setS 2 4) d759 = true := rfl
private def d758_l4 : List DesubTree := d759 :: d758_tl
private theorem d758_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 4 d758_l4 = true := checkDesubChildren_cons_of d759_ok d758_tl_ok
private def d760 : DesubTree := (DG 1 0)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2).setS 2 3) d760 = true := rfl
private def d758_l3 : List DesubTree := d760 :: d758_l4
private theorem d758_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 3 d758_l3 = true := checkDesubChildren_cons_of d760_ok d758_l4_ok
private def d761 : DesubTree := (DG 1 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2).setS 2 2) d761 = true := rfl
private def d758_l2 : List DesubTree := d761 :: d758_l3
private theorem d758_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 2 d758_l2 = true := checkDesubChildren_cons_of d761_ok d758_l3_ok
private def d762 : DesubTree := (DG 1 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2).setS 2 1) d762 = true := rfl
private def d758_l1 : List DesubTree := d762 :: d758_l2
private theorem d758_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 1 d758_l1 = true := checkDesubChildren_cons_of d762_ok d758_l2_ok
private def d763 : DesubTree := (DG 1 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2).setS 2 0) d763 = true := rfl
private def d758_l0 : List DesubTree := d763 :: d758_l1
private theorem d758_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) 2 T 0 d758_l0 = true := checkDesubChildren_cons_of d763_ok d758_l1_ok
private def d758 : DesubTree := BS 2 d758_l0
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 2) d758 = true := checkDesubTree_branchS_of rfl d758_l0_ok
private def d757_l2 : List DesubTree := d758 :: d757_tl
private theorem d757_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7) 1 F 2 d757_l2 = true := checkDesubChildren_cons_of d758_ok d757_tl_ok
private def d764 : DesubTree := (DG 0 1)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 1) d764 = true := rfl
private def d757_l1 : List DesubTree := d764 :: d757_l2
private theorem d757_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7) 1 F 1 d757_l1 = true := checkDesubChildren_cons_of d764_ok d757_l2_ok
private def d765 : DesubTree := (DG 0 1)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7).setP 1 0) d765 = true := rfl
private def d757_l0 : List DesubTree := d765 :: d757_l1
private theorem d757_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7) 1 F 0 d757_l0 = true := checkDesubChildren_cons_of d765_ok d757_l1_ok
private def d757 : DesubTree := BP 1 d757_l0
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 7) d757 = true := checkDesubTree_branchP_of rfl d757_l0_ok
private def d756_l7 : List DesubTree := d757 :: d756_tl
private theorem d756_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 7 d756_l7 = true := checkDesubChildren_cons_of d757_ok d756_tl_ok
private def d766 : DesubTree := (DG 1 1)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 6) d766 = true := rfl
private def d756_l6 : List DesubTree := d766 :: d756_l7
private theorem d756_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 6 d756_l6 = true := checkDesubChildren_cons_of d766_ok d756_l7_ok
private def d767 : DesubTree := (DG 1 1)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 5) d767 = true := rfl
private def d756_l5 : List DesubTree := d767 :: d756_l6
private theorem d756_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d756_l5 = true := checkDesubChildren_cons_of d767_ok d756_l6_ok
private def d768_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d768_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) 1 F 3 d768_tl = true := rfl
private def d769_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DN (SW 605 1 0 2 3 [3,4,5,0,1,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d769_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 5 d769_tl = true := rfl
private def d770 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 2 3 1 [1,2,0,6,8,7,3,4,5])),(DG 2 0),(DG 2 0),(DN (SW 604 0 2 1 3 [1,0,2,6,7,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2).setS 2 4) d770 = true := rfl
private def d769_l4 : List DesubTree := d770 :: d769_tl
private theorem d769_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 4 d769_l4 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d771 : DesubTree := (DG 1 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2).setS 2 3) d771 = true := rfl
private def d769_l3 : List DesubTree := d771 :: d769_l4
private theorem d769_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 3 d769_l3 = true := checkDesubChildren_cons_of d771_ok d769_l4_ok
private def d772 : DesubTree := (DG 1 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2).setS 2 2) d772 = true := rfl
private def d769_l2 : List DesubTree := d772 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 2 d769_l2 = true := checkDesubChildren_cons_of d772_ok d769_l3_ok
private def d773 : DesubTree := (DG 1 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2).setS 2 1) d773 = true := rfl
private def d769_l1 : List DesubTree := d773 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 1 d769_l1 = true := checkDesubChildren_cons_of d773_ok d769_l2_ok
private def d774 : DesubTree := (DG 1 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2).setS 2 0) d774 = true := rfl
private def d769_l0 : List DesubTree := d774 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) 2 T 0 d769_l0 = true := checkDesubChildren_cons_of d774_ok d769_l1_ok
private def d769 : DesubTree := BS 2 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 2) d769 = true := checkDesubTree_branchS_of rfl d769_l0_ok
private def d768_l2 : List DesubTree := d769 :: d768_tl
private theorem d768_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) 1 F 2 d768_l2 = true := checkDesubChildren_cons_of d769_ok d768_tl_ok
private def d775 : DesubTree := (DG 0 1)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 1) d775 = true := rfl
private def d768_l1 : List DesubTree := d775 :: d768_l2
private theorem d768_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) 1 F 1 d768_l1 = true := checkDesubChildren_cons_of d775_ok d768_l2_ok
private def d776 : DesubTree := (DG 0 1)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4).setP 1 0) d776 = true := rfl
private def d768_l0 : List DesubTree := d776 :: d768_l1
private theorem d768_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) 1 F 0 d768_l0 = true := checkDesubChildren_cons_of d776_ok d768_l1_ok
private def d768 : DesubTree := BP 1 d768_l0
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d768 = true := checkDesubTree_branchP_of rfl d768_l0_ok
private def d756_l4 : List DesubTree := d768 :: d756_l5
private theorem d756_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d756_l4 = true := checkDesubChildren_cons_of d768_ok d756_l5_ok
private def d777 : DesubTree := (DG 1 1)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d777 = true := rfl
private def d756_l3 : List DesubTree := d777 :: d756_l4
private theorem d756_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d756_l3 = true := checkDesubChildren_cons_of d777_ok d756_l4_ok
private def d778 : DesubTree := (DG 1 1)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d778 = true := rfl
private def d756_l2 : List DesubTree := d778 :: d756_l3
private theorem d756_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d756_l2 = true := checkDesubChildren_cons_of d778_ok d756_l3_ok
private def d779 : DesubTree := (DG 1 1)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d779 = true := rfl
private def d756_l1 : List DesubTree := d779 :: d756_l2
private theorem d756_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d756_l1 = true := checkDesubChildren_cons_of d779_ok d756_l2_ok
private def d780 : DesubTree := (DG 1 1)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d780 = true := rfl
private def d756_l0 : List DesubTree := d780 :: d756_l1
private theorem d756_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d756_l0 = true := checkDesubChildren_cons_of d780_ok d756_l1_ok
private def d756 : DesubTree := BS 0 d756_l0
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 2) d756 = true := checkDesubTree_branchS_of rfl d756_l0_ok
private def d755_l2 : List DesubTree := d756 :: d755_tl
private theorem d755_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 7) 2 F 2 d755_l2 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d781 : DesubTree := (DG 4 1)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 1) d781 = true := rfl
private def d755_l1 : List DesubTree := d781 :: d755_l2
private theorem d755_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 7) 2 F 1 d755_l1 = true := checkDesubChildren_cons_of d781_ok d755_l2_ok
private def d782 : DesubTree := (DG 4 1)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 7).setP 2 0) d782 = true := rfl
private def d755_l0 : List DesubTree := d782 :: d755_l1
private theorem d755_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 7) 2 F 0 d755_l0 = true := checkDesubChildren_cons_of d782_ok d755_l1_ok
private def d755 : DesubTree := BP 2 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 7) d755 = true := checkDesubTree_branchP_of rfl d755_l0_ok
private def d754_l7 : List DesubTree := d755 :: d754_tl
private theorem d754_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 7 d754_l7 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d783 : DesubTree := (DG 0 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 6) d783 = true := rfl
private def d754_l6 : List DesubTree := d783 :: d754_l7
private theorem d754_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 6 d754_l6 = true := checkDesubChildren_cons_of d783_ok d754_l7_ok
private def d784 : DesubTree := (DG 0 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 5) d784 = true := rfl
private def d754_l5 : List DesubTree := d784 :: d754_l6
private theorem d754_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 5 d754_l5 = true := checkDesubChildren_cons_of d784_ok d754_l6_ok
private def d785_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 4) 2 F 3 d785_tl = true := rfl
private def d786_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 8 d786_tl = true := rfl
private def d787_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7) 1 F 3 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 602 1 3 0 2 [5,3,4,0,2,1,7,8,6])),(DG 2 0),(DG 2 0),(DN (SW 605 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 5 d788_tl = true := rfl
private def d789 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 1 2 3 0 [4,5,3,7,8,6,0,1,2])),(DG 2 0),(DG 2 0),(DN (SW 604 1 2 0 3 [4,3,5,7,6,8,0,1,2])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2).setS 2 4) d789 = true := rfl
private def d788_l4 : List DesubTree := d789 :: d788_tl
private theorem d788_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 4 d788_l4 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d790 : DesubTree := (DG 1 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2).setS 2 3) d790 = true := rfl
private def d788_l3 : List DesubTree := d790 :: d788_l4
private theorem d788_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 3 d788_l3 = true := checkDesubChildren_cons_of d790_ok d788_l4_ok
private def d791 : DesubTree := (DG 1 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2).setS 2 2) d791 = true := rfl
private def d788_l2 : List DesubTree := d791 :: d788_l3
private theorem d788_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 2 d788_l2 = true := checkDesubChildren_cons_of d791_ok d788_l3_ok
private def d792 : DesubTree := (DG 1 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2).setS 2 1) d792 = true := rfl
private def d788_l1 : List DesubTree := d792 :: d788_l2
private theorem d788_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 1 d788_l1 = true := checkDesubChildren_cons_of d792_ok d788_l2_ok
private def d793 : DesubTree := (DG 1 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2).setS 2 0) d793 = true := rfl
private def d788_l0 : List DesubTree := d793 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) 2 T 0 d788_l0 = true := checkDesubChildren_cons_of d793_ok d788_l1_ok
private def d788 : DesubTree := BS 2 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 2) d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def d787_l2 : List DesubTree := d788 :: d787_tl
private theorem d787_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7) 1 F 2 d787_l2 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d794 : DesubTree := (DG 0 1)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 1) d794 = true := rfl
private def d787_l1 : List DesubTree := d794 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7) 1 F 1 d787_l1 = true := checkDesubChildren_cons_of d794_ok d787_l2_ok
private def d795 : DesubTree := (DG 0 1)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7).setP 1 0) d795 = true := rfl
private def d787_l0 : List DesubTree := d795 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7) 1 F 0 d787_l0 = true := checkDesubChildren_cons_of d795_ok d787_l1_ok
private def d787 : DesubTree := BP 1 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 7) d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def d786_l7 : List DesubTree := d787 :: d786_tl
private theorem d786_l7_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 7 d786_l7 = true := checkDesubChildren_cons_of d787_ok d786_tl_ok
private def d796 : DesubTree := (DG 1 1)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 6) d796 = true := rfl
private def d786_l6 : List DesubTree := d796 :: d786_l7
private theorem d786_l6_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 6 d786_l6 = true := checkDesubChildren_cons_of d796_ok d786_l7_ok
private def d797 : DesubTree := (DG 1 1)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 5) d797 = true := rfl
private def d786_l5 : List DesubTree := d797 :: d786_l6
private theorem d786_l5_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d786_l5 = true := checkDesubChildren_cons_of d797_ok d786_l6_ok
private def d798_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d798_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) 1 F 3 d798_tl = true := rfl
private def d799_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 601 0 1 3 2 [0,2,1,3,5,4,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 604 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 5 d799_tl = true := rfl
private def d800 : DesubTree := (BP 3 [(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 600 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 603 0 1 2 3 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2).setS 2 4) d800 = true := rfl
private def d799_l4 : List DesubTree := d800 :: d799_tl
private theorem d799_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 4 d799_l4 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d801 : DesubTree := (DG 1 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2).setS 2 3) d801 = true := rfl
private def d799_l3 : List DesubTree := d801 :: d799_l4
private theorem d799_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 3 d799_l3 = true := checkDesubChildren_cons_of d801_ok d799_l4_ok
private def d802 : DesubTree := (DG 1 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2).setS 2 2) d802 = true := rfl
private def d799_l2 : List DesubTree := d802 :: d799_l3
private theorem d799_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 2 d799_l2 = true := checkDesubChildren_cons_of d802_ok d799_l3_ok
private def d803 : DesubTree := (DG 1 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2).setS 2 1) d803 = true := rfl
private def d799_l1 : List DesubTree := d803 :: d799_l2
private theorem d799_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 1 d799_l1 = true := checkDesubChildren_cons_of d803_ok d799_l2_ok
private def d804 : DesubTree := (DG 1 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2).setS 2 0) d804 = true := rfl
private def d799_l0 : List DesubTree := d804 :: d799_l1
private theorem d799_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) 2 T 0 d799_l0 = true := checkDesubChildren_cons_of d804_ok d799_l1_ok
private def d799 : DesubTree := BS 2 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 2) d799 = true := checkDesubTree_branchS_of rfl d799_l0_ok
private def d798_l2 : List DesubTree := d799 :: d798_tl
private theorem d798_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) 1 F 2 d798_l2 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d805 : DesubTree := (DG 0 1)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 1) d805 = true := rfl
private def d798_l1 : List DesubTree := d805 :: d798_l2
private theorem d798_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) 1 F 1 d798_l1 = true := checkDesubChildren_cons_of d805_ok d798_l2_ok
private def d806 : DesubTree := (DG 0 1)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2586 (((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4).setP 1 0) d806 = true := rfl
private def d798_l0 : List DesubTree := d806 :: d798_l1
private theorem d798_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) 1 F 0 d798_l0 = true := checkDesubChildren_cons_of d806_ok d798_l1_ok
private def d798 : DesubTree := BP 1 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d798 = true := checkDesubTree_branchP_of rfl d798_l0_ok
private def d786_l4 : List DesubTree := d798 :: d786_l5
private theorem d786_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d786_l4 = true := checkDesubChildren_cons_of d798_ok d786_l5_ok
private def d807 : DesubTree := (DG 1 1)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d807 = true := rfl
private def d786_l3 : List DesubTree := d807 :: d786_l4
private theorem d786_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d786_l3 = true := checkDesubChildren_cons_of d807_ok d786_l4_ok
private def d808 : DesubTree := (DG 1 1)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d808 = true := rfl
private def d786_l2 : List DesubTree := d808 :: d786_l3
private theorem d786_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d786_l2 = true := checkDesubChildren_cons_of d808_ok d786_l3_ok
private def d809 : DesubTree := (DG 1 1)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d809 = true := rfl
private def d786_l1 : List DesubTree := d809 :: d786_l2
private theorem d786_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d786_l1 = true := checkDesubChildren_cons_of d809_ok d786_l2_ok
private def d810 : DesubTree := (DG 1 1)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2586 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d810 = true := rfl
private def d786_l0 : List DesubTree := d810 :: d786_l1
private theorem d786_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d786_l0 = true := checkDesubChildren_cons_of d810_ok d786_l1_ok
private def d786 : DesubTree := BS 0 d786_l0
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 2) d786 = true := checkDesubTree_branchS_of rfl d786_l0_ok
private def d785_l2 : List DesubTree := d786 :: d785_tl
private theorem d785_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 4) 2 F 2 d785_l2 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d811 : DesubTree := (DG 4 1)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 1) d811 = true := rfl
private def d785_l1 : List DesubTree := d811 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 4) 2 F 1 d785_l1 = true := checkDesubChildren_cons_of d811_ok d785_l2_ok
private def d812 : DesubTree := (DG 4 1)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2586 (((A0.setP 0 2).setS 1 4).setP 2 0) d812 = true := rfl
private def d785_l0 : List DesubTree := d812 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 4) 2 F 0 d785_l0 = true := checkDesubChildren_cons_of d812_ok d785_l1_ok
private def d785 : DesubTree := BP 2 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 4) d785 = true := checkDesubTree_branchP_of rfl d785_l0_ok
private def d754_l4 : List DesubTree := d785 :: d754_l5
private theorem d754_l4_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 4 d754_l4 = true := checkDesubChildren_cons_of d785_ok d754_l5_ok
private def d813 : DesubTree := (DG 0 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 3) d813 = true := rfl
private def d754_l3 : List DesubTree := d813 :: d754_l4
private theorem d754_l3_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 3 d754_l3 = true := checkDesubChildren_cons_of d813_ok d754_l4_ok
private def d814 : DesubTree := (DG 0 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 2) d814 = true := rfl
private def d754_l2 : List DesubTree := d814 :: d754_l3
private theorem d754_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 2 d754_l2 = true := checkDesubChildren_cons_of d814_ok d754_l3_ok
private def d815 : DesubTree := (DG 0 0)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 1) d815 = true := rfl
private def d754_l1 : List DesubTree := d815 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 1 d754_l1 = true := checkDesubChildren_cons_of d815_ok d754_l2_ok
private def d816 : DesubTree := (DG 0 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2586 ((A0.setP 0 2).setS 1 0) d816 = true := rfl
private def d754_l0 : List DesubTree := d816 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 (A0.setP 0 2) 1 T 0 d754_l0 = true := checkDesubChildren_cons_of d816_ok d754_l1_ok
private def d754 : DesubTree := BS 1 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 2) d754 = true := checkDesubTree_branchS_of rfl d754_l0_ok
private def d652_l2 : List DesubTree := d754 :: d652_l3
private theorem d652_l2_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 2 d652_l2 = true := checkDesubChildren_cons_of d754_ok d652_l3_ok
private def d817 : DesubTree := (DR 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 1) d817 = true := rfl
private def d652_l1 : List DesubTree := d817 :: d652_l2
private theorem d652_l1_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 1 d652_l1 = true := checkDesubChildren_cons_of d817_ok d652_l2_ok
private def d818 : DesubTree := (DR 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2586 (A0.setP 0 0) d818 = true := rfl
private def d652_l0 : List DesubTree := d818 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS1Tbl st_2586 A0 0 F 0 d652_l0 = true := checkDesubChildren_cons_of d818_ok d652_l1_ok
private def d652 : DesubTree := BP 0 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2586 A0 d652 = true := checkDesubTree_branchP_of rfl d652_l0_ok
private theorem st_2586_ok : ∃ st mv, certSigmaS1Tbl.get 2586 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2586) (mv := MD d652) rfl (checkSigmaMove_desub_of rfl d652_ok)

private def st_2587 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d819_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d819_tl_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 6 d819_tl = true := rfl
private def d820 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 5) d820 = true := rfl
private def d819_l5 : List DesubTree := d820 :: d819_tl
private theorem d819_l5_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 5 d819_l5 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d821 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 4) d821 = true := rfl
private def d819_l4 : List DesubTree := d821 :: d819_l5
private theorem d819_l4_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 4 d819_l4 = true := checkDesubChildren_cons_of d821_ok d819_l5_ok
private def d822_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d822_tl_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 3) 1 T 2 d822_tl = true := rfl
private def d823_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d823_tl_ok : checkDesubChildren certSigmaS1Tbl st_2587 ((A0.setP 0 3).setS 1 1) 2 F 0 d823_tl = true := rfl
private def d823 : DesubTree := BP 2 d823_tl
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 3).setS 1 1) d823 = true := checkDesubTree_branchP_of rfl d823_tl_ok
private def d822_l1 : List DesubTree := d823 :: d822_tl
private theorem d822_l1_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 3) 1 T 1 d822_l1 = true := checkDesubChildren_cons_of d823_ok d822_tl_ok
private def d824 : DesubTree := (DG 1 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 3).setS 1 0) d824 = true := rfl
private def d822_l0 : List DesubTree := d824 :: d822_l1
private theorem d822_l0_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 3) 1 T 0 d822_l0 = true := checkDesubChildren_cons_of d824_ok d822_l1_ok
private def d822 : DesubTree := BS 1 d822_l0
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 3) d822 = true := checkDesubTree_branchS_of rfl d822_l0_ok
private def d819_l3 : List DesubTree := d822 :: d819_l4
private theorem d819_l3_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 3 d819_l3 = true := checkDesubChildren_cons_of d822_ok d819_l4_ok
private def d825_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d825_tl_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 5 d825_tl = true := rfl
private def d826 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 2).setS 1 4) d826 = true := rfl
private def d825_l4 : List DesubTree := d826 :: d825_tl
private theorem d825_l4_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 4 d825_l4 = true := checkDesubChildren_cons_of d826_ok d825_tl_ok
private def d827 : DesubTree := (DG 1 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 2).setS 1 3) d827 = true := rfl
private def d825_l3 : List DesubTree := d827 :: d825_l4
private theorem d825_l3_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 3 d825_l3 = true := checkDesubChildren_cons_of d827_ok d825_l4_ok
private def d828 : DesubTree := (DG 1 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 2).setS 1 2) d828 = true := rfl
private def d825_l2 : List DesubTree := d828 :: d825_l3
private theorem d825_l2_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 2 d825_l2 = true := checkDesubChildren_cons_of d828_ok d825_l3_ok
private def d829 : DesubTree := (DG 1 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 2).setS 1 1) d829 = true := rfl
private def d825_l1 : List DesubTree := d829 :: d825_l2
private theorem d825_l1_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 1 d825_l1 = true := checkDesubChildren_cons_of d829_ok d825_l2_ok
private def d830 : DesubTree := (DG 1 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2587 ((A0.setP 0 2).setS 1 0) d830 = true := rfl
private def d825_l0 : List DesubTree := d830 :: d825_l1
private theorem d825_l0_ok : checkDesubChildren certSigmaS1Tbl st_2587 (A0.setP 0 2) 1 T 0 d825_l0 = true := checkDesubChildren_cons_of d830_ok d825_l1_ok
private def d825 : DesubTree := BS 1 d825_l0
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 2) d825 = true := checkDesubTree_branchS_of rfl d825_l0_ok
private def d819_l2 : List DesubTree := d825 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 2 d819_l2 = true := checkDesubChildren_cons_of d825_ok d819_l3_ok
private def d831 : DesubTree := (DR 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 1) d831 = true := rfl
private def d819_l1 : List DesubTree := d831 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 1 d819_l1 = true := checkDesubChildren_cons_of d831_ok d819_l2_ok
private def d832 : DesubTree := (DR 0)
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2587 (A0.setP 0 0) d832 = true := rfl
private def d819_l0 : List DesubTree := d832 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS1Tbl st_2587 A0 0 F 0 d819_l0 = true := checkDesubChildren_cons_of d832_ok d819_l1_ok
private def d819 : DesubTree := BP 0 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2587 A0 d819 = true := checkDesubTree_branchP_of rfl d819_l0_ok
private theorem st_2587_ok : ∃ st mv, certSigmaS1Tbl.get 2587 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2587) (mv := MD d819) rfl (checkSigmaMove_desub_of rfl d819_ok)

private def st_2588 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d833_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 6 d833_tl = true := rfl
private def d834 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 5) d834 = true := rfl
private def d833_l5 : List DesubTree := d834 :: d833_tl
private theorem d833_l5_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 5 d833_l5 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 4) d835 = true := rfl
private def d833_l4 : List DesubTree := d835 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 4 d833_l4 = true := checkDesubChildren_cons_of d835_ok d833_l5_ok
private def d836_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d836_tl_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 3) 1 T 2 d836_tl = true := rfl
private def d837_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DN (SW 2668 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d837_tl_ok : checkDesubChildren certSigmaS1Tbl st_2588 ((A0.setP 0 3).setS 1 1) 2 F 0 d837_tl = true := rfl
private def d837 : DesubTree := BP 2 d837_tl
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 3).setS 1 1) d837 = true := checkDesubTree_branchP_of rfl d837_tl_ok
private def d836_l1 : List DesubTree := d837 :: d836_tl
private theorem d836_l1_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 3) 1 T 1 d836_l1 = true := checkDesubChildren_cons_of d837_ok d836_tl_ok
private def d838 : DesubTree := (DG 1 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 3).setS 1 0) d838 = true := rfl
private def d836_l0 : List DesubTree := d838 :: d836_l1
private theorem d836_l0_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 3) 1 T 0 d836_l0 = true := checkDesubChildren_cons_of d838_ok d836_l1_ok
private def d836 : DesubTree := BS 1 d836_l0
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 3) d836 = true := checkDesubTree_branchS_of rfl d836_l0_ok
private def d833_l3 : List DesubTree := d836 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 3 d833_l3 = true := checkDesubChildren_cons_of d836_ok d833_l4_ok
private def d839_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d839_tl_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 5 d839_tl = true := rfl
private def d840 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 2).setS 1 4) d840 = true := rfl
private def d839_l4 : List DesubTree := d840 :: d839_tl
private theorem d839_l4_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 4 d839_l4 = true := checkDesubChildren_cons_of d840_ok d839_tl_ok
private def d841 : DesubTree := (DG 1 0)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 2).setS 1 3) d841 = true := rfl
private def d839_l3 : List DesubTree := d841 :: d839_l4
private theorem d839_l3_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 3 d839_l3 = true := checkDesubChildren_cons_of d841_ok d839_l4_ok
private def d842 : DesubTree := (DG 1 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 2).setS 1 2) d842 = true := rfl
private def d839_l2 : List DesubTree := d842 :: d839_l3
private theorem d839_l2_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 2 d839_l2 = true := checkDesubChildren_cons_of d842_ok d839_l3_ok
private def d843 : DesubTree := (DG 1 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 2).setS 1 1) d843 = true := rfl
private def d839_l1 : List DesubTree := d843 :: d839_l2
private theorem d839_l1_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 1 d839_l1 = true := checkDesubChildren_cons_of d843_ok d839_l2_ok
private def d844 : DesubTree := (DG 1 0)
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2588 ((A0.setP 0 2).setS 1 0) d844 = true := rfl
private def d839_l0 : List DesubTree := d844 :: d839_l1
private theorem d839_l0_ok : checkDesubChildren certSigmaS1Tbl st_2588 (A0.setP 0 2) 1 T 0 d839_l0 = true := checkDesubChildren_cons_of d844_ok d839_l1_ok
private def d839 : DesubTree := BS 1 d839_l0
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 2) d839 = true := checkDesubTree_branchS_of rfl d839_l0_ok
private def d833_l2 : List DesubTree := d839 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 2 d833_l2 = true := checkDesubChildren_cons_of d839_ok d833_l3_ok
private def d845 : DesubTree := (DR 0)
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 1) d845 = true := rfl
private def d833_l1 : List DesubTree := d845 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 1 d833_l1 = true := checkDesubChildren_cons_of d845_ok d833_l2_ok
private def d846 : DesubTree := (DR 0)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2588 (A0.setP 0 0) d846 = true := rfl
private def d833_l0 : List DesubTree := d846 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_2588 A0 0 F 0 d833_l0 = true := checkDesubChildren_cons_of d846_ok d833_l1_ok
private def d833 : DesubTree := BP 0 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2588 A0 d833 = true := checkDesubTree_branchP_of rfl d833_l0_ok
private theorem st_2588_ok : ∃ st mv, certSigmaS1Tbl.get 2588 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2588) (mv := MD d833) rfl (checkSigmaMove_desub_of rfl d833_ok)

private def st_2589 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 7)
private def d847_tl : List DesubTree := []
private theorem d847_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 9 d847_tl = true := rfl
private def d848_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d848_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 8) 1 T 1 d848_tl = true := rfl
private def d849_tl : List DesubTree := []
private theorem d849_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 9 d849_tl = true := rfl
private def d850_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d850_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 1 d850_tl = true := rfl
private def d851 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 631 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 632 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2589 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) d851 = true := rfl
private def d850_l0 : List DesubTree := d851 :: d850_tl
private theorem d850_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 0 d850_l0 = true := checkDesubChildren_cons_of d851_ok d850_tl_ok
private def d850 : DesubTree := BS 0 d850_l0
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 8) d850 = true := checkDesubTree_branchS_of rfl d850_l0_ok
private def d849_l8 : List DesubTree := d850 :: d849_tl
private theorem d849_l8_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 8 d849_l8 = true := checkDesubChildren_cons_of d850_ok d849_tl_ok
private def d852 : DesubTree := (DG 5 1)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 7) d852 = true := rfl
private def d849_l7 : List DesubTree := d852 :: d849_l8
private theorem d849_l7_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 7 d849_l7 = true := checkDesubChildren_cons_of d852_ok d849_l8_ok
private def d853 : DesubTree := (DG 5 1)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 6) d853 = true := rfl
private def d849_l6 : List DesubTree := d853 :: d849_l7
private theorem d849_l6_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 6 d849_l6 = true := checkDesubChildren_cons_of d853_ok d849_l7_ok
private def d854_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 1 d854_tl = true := rfl
private def d855 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 630 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 631 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2589 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) d855 = true := rfl
private def d854_l0 : List DesubTree := d855 :: d854_tl
private theorem d854_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 0 d854_l0 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d854 : DesubTree := BS 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 5) d854 = true := checkDesubTree_branchS_of rfl d854_l0_ok
private def d849_l5 : List DesubTree := d854 :: d849_l6
private theorem d849_l5_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 5 d849_l5 = true := checkDesubChildren_cons_of d854_ok d849_l6_ok
private def d856 : DesubTree := (DG 5 1)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 4) d856 = true := rfl
private def d849_l4 : List DesubTree := d856 :: d849_l5
private theorem d849_l4_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 4 d849_l4 = true := checkDesubChildren_cons_of d856_ok d849_l5_ok
private def d857 : DesubTree := (DG 5 1)
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 3) d857 = true := rfl
private def d849_l3 : List DesubTree := d857 :: d849_l4
private theorem d849_l3_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 3 d849_l3 = true := checkDesubChildren_cons_of d857_ok d849_l4_ok
private def d858 : DesubTree := (DG 5 1)
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 2) d858 = true := rfl
private def d849_l2 : List DesubTree := d858 :: d849_l3
private theorem d849_l2_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 2 d849_l2 = true := checkDesubChildren_cons_of d858_ok d849_l3_ok
private def d859 : DesubTree := (DG 5 1)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 1) d859 = true := rfl
private def d849_l1 : List DesubTree := d859 :: d849_l2
private theorem d849_l1_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 1 d849_l1 = true := checkDesubChildren_cons_of d859_ok d849_l2_ok
private def d860 : DesubTree := (DG 5 1)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 8).setS 1 0).setP 2 0) d860 = true := rfl
private def d849_l0 : List DesubTree := d860 :: d849_l1
private theorem d849_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) 2 F 0 d849_l0 = true := checkDesubChildren_cons_of d860_ok d849_l1_ok
private def d849 : DesubTree := BP 2 d849_l0
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 8).setS 1 0) d849 = true := checkDesubTree_branchP_of rfl d849_l0_ok
private def d848_l0 : List DesubTree := d849 :: d848_tl
private theorem d848_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 8) 1 T 0 d848_l0 = true := checkDesubChildren_cons_of d849_ok d848_tl_ok
private def d848 : DesubTree := BS 1 d848_l0
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 8) d848 = true := checkDesubTree_branchS_of rfl d848_l0_ok
private def d847_l8 : List DesubTree := d848 :: d847_tl
private theorem d847_l8_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 8 d847_l8 = true := checkDesubChildren_cons_of d848_ok d847_tl_ok
private def d861 : DesubTree := (DR 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 7) d861 = true := rfl
private def d847_l7 : List DesubTree := d861 :: d847_l8
private theorem d847_l7_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 7 d847_l7 = true := checkDesubChildren_cons_of d861_ok d847_l8_ok
private def d862 : DesubTree := (DR 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 6) d862 = true := rfl
private def d847_l6 : List DesubTree := d862 :: d847_l7
private theorem d847_l6_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 6 d847_l6 = true := checkDesubChildren_cons_of d862_ok d847_l7_ok
private def d863_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d863_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 5) 1 T 1 d863_tl = true := rfl
private def d864_tl : List DesubTree := []
private theorem d864_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 9 d864_tl = true := rfl
private def d865_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d865_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 1 d865_tl = true := rfl
private def d866 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 630 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 631 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2589 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) d866 = true := rfl
private def d865_l0 : List DesubTree := d866 :: d865_tl
private theorem d865_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 0 d865_l0 = true := checkDesubChildren_cons_of d866_ok d865_tl_ok
private def d865 : DesubTree := BS 0 d865_l0
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 8) d865 = true := checkDesubTree_branchS_of rfl d865_l0_ok
private def d864_l8 : List DesubTree := d865 :: d864_tl
private theorem d864_l8_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 8 d864_l8 = true := checkDesubChildren_cons_of d865_ok d864_tl_ok
private def d867 : DesubTree := (DG 5 1)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 7) d867 = true := rfl
private def d864_l7 : List DesubTree := d867 :: d864_l8
private theorem d864_l7_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 7 d864_l7 = true := checkDesubChildren_cons_of d867_ok d864_l8_ok
private def d868 : DesubTree := (DG 5 1)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 6) d868 = true := rfl
private def d864_l6 : List DesubTree := d868 :: d864_l7
private theorem d864_l6_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 6 d864_l6 = true := checkDesubChildren_cons_of d868_ok d864_l7_ok
private def d869_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d869_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 1 d869_tl = true := rfl
private def d870 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 629 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 630 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2589 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) d870 = true := rfl
private def d869_l0 : List DesubTree := d870 :: d869_tl
private theorem d869_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 0 d869_l0 = true := checkDesubChildren_cons_of d870_ok d869_tl_ok
private def d869 : DesubTree := BS 0 d869_l0
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 5) d869 = true := checkDesubTree_branchS_of rfl d869_l0_ok
private def d864_l5 : List DesubTree := d869 :: d864_l6
private theorem d864_l5_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 5 d864_l5 = true := checkDesubChildren_cons_of d869_ok d864_l6_ok
private def d871 : DesubTree := (DG 5 1)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 4) d871 = true := rfl
private def d864_l4 : List DesubTree := d871 :: d864_l5
private theorem d864_l4_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 4 d864_l4 = true := checkDesubChildren_cons_of d871_ok d864_l5_ok
private def d872 : DesubTree := (DG 5 1)
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 3) d872 = true := rfl
private def d864_l3 : List DesubTree := d872 :: d864_l4
private theorem d864_l3_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 3 d864_l3 = true := checkDesubChildren_cons_of d872_ok d864_l4_ok
private def d873 : DesubTree := (DG 5 1)
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 2) d873 = true := rfl
private def d864_l2 : List DesubTree := d873 :: d864_l3
private theorem d864_l2_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 2 d864_l2 = true := checkDesubChildren_cons_of d873_ok d864_l3_ok
private def d874 : DesubTree := (DG 5 1)
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 1) d874 = true := rfl
private def d864_l1 : List DesubTree := d874 :: d864_l2
private theorem d864_l1_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 1 d864_l1 = true := checkDesubChildren_cons_of d874_ok d864_l2_ok
private def d875 : DesubTree := (DG 5 1)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2589 (((A0.setP 0 5).setS 1 0).setP 2 0) d875 = true := rfl
private def d864_l0 : List DesubTree := d875 :: d864_l1
private theorem d864_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) 2 F 0 d864_l0 = true := checkDesubChildren_cons_of d875_ok d864_l1_ok
private def d864 : DesubTree := BP 2 d864_l0
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 5).setS 1 0) d864 = true := checkDesubTree_branchP_of rfl d864_l0_ok
private def d863_l0 : List DesubTree := d864 :: d863_tl
private theorem d863_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 5) 1 T 0 d863_l0 = true := checkDesubChildren_cons_of d864_ok d863_tl_ok
private def d863 : DesubTree := BS 1 d863_l0
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 5) d863 = true := checkDesubTree_branchS_of rfl d863_l0_ok
private def d847_l5 : List DesubTree := d863 :: d847_l6
private theorem d847_l5_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 5 d847_l5 = true := checkDesubChildren_cons_of d863_ok d847_l6_ok
private def d876 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 4) d876 = true := rfl
private def d847_l4 : List DesubTree := d876 :: d847_l5
private theorem d847_l4_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 4 d847_l4 = true := checkDesubChildren_cons_of d876_ok d847_l5_ok
private def d877 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 3) d877 = true := rfl
private def d847_l3 : List DesubTree := d877 :: d847_l4
private theorem d847_l3_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 3 d847_l3 = true := checkDesubChildren_cons_of d877_ok d847_l4_ok
private def d878_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 5 d878_tl = true := rfl
private def d879 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 2).setS 1 4) d879 = true := rfl
private def d878_l4 : List DesubTree := d879 :: d878_tl
private theorem d878_l4_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 4 d878_l4 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d880 : DesubTree := (DG 1 0)
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 2).setS 1 3) d880 = true := rfl
private def d878_l3 : List DesubTree := d880 :: d878_l4
private theorem d878_l3_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 3 d878_l3 = true := checkDesubChildren_cons_of d880_ok d878_l4_ok
private def d881 : DesubTree := (DG 1 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 2).setS 1 2) d881 = true := rfl
private def d878_l2 : List DesubTree := d881 :: d878_l3
private theorem d878_l2_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 2 d878_l2 = true := checkDesubChildren_cons_of d881_ok d878_l3_ok
private def d882 : DesubTree := (DG 1 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 2).setS 1 1) d882 = true := rfl
private def d878_l1 : List DesubTree := d882 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 1 d878_l1 = true := checkDesubChildren_cons_of d882_ok d878_l2_ok
private def d883 : DesubTree := (DG 1 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2589 ((A0.setP 0 2).setS 1 0) d883 = true := rfl
private def d878_l0 : List DesubTree := d883 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 (A0.setP 0 2) 1 T 0 d878_l0 = true := checkDesubChildren_cons_of d883_ok d878_l1_ok
private def d878 : DesubTree := BS 1 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 2) d878 = true := checkDesubTree_branchS_of rfl d878_l0_ok
private def d847_l2 : List DesubTree := d878 :: d847_l3
private theorem d847_l2_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 2 d847_l2 = true := checkDesubChildren_cons_of d878_ok d847_l3_ok
private def d884 : DesubTree := (DR 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 1) d884 = true := rfl
private def d847_l1 : List DesubTree := d884 :: d847_l2
private theorem d847_l1_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 1 d847_l1 = true := checkDesubChildren_cons_of d884_ok d847_l2_ok
private def d885 : DesubTree := (DR 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_2589 (A0.setP 0 0) d885 = true := rfl
private def d847_l0 : List DesubTree := d885 :: d847_l1
private theorem d847_l0_ok : checkDesubChildren certSigmaS1Tbl st_2589 A0 0 F 0 d847_l0 = true := checkDesubChildren_cons_of d885_ok d847_l1_ok
private def d847 : DesubTree := BP 0 d847_l0
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2589 A0 d847 = true := checkDesubTree_branchP_of rfl d847_l0_ok
private theorem st_2589_ok : ∃ st mv, certSigmaS1Tbl.get 2589 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2589) (mv := MD d847) rfl (checkSigmaMove_desub_of rfl d847_ok)

private def st_2590 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 7)
private def d886_tl : List DesubTree := []
private theorem d886_tl_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 9 d886_tl = true := rfl
private def d887_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d887_tl_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 8) 1 T 1 d887_tl = true := rfl
private def d888_tl : List DesubTree := [(DG 5 1),(DG 5 1),(BS 0 [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 633 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d888_tl_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 6 d888_tl = true := rfl
private def d889 : DesubTree := (BS 0 [(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(BS 2 [(DG 8 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 5) d889 = true := rfl
private def d888_l5 : List DesubTree := d889 :: d888_tl
private theorem d888_l5_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 5 d888_l5 = true := checkDesubChildren_cons_of d889_ok d888_tl_ok
private def d890 : DesubTree := (DG 5 1)
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 4) d890 = true := rfl
private def d888_l4 : List DesubTree := d890 :: d888_l5
private theorem d888_l4_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 4 d888_l4 = true := checkDesubChildren_cons_of d890_ok d888_l5_ok
private def d891 : DesubTree := (DG 5 1)
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 3) d891 = true := rfl
private def d888_l3 : List DesubTree := d891 :: d888_l4
private theorem d888_l3_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 3 d888_l3 = true := checkDesubChildren_cons_of d891_ok d888_l4_ok
private def d892 : DesubTree := (DG 5 1)
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 2) d892 = true := rfl
private def d888_l2 : List DesubTree := d892 :: d888_l3
private theorem d888_l2_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 2 d888_l2 = true := checkDesubChildren_cons_of d892_ok d888_l3_ok
private def d893 : DesubTree := (DG 5 1)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 1) d893 = true := rfl
private def d888_l1 : List DesubTree := d893 :: d888_l2
private theorem d888_l1_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 1 d888_l1 = true := checkDesubChildren_cons_of d893_ok d888_l2_ok
private def d894 : DesubTree := (DG 5 1)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_2590 (((A0.setP 0 8).setS 1 0).setP 2 0) d894 = true := rfl
private def d888_l0 : List DesubTree := d894 :: d888_l1
private theorem d888_l0_ok : checkDesubChildren certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) 2 F 0 d888_l0 = true := checkDesubChildren_cons_of d894_ok d888_l1_ok
private def d888 : DesubTree := BP 2 d888_l0
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 8).setS 1 0) d888 = true := checkDesubTree_branchP_of rfl d888_l0_ok
private def d887_l0 : List DesubTree := d888 :: d887_tl
private theorem d887_l0_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 8) 1 T 0 d887_l0 = true := checkDesubChildren_cons_of d888_ok d887_tl_ok
private def d887 : DesubTree := BS 1 d887_l0
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 8) d887 = true := checkDesubTree_branchS_of rfl d887_l0_ok
private def d886_l8 : List DesubTree := d887 :: d886_tl
private theorem d886_l8_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 8 d886_l8 = true := checkDesubChildren_cons_of d887_ok d886_tl_ok
private def d895 : DesubTree := (DR 0)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 7) d895 = true := rfl
private def d886_l7 : List DesubTree := d895 :: d886_l8
private theorem d886_l7_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 7 d886_l7 = true := checkDesubChildren_cons_of d895_ok d886_l8_ok
private def d896 : DesubTree := (DR 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 6) d896 = true := rfl
private def d886_l6 : List DesubTree := d896 :: d886_l7
private theorem d886_l6_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 6 d886_l6 = true := checkDesubChildren_cons_of d896_ok d886_l7_ok
private def d897 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 5) d897 = true := rfl
private def d886_l5 : List DesubTree := d897 :: d886_l6
private theorem d886_l5_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 5 d886_l5 = true := checkDesubChildren_cons_of d897_ok d886_l6_ok
private def d898 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 4) d898 = true := rfl
private def d886_l4 : List DesubTree := d898 :: d886_l5
private theorem d886_l4_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 4 d886_l4 = true := checkDesubChildren_cons_of d898_ok d886_l5_ok
private def d899 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 3) d899 = true := rfl
private def d886_l3 : List DesubTree := d899 :: d886_l4
private theorem d886_l3_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 3 d886_l3 = true := checkDesubChildren_cons_of d899_ok d886_l4_ok
private def d900_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 5 d900_tl = true := rfl
private def d901 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 2).setS 1 4) d901 = true := rfl
private def d900_l4 : List DesubTree := d901 :: d900_tl
private theorem d900_l4_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 4 d900_l4 = true := checkDesubChildren_cons_of d901_ok d900_tl_ok
private def d902 : DesubTree := (DG 1 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 2).setS 1 3) d902 = true := rfl
private def d900_l3 : List DesubTree := d902 :: d900_l4
private theorem d900_l3_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 3 d900_l3 = true := checkDesubChildren_cons_of d902_ok d900_l4_ok
private def d903 : DesubTree := (DG 1 0)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 2).setS 1 2) d903 = true := rfl
private def d900_l2 : List DesubTree := d903 :: d900_l3
private theorem d900_l2_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 2 d900_l2 = true := checkDesubChildren_cons_of d903_ok d900_l3_ok
private def d904 : DesubTree := (DG 1 0)
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 2).setS 1 1) d904 = true := rfl
private def d900_l1 : List DesubTree := d904 :: d900_l2
private theorem d900_l1_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 1 d900_l1 = true := checkDesubChildren_cons_of d904_ok d900_l2_ok
private def d905 : DesubTree := (DG 1 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_2590 ((A0.setP 0 2).setS 1 0) d905 = true := rfl
private def d900_l0 : List DesubTree := d905 :: d900_l1
private theorem d900_l0_ok : checkDesubChildren certSigmaS1Tbl st_2590 (A0.setP 0 2) 1 T 0 d900_l0 = true := checkDesubChildren_cons_of d905_ok d900_l1_ok
private def d900 : DesubTree := BS 1 d900_l0
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 2) d900 = true := checkDesubTree_branchS_of rfl d900_l0_ok
private def d886_l2 : List DesubTree := d900 :: d886_l3
private theorem d886_l2_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 2 d886_l2 = true := checkDesubChildren_cons_of d900_ok d886_l3_ok
private def d906 : DesubTree := (DR 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 1) d906 = true := rfl
private def d886_l1 : List DesubTree := d906 :: d886_l2
private theorem d886_l1_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 1 d886_l1 = true := checkDesubChildren_cons_of d906_ok d886_l2_ok
private def d907 : DesubTree := (DR 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_2590 (A0.setP 0 0) d907 = true := rfl
private def d886_l0 : List DesubTree := d907 :: d886_l1
private theorem d886_l0_ok : checkDesubChildren certSigmaS1Tbl st_2590 A0 0 F 0 d886_l0 = true := checkDesubChildren_cons_of d907_ok d886_l1_ok
private def d886 : DesubTree := BP 0 d886_l0
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_2590 A0 d886 = true := checkDesubTree_branchP_of rfl d886_l0_ok
private theorem st_2590_ok : ∃ st mv, certSigmaS1Tbl.get 2590 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2590) (mv := MD d886) rfl (checkSigmaMove_desub_of rfl d886_ok)

theorem sigmaS1P36_ok :
    ∀ i, 2500 ≤ i → i < 2591 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2544
  · 
    by_cases h1 : i < 2522
    · 
      by_cases h2 : i < 2511
      · 
        by_cases h3 : i < 2505
        · 
          by_cases h4 : i < 2502
          · 
            by_cases h5 : i < 2501
            · exact (by omega : 2500 = i) ▸ st_2500_ok
            · exact (by omega : 2501 = i) ▸ st_2501_ok
          · 
            by_cases h6 : i < 2503
            · exact (by omega : 2502 = i) ▸ st_2502_ok
            · 
              by_cases h7 : i < 2504
              · exact (by omega : 2503 = i) ▸ st_2503_ok
              · exact (by omega : 2504 = i) ▸ st_2504_ok
        · 
          by_cases h8 : i < 2508
          · 
            by_cases h9 : i < 2506
            · exact (by omega : 2505 = i) ▸ st_2505_ok
            · 
              by_cases h10 : i < 2507
              · exact (by omega : 2506 = i) ▸ st_2506_ok
              · exact (by omega : 2507 = i) ▸ st_2507_ok
          · 
            by_cases h11 : i < 2509
            · exact (by omega : 2508 = i) ▸ st_2508_ok
            · 
              by_cases h12 : i < 2510
              · exact (by omega : 2509 = i) ▸ st_2509_ok
              · exact (by omega : 2510 = i) ▸ st_2510_ok
      · 
        by_cases h13 : i < 2516
        · 
          by_cases h14 : i < 2513
          · 
            by_cases h15 : i < 2512
            · exact (by omega : 2511 = i) ▸ st_2511_ok
            · exact (by omega : 2512 = i) ▸ st_2512_ok
          · 
            by_cases h16 : i < 2514
            · exact (by omega : 2513 = i) ▸ st_2513_ok
            · 
              by_cases h17 : i < 2515
              · exact (by omega : 2514 = i) ▸ st_2514_ok
              · exact (by omega : 2515 = i) ▸ st_2515_ok
        · 
          by_cases h18 : i < 2519
          · 
            by_cases h19 : i < 2517
            · exact (by omega : 2516 = i) ▸ st_2516_ok
            · 
              by_cases h20 : i < 2518
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2518; omega)
              · exact (by omega : 2518 = i) ▸ st_2518_ok
          · 
            by_cases h21 : i < 2520
            · exact (by omega : 2519 = i) ▸ st_2519_ok
            · 
              by_cases h22 : i < 2521
              · exact (by omega : 2520 = i) ▸ st_2520_ok
              · exact (by omega : 2521 = i) ▸ st_2521_ok
    · 
      by_cases h23 : i < 2533
      · 
        by_cases h24 : i < 2527
        · 
          by_cases h25 : i < 2524
          · 
            by_cases h26 : i < 2523
            · exact (by omega : 2522 = i) ▸ st_2522_ok
            · exact (by omega : 2523 = i) ▸ st_2523_ok
          · 
            by_cases h27 : i < 2525
            · exact (by omega : 2524 = i) ▸ st_2524_ok
            · 
              by_cases h28 : i < 2526
              · exact (by omega : 2525 = i) ▸ st_2525_ok
              · exact (by omega : 2526 = i) ▸ st_2526_ok
        · 
          by_cases h29 : i < 2530
          · 
            by_cases h30 : i < 2528
            · exact (by omega : 2527 = i) ▸ st_2527_ok
            · 
              by_cases h31 : i < 2529
              · exact (by omega : 2528 = i) ▸ st_2528_ok
              · exact (by omega : 2529 = i) ▸ st_2529_ok
          · 
            by_cases h32 : i < 2531
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2531; omega)
            · 
              by_cases h33 : i < 2532
              · exact (by omega : 2531 = i) ▸ st_2531_ok
              · exact (by omega : 2532 = i) ▸ st_2532_ok
      · 
        by_cases h34 : i < 2538
        · 
          by_cases h35 : i < 2535
          · 
            by_cases h36 : i < 2534
            · exact (by omega : 2533 = i) ▸ st_2533_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2535; omega)
          · 
            by_cases h37 : i < 2536
            · exact (by omega : 2535 = i) ▸ st_2535_ok
            · 
              by_cases h38 : i < 2537
              · exact (by omega : 2536 = i) ▸ st_2536_ok
              · exact (by omega : 2537 = i) ▸ st_2537_ok
        · 
          by_cases h39 : i < 2541
          · 
            by_cases h40 : i < 2539
            · exact (by omega : 2538 = i) ▸ st_2538_ok
            · 
              by_cases h41 : i < 2540
              · exact (by omega : 2539 = i) ▸ st_2539_ok
              · exact (by omega : 2540 = i) ▸ st_2540_ok
          · 
            by_cases h42 : i < 2542
            · exact (by omega : 2541 = i) ▸ st_2541_ok
            · 
              by_cases h43 : i < 2543
              · exact (by omega : 2542 = i) ▸ st_2542_ok
              · exact (by omega : 2543 = i) ▸ st_2543_ok
  · 
    by_cases h44 : i < 2567
    · 
      by_cases h45 : i < 2556
      · 
        by_cases h46 : i < 2550
        · 
          by_cases h47 : i < 2546
          · 
            by_cases h48 : i < 2545
            · exact (by omega : 2544 = i) ▸ st_2544_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2546; omega)
          · 
            by_cases h49 : i < 2547
            · exact (by omega : 2546 = i) ▸ st_2546_ok
            · 
              by_cases h50 : i < 2548
              · exact (by omega : 2547 = i) ▸ st_2547_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2550; omega)
        · 
          by_cases h51 : i < 2553
          · 
            by_cases h52 : i < 2551
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2551; omega)
            · 
              by_cases h53 : i < 2552
              · exact (by omega : 2551 = i) ▸ st_2551_ok
              · exact (by omega : 2552 = i) ▸ st_2552_ok
          · 
            by_cases h54 : i < 2554
            · exact (by omega : 2553 = i) ▸ st_2553_ok
            · 
              by_cases h55 : i < 2555
              · exact (by omega : 2554 = i) ▸ st_2554_ok
              · exact (by omega : 2555 = i) ▸ st_2555_ok
      · 
        by_cases h56 : i < 2561
        · 
          by_cases h57 : i < 2558
          · 
            by_cases h58 : i < 2557
            · exact (by omega : 2556 = i) ▸ st_2556_ok
            · exact (by omega : 2557 = i) ▸ st_2557_ok
          · 
            by_cases h59 : i < 2559
            · exact (by omega : 2558 = i) ▸ st_2558_ok
            · 
              by_cases h60 : i < 2560
              · exact (by omega : 2559 = i) ▸ st_2559_ok
              · exact (by omega : 2560 = i) ▸ st_2560_ok
        · 
          by_cases h61 : i < 2564
          · 
            by_cases h62 : i < 2562
            · exact (by omega : 2561 = i) ▸ st_2561_ok
            · 
              by_cases h63 : i < 2563
              · exact (by omega : 2562 = i) ▸ st_2562_ok
              · exact (by omega : 2563 = i) ▸ st_2563_ok
          · 
            by_cases h64 : i < 2565
            · exact (by omega : 2564 = i) ▸ st_2564_ok
            · 
              by_cases h65 : i < 2566
              · exact (by omega : 2565 = i) ▸ st_2565_ok
              · exact (by omega : 2566 = i) ▸ st_2566_ok
    · 
      by_cases h66 : i < 2579
      · 
        by_cases h67 : i < 2572
        · 
          by_cases h68 : i < 2569
          · 
            by_cases h69 : i < 2568
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2568; omega)
            · exact (by omega : 2568 = i) ▸ st_2568_ok
          · 
            by_cases h70 : i < 2570
            · exact (by omega : 2569 = i) ▸ st_2569_ok
            · 
              by_cases h71 : i < 2571
              · exact (by omega : 2570 = i) ▸ st_2570_ok
              · exact (by omega : 2571 = i) ▸ st_2571_ok
        · 
          by_cases h72 : i < 2576
          · 
            by_cases h73 : i < 2574
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2574; omega)
            · 
              by_cases h74 : i < 2575
              · exact (by omega : 2574 = i) ▸ st_2574_ok
              · exact (by omega : 2575 = i) ▸ st_2575_ok
          · 
            by_cases h75 : i < 2577
            · exact (by omega : 2576 = i) ▸ st_2576_ok
            · 
              by_cases h76 : i < 2578
              · exact (by omega : 2577 = i) ▸ st_2577_ok
              · exact (by omega : 2578 = i) ▸ st_2578_ok
      · 
        by_cases h77 : i < 2585
        · 
          by_cases h78 : i < 2581
          · 
            by_cases h79 : i < 2580
            · exact (by omega : 2579 = i) ▸ st_2579_ok
            · exact (by omega : 2580 = i) ▸ st_2580_ok
          · 
            by_cases h80 : i < 2583
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2583; omega)
            · 
              by_cases h81 : i < 2584
              · exact (by omega : 2583 = i) ▸ st_2583_ok
              · exact (by omega : 2584 = i) ▸ st_2584_ok
        · 
          by_cases h82 : i < 2588
          · 
            by_cases h83 : i < 2586
            · exact (by omega : 2585 = i) ▸ st_2585_ok
            · 
              by_cases h84 : i < 2587
              · exact (by omega : 2586 = i) ▸ st_2586_ok
              · exact (by omega : 2587 = i) ▸ st_2587_ok
          · 
            by_cases h85 : i < 2589
            · exact (by omega : 2588 = i) ▸ st_2588_ok
            · 
              by_cases h86 : i < 2590
              · exact (by omega : 2589 = i) ▸ st_2589_ok
              · exact (by omega : 2590 = i) ▸ st_2590_ok

end SigmaS1P36

end XYXAvoid
