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
# Pure-Kernel `W_sigma` Verification Part 35 for `S1` (states 2416..2499)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P35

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

private def st_2416 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d0_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 7 d0_tl = true := rfl
private def d1 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 6) d1 = true := rfl
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DR 0)
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 5) d2 = true := rfl
private def d0_l5 : List DesubTree := d2 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d2_ok d0_l6_ok
private def d3 : DesubTree := (DR 0)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 4) d3 = true := rfl
private def d0_l4 : List DesubTree := d3 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d3_ok d0_l5_ok
private def d4 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 3) d4 = true := rfl
private def d0_l3 : List DesubTree := d4 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d4_ok d0_l4_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 2) d5 = true := rfl
private def d0_l2 : List DesubTree := d5 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d5_ok d0_l3_ok
private def d6_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d6_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 6 d6_tl = true := rfl
private def d7 : DesubTree := (DG 1 0)
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 5) d7 = true := rfl
private def d6_l5 : List DesubTree := d7 :: d6_tl
private theorem d6_l5_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 5 d6_l5 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d8 : DesubTree := (DG 1 0)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 4) d8 = true := rfl
private def d6_l4 : List DesubTree := d8 :: d6_l5
private theorem d6_l4_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 4 d6_l4 = true := checkDesubChildren_cons_of d8_ok d6_l5_ok
private def d9 : DesubTree := (DG 1 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 3) d9 = true := rfl
private def d6_l3 : List DesubTree := d9 :: d6_l4
private theorem d6_l3_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 3 d6_l3 = true := checkDesubChildren_cons_of d9_ok d6_l4_ok
private def d10 : DesubTree := (DG 1 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 2) d10 = true := rfl
private def d6_l2 : List DesubTree := d10 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 2 d6_l2 = true := checkDesubChildren_cons_of d10_ok d6_l3_ok
private def d11 : DesubTree := (DG 1 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 1) d11 = true := rfl
private def d6_l1 : List DesubTree := d11 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 1 d6_l1 = true := checkDesubChildren_cons_of d11_ok d6_l2_ok
private def d12 : DesubTree := (DG 1 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 1).setS 1 0) d12 = true := rfl
private def d6_l0 : List DesubTree := d12 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 1) 1 T 0 d6_l0 = true := checkDesubChildren_cons_of d12_ok d6_l1_ok
private def d6 : DesubTree := BS 1 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 1) d6 = true := checkDesubTree_branchS_of rfl d6_l0_ok
private def d0_l1 : List DesubTree := d6 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d6_ok d0_l2_ok
private def d13_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d13_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 6 d13_tl = true := rfl
private def d14_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d14_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 5) 2 F 1 d14_tl = true := rfl
private def d15_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d15_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d15_tl = true := rfl
private def d16 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d16 = true := rfl
private def d15_l3 : List DesubTree := d16 :: d15_tl
private theorem d15_l3_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d15_l3 = true := checkDesubChildren_cons_of d16_ok d15_tl_ok
private def d17 : DesubTree := (DG 0 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d17 = true := rfl
private def d15_l2 : List DesubTree := d17 :: d15_l3
private theorem d15_l2_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d15_l2 = true := checkDesubChildren_cons_of d17_ok d15_l3_ok
private def d18 : DesubTree := (DG 0 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d18 = true := rfl
private def d15_l1 : List DesubTree := d18 :: d15_l2
private theorem d15_l1_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d15_l1 = true := checkDesubChildren_cons_of d18_ok d15_l2_ok
private def d19 : DesubTree := (DG 0 0)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d19 = true := rfl
private def d15_l0 : List DesubTree := d19 :: d15_l1
private theorem d15_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d15_l0 = true := checkDesubChildren_cons_of d19_ok d15_l1_ok
private def d15 : DesubTree := BS 0 d15_l0
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 5).setP 2 0) d15 = true := checkDesubTree_branchS_of rfl d15_l0_ok
private def d14_l0 : List DesubTree := d15 :: d14_tl
private theorem d14_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 5) 2 F 0 d14_l0 = true := checkDesubChildren_cons_of d15_ok d14_tl_ok
private def d14 : DesubTree := BP 2 d14_l0
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 5) d14 = true := checkDesubTree_branchP_of rfl d14_l0_ok
private def d13_l5 : List DesubTree := d14 :: d13_tl
private theorem d13_l5_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 5 d13_l5 = true := checkDesubChildren_cons_of d14_ok d13_tl_ok
private def d20 : DesubTree := (DG 1 0)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 4) d20 = true := rfl
private def d13_l4 : List DesubTree := d20 :: d13_l5
private theorem d13_l4_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 4 d13_l4 = true := checkDesubChildren_cons_of d20_ok d13_l5_ok
private def d21_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d21_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 3) 2 F 1 d21_tl = true := rfl
private def d22_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d22_tl_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d22_tl = true := rfl
private def d23 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d23 = true := rfl
private def d22_l3 : List DesubTree := d23 :: d22_tl
private theorem d22_l3_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d22_l3 = true := checkDesubChildren_cons_of d23_ok d22_tl_ok
private def d24 : DesubTree := (DG 0 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d24 = true := rfl
private def d22_l2 : List DesubTree := d24 :: d22_l3
private theorem d22_l2_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d22_l2 = true := checkDesubChildren_cons_of d24_ok d22_l3_ok
private def d25 : DesubTree := (DG 0 0)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d25 = true := rfl
private def d22_l1 : List DesubTree := d25 :: d22_l2
private theorem d22_l1_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d22_l1 = true := checkDesubChildren_cons_of d25_ok d22_l2_ok
private def d26 : DesubTree := (DG 0 0)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2416 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d26 = true := rfl
private def d22_l0 : List DesubTree := d26 :: d22_l1
private theorem d22_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d22_l0 = true := checkDesubChildren_cons_of d26_ok d22_l1_ok
private def d22 : DesubTree := BS 0 d22_l0
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2416 (((A0.setP 0 0).setS 1 3).setP 2 0) d22 = true := checkDesubTree_branchS_of rfl d22_l0_ok
private def d21_l0 : List DesubTree := d22 :: d21_tl
private theorem d21_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 3) 2 F 0 d21_l0 = true := checkDesubChildren_cons_of d22_ok d21_tl_ok
private def d21 : DesubTree := BP 2 d21_l0
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 3) d21 = true := checkDesubTree_branchP_of rfl d21_l0_ok
private def d13_l3 : List DesubTree := d21 :: d13_l4
private theorem d13_l3_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 3 d13_l3 = true := checkDesubChildren_cons_of d21_ok d13_l4_ok
private def d27 : DesubTree := (DG 1 0)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 2) d27 = true := rfl
private def d13_l2 : List DesubTree := d27 :: d13_l3
private theorem d13_l2_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 2 d13_l2 = true := checkDesubChildren_cons_of d27_ok d13_l3_ok
private def d28 : DesubTree := (DG 1 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 1) d28 = true := rfl
private def d13_l1 : List DesubTree := d28 :: d13_l2
private theorem d13_l1_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 1 d13_l1 = true := checkDesubChildren_cons_of d28_ok d13_l2_ok
private def d29 : DesubTree := (DG 1 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2416 ((A0.setP 0 0).setS 1 0) d29 = true := rfl
private def d13_l0 : List DesubTree := d29 :: d13_l1
private theorem d13_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 (A0.setP 0 0) 1 T 0 d13_l0 = true := checkDesubChildren_cons_of d29_ok d13_l1_ok
private def d13 : DesubTree := BS 1 d13_l0
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2416 (A0.setP 0 0) d13 = true := checkDesubTree_branchS_of rfl d13_l0_ok
private def d0_l0 : List DesubTree := d13 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_2416 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d13_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2416 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_2416_ok : ∃ st mv, certSigmaS1Tbl.get 2416 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2416) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_2417 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d30_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d30_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 7 d30_tl = true := rfl
private def d31 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 6) d31 = true := rfl
private def d30_l6 : List DesubTree := d31 :: d30_tl
private theorem d30_l6_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 6 d30_l6 = true := checkDesubChildren_cons_of d31_ok d30_tl_ok
private def d32 : DesubTree := (DR 0)
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 5) d32 = true := rfl
private def d30_l5 : List DesubTree := d32 :: d30_l6
private theorem d30_l5_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 5 d30_l5 = true := checkDesubChildren_cons_of d32_ok d30_l6_ok
private def d33 : DesubTree := (DR 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 4) d33 = true := rfl
private def d30_l4 : List DesubTree := d33 :: d30_l5
private theorem d30_l4_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 4 d30_l4 = true := checkDesubChildren_cons_of d33_ok d30_l5_ok
private def d34 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 3) d34 = true := rfl
private def d30_l3 : List DesubTree := d34 :: d30_l4
private theorem d30_l3_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 3 d30_l3 = true := checkDesubChildren_cons_of d34_ok d30_l4_ok
private def d35 : DesubTree := (DR 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 2) d35 = true := rfl
private def d30_l2 : List DesubTree := d35 :: d30_l3
private theorem d30_l2_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 2 d30_l2 = true := checkDesubChildren_cons_of d35_ok d30_l3_ok
private def d36_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d36_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 6 d36_tl = true := rfl
private def d37 : DesubTree := (DG 1 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 5) d37 = true := rfl
private def d36_l5 : List DesubTree := d37 :: d36_tl
private theorem d36_l5_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 5 d36_l5 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d38 : DesubTree := (DG 1 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 4) d38 = true := rfl
private def d36_l4 : List DesubTree := d38 :: d36_l5
private theorem d36_l4_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 4 d36_l4 = true := checkDesubChildren_cons_of d38_ok d36_l5_ok
private def d39 : DesubTree := (DG 1 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 3) d39 = true := rfl
private def d36_l3 : List DesubTree := d39 :: d36_l4
private theorem d36_l3_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 3 d36_l3 = true := checkDesubChildren_cons_of d39_ok d36_l4_ok
private def d40 : DesubTree := (DG 1 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 2) d40 = true := rfl
private def d36_l2 : List DesubTree := d40 :: d36_l3
private theorem d36_l2_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 2 d36_l2 = true := checkDesubChildren_cons_of d40_ok d36_l3_ok
private def d41 : DesubTree := (DG 1 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 1) d41 = true := rfl
private def d36_l1 : List DesubTree := d41 :: d36_l2
private theorem d36_l1_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 1 d36_l1 = true := checkDesubChildren_cons_of d41_ok d36_l2_ok
private def d42 : DesubTree := (DG 1 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 1).setS 1 0) d42 = true := rfl
private def d36_l0 : List DesubTree := d42 :: d36_l1
private theorem d36_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 1) 1 T 0 d36_l0 = true := checkDesubChildren_cons_of d42_ok d36_l1_ok
private def d36 : DesubTree := BS 1 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 1) d36 = true := checkDesubTree_branchS_of rfl d36_l0_ok
private def d30_l1 : List DesubTree := d36 :: d30_l2
private theorem d30_l1_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 1 d30_l1 = true := checkDesubChildren_cons_of d36_ok d30_l2_ok
private def d43_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 6 d43_tl = true := rfl
private def d44_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d44_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 5) 2 F 1 d44_tl = true := rfl
private def d45_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d45_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d45_tl = true := rfl
private def d46 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d46 = true := rfl
private def d45_l3 : List DesubTree := d46 :: d45_tl
private theorem d45_l3_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d45_l3 = true := checkDesubChildren_cons_of d46_ok d45_tl_ok
private def d47 : DesubTree := (DG 0 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d47 = true := rfl
private def d45_l2 : List DesubTree := d47 :: d45_l3
private theorem d45_l2_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d45_l2 = true := checkDesubChildren_cons_of d47_ok d45_l3_ok
private def d48 : DesubTree := (DG 0 0)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d48 = true := rfl
private def d45_l1 : List DesubTree := d48 :: d45_l2
private theorem d45_l1_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d45_l1 = true := checkDesubChildren_cons_of d48_ok d45_l2_ok
private def d49 : DesubTree := (DG 0 0)
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d49 = true := rfl
private def d45_l0 : List DesubTree := d49 :: d45_l1
private theorem d45_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d45_l0 = true := checkDesubChildren_cons_of d49_ok d45_l1_ok
private def d45 : DesubTree := BS 0 d45_l0
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 5).setP 2 0) d45 = true := checkDesubTree_branchS_of rfl d45_l0_ok
private def d44_l0 : List DesubTree := d45 :: d44_tl
private theorem d44_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 5) 2 F 0 d44_l0 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d44 : DesubTree := BP 2 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 5) d44 = true := checkDesubTree_branchP_of rfl d44_l0_ok
private def d43_l5 : List DesubTree := d44 :: d43_tl
private theorem d43_l5_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 5 d43_l5 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d50 : DesubTree := (DG 1 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 4) d50 = true := rfl
private def d43_l4 : List DesubTree := d50 :: d43_l5
private theorem d43_l4_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 4 d43_l4 = true := checkDesubChildren_cons_of d50_ok d43_l5_ok
private def d51_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d51_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 3) 2 F 1 d51_tl = true := rfl
private def d52_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d52_tl_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d52_tl = true := rfl
private def d53 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d53 = true := rfl
private def d52_l3 : List DesubTree := d53 :: d52_tl
private theorem d52_l3_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d52_l3 = true := checkDesubChildren_cons_of d53_ok d52_tl_ok
private def d54 : DesubTree := (DG 0 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d54 = true := rfl
private def d52_l2 : List DesubTree := d54 :: d52_l3
private theorem d52_l2_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d52_l2 = true := checkDesubChildren_cons_of d54_ok d52_l3_ok
private def d55 : DesubTree := (DG 0 0)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d55 = true := rfl
private def d52_l1 : List DesubTree := d55 :: d52_l2
private theorem d52_l1_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d52_l1 = true := checkDesubChildren_cons_of d55_ok d52_l2_ok
private def d56 : DesubTree := (DG 0 0)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2417 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d56 = true := rfl
private def d52_l0 : List DesubTree := d56 :: d52_l1
private theorem d52_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d52_l0 = true := checkDesubChildren_cons_of d56_ok d52_l1_ok
private def d52 : DesubTree := BS 0 d52_l0
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2417 (((A0.setP 0 0).setS 1 3).setP 2 0) d52 = true := checkDesubTree_branchS_of rfl d52_l0_ok
private def d51_l0 : List DesubTree := d52 :: d51_tl
private theorem d51_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 3) 2 F 0 d51_l0 = true := checkDesubChildren_cons_of d52_ok d51_tl_ok
private def d51 : DesubTree := BP 2 d51_l0
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 3) d51 = true := checkDesubTree_branchP_of rfl d51_l0_ok
private def d43_l3 : List DesubTree := d51 :: d43_l4
private theorem d43_l3_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 3 d43_l3 = true := checkDesubChildren_cons_of d51_ok d43_l4_ok
private def d57 : DesubTree := (DG 1 0)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 2) d57 = true := rfl
private def d43_l2 : List DesubTree := d57 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 2 d43_l2 = true := checkDesubChildren_cons_of d57_ok d43_l3_ok
private def d58 : DesubTree := (DG 1 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 1) d58 = true := rfl
private def d43_l1 : List DesubTree := d58 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 1 d43_l1 = true := checkDesubChildren_cons_of d58_ok d43_l2_ok
private def d59 : DesubTree := (DG 1 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2417 ((A0.setP 0 0).setS 1 0) d59 = true := rfl
private def d43_l0 : List DesubTree := d59 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 (A0.setP 0 0) 1 T 0 d43_l0 = true := checkDesubChildren_cons_of d59_ok d43_l1_ok
private def d43 : DesubTree := BS 1 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2417 (A0.setP 0 0) d43 = true := checkDesubTree_branchS_of rfl d43_l0_ok
private def d30_l0 : List DesubTree := d43 :: d30_l1
private theorem d30_l0_ok : checkDesubChildren certSigmaS1Tbl st_2417 A0 0 F 0 d30_l0 = true := checkDesubChildren_cons_of d43_ok d30_l1_ok
private def d30 : DesubTree := BP 0 d30_l0
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2417 A0 d30 = true := checkDesubTree_branchP_of rfl d30_l0_ok
private theorem st_2417_ok : ∃ st mv, certSigmaS1Tbl.get 2417 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2417) (mv := MD d30) rfl (checkSigmaMove_desub_of rfl d30_ok)

private def st_2418 : SState := (SS [(SF [0,0] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F]] [] [F])] 7)
private def d60_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 7 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 6) 1 T 3 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DN (SW 616 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS1Tbl st_2418 ((A0.setP 0 6).setS 1 2) 2 F 0 d62_tl = true := rfl
private def d62 : DesubTree := BP 2 d62_tl
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 6).setS 1 2) d62 = true := checkDesubTree_branchP_of rfl d62_tl_ok
private def d61_l2 : List DesubTree := d62 :: d61_tl
private theorem d61_l2_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 6) 1 T 2 d61_l2 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DG 1 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 6).setS 1 1) d63 = true := rfl
private def d61_l1 : List DesubTree := d63 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 6) 1 T 1 d61_l1 = true := checkDesubChildren_cons_of d63_ok d61_l2_ok
private def d64 : DesubTree := (DG 1 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 6).setS 1 0) d64 = true := rfl
private def d61_l0 : List DesubTree := d64 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 6) 1 T 0 d61_l0 = true := checkDesubChildren_cons_of d64_ok d61_l1_ok
private def d61 : DesubTree := BS 1 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 6) d61 = true := checkDesubTree_branchS_of rfl d61_l0_ok
private def d60_l6 : List DesubTree := d61 :: d60_tl
private theorem d60_l6_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 6 d60_l6 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d65 : DesubTree := (DR 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 5) d65 = true := rfl
private def d60_l5 : List DesubTree := d65 :: d60_l6
private theorem d60_l5_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 5 d60_l5 = true := checkDesubChildren_cons_of d65_ok d60_l6_ok
private def d66 : DesubTree := (DR 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 4) d66 = true := rfl
private def d60_l4 : List DesubTree := d66 :: d60_l5
private theorem d60_l4_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 4 d60_l4 = true := checkDesubChildren_cons_of d66_ok d60_l5_ok
private def d67 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 3) d67 = true := rfl
private def d60_l3 : List DesubTree := d67 :: d60_l4
private theorem d60_l3_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 3 d60_l3 = true := checkDesubChildren_cons_of d67_ok d60_l4_ok
private def d68 : DesubTree := (DR 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 2) d68 = true := rfl
private def d60_l2 : List DesubTree := d68 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 2 d60_l2 = true := checkDesubChildren_cons_of d68_ok d60_l3_ok
private def d69_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d69_tl_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 6 d69_tl = true := rfl
private def d70 : DesubTree := (DG 1 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 5) d70 = true := rfl
private def d69_l5 : List DesubTree := d70 :: d69_tl
private theorem d69_l5_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 5 d69_l5 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d71 : DesubTree := (DG 1 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 4) d71 = true := rfl
private def d69_l4 : List DesubTree := d71 :: d69_l5
private theorem d69_l4_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 4 d69_l4 = true := checkDesubChildren_cons_of d71_ok d69_l5_ok
private def d72 : DesubTree := (DG 1 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 3) d72 = true := rfl
private def d69_l3 : List DesubTree := d72 :: d69_l4
private theorem d69_l3_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 3 d69_l3 = true := checkDesubChildren_cons_of d72_ok d69_l4_ok
private def d73 : DesubTree := (DG 1 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 2) d73 = true := rfl
private def d69_l2 : List DesubTree := d73 :: d69_l3
private theorem d69_l2_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 2 d69_l2 = true := checkDesubChildren_cons_of d73_ok d69_l3_ok
private def d74 : DesubTree := (DG 1 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 1) d74 = true := rfl
private def d69_l1 : List DesubTree := d74 :: d69_l2
private theorem d69_l1_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 1 d69_l1 = true := checkDesubChildren_cons_of d74_ok d69_l2_ok
private def d75 : DesubTree := (DG 1 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 1).setS 1 0) d75 = true := rfl
private def d69_l0 : List DesubTree := d75 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 1) 1 T 0 d69_l0 = true := checkDesubChildren_cons_of d75_ok d69_l1_ok
private def d69 : DesubTree := BS 1 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 1) d69 = true := checkDesubTree_branchS_of rfl d69_l0_ok
private def d60_l1 : List DesubTree := d69 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 1 d60_l1 = true := checkDesubChildren_cons_of d69_ok d60_l2_ok
private def d76_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d76_tl_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 0) 1 T 4 d76_tl = true := rfl
private def d77 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 0).setS 1 3) d77 = true := rfl
private def d76_l3 : List DesubTree := d77 :: d76_tl
private theorem d76_l3_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 0) 1 T 3 d76_l3 = true := checkDesubChildren_cons_of d77_ok d76_tl_ok
private def d78 : DesubTree := (DG 1 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 0).setS 1 2) d78 = true := rfl
private def d76_l2 : List DesubTree := d78 :: d76_l3
private theorem d76_l2_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 0) 1 T 2 d76_l2 = true := checkDesubChildren_cons_of d78_ok d76_l3_ok
private def d79 : DesubTree := (DG 1 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 0).setS 1 1) d79 = true := rfl
private def d76_l1 : List DesubTree := d79 :: d76_l2
private theorem d76_l1_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 0) 1 T 1 d76_l1 = true := checkDesubChildren_cons_of d79_ok d76_l2_ok
private def d80 : DesubTree := (DG 1 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2418 ((A0.setP 0 0).setS 1 0) d80 = true := rfl
private def d76_l0 : List DesubTree := d80 :: d76_l1
private theorem d76_l0_ok : checkDesubChildren certSigmaS1Tbl st_2418 (A0.setP 0 0) 1 T 0 d76_l0 = true := checkDesubChildren_cons_of d80_ok d76_l1_ok
private def d76 : DesubTree := BS 1 d76_l0
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2418 (A0.setP 0 0) d76 = true := checkDesubTree_branchS_of rfl d76_l0_ok
private def d60_l0 : List DesubTree := d76 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS1Tbl st_2418 A0 0 F 0 d60_l0 = true := checkDesubChildren_cons_of d76_ok d60_l1_ok
private def d60 : DesubTree := BP 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2418 A0 d60 = true := checkDesubTree_branchP_of rfl d60_l0_ok
private theorem st_2418_ok : ∃ st mv, certSigmaS1Tbl.get 2418 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2418) (mv := MD d60) rfl (checkSigmaMove_desub_of rfl d60_ok)

private def st_2419 : SState := (SS [(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d81_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 7 d81_tl = true := rfl
private def d82_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 6) 1 T 3 d82_tl = true := rfl
private def d83_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DN (SW 2668 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]
private theorem d83_tl_ok : checkDesubChildren certSigmaS1Tbl st_2419 ((A0.setP 0 6).setS 1 2) 2 F 0 d83_tl = true := rfl
private def d83 : DesubTree := BP 2 d83_tl
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 6).setS 1 2) d83 = true := checkDesubTree_branchP_of rfl d83_tl_ok
private def d82_l2 : List DesubTree := d83 :: d82_tl
private theorem d82_l2_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 6) 1 T 2 d82_l2 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d84 : DesubTree := (DG 1 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 6).setS 1 1) d84 = true := rfl
private def d82_l1 : List DesubTree := d84 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 6) 1 T 1 d82_l1 = true := checkDesubChildren_cons_of d84_ok d82_l2_ok
private def d85 : DesubTree := (DG 1 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 6).setS 1 0) d85 = true := rfl
private def d82_l0 : List DesubTree := d85 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 6) 1 T 0 d82_l0 = true := checkDesubChildren_cons_of d85_ok d82_l1_ok
private def d82 : DesubTree := BS 1 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 6) d82 = true := checkDesubTree_branchS_of rfl d82_l0_ok
private def d81_l6 : List DesubTree := d82 :: d81_tl
private theorem d81_l6_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 6 d81_l6 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d86 : DesubTree := (DR 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 5) d86 = true := rfl
private def d81_l5 : List DesubTree := d86 :: d81_l6
private theorem d81_l5_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 5 d81_l5 = true := checkDesubChildren_cons_of d86_ok d81_l6_ok
private def d87 : DesubTree := (DR 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 4) d87 = true := rfl
private def d81_l4 : List DesubTree := d87 :: d81_l5
private theorem d81_l4_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 4 d81_l4 = true := checkDesubChildren_cons_of d87_ok d81_l5_ok
private def d88 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 3) d88 = true := rfl
private def d81_l3 : List DesubTree := d88 :: d81_l4
private theorem d81_l3_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 3 d81_l3 = true := checkDesubChildren_cons_of d88_ok d81_l4_ok
private def d89 : DesubTree := (DR 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 2) d89 = true := rfl
private def d81_l2 : List DesubTree := d89 :: d81_l3
private theorem d81_l2_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 2 d81_l2 = true := checkDesubChildren_cons_of d89_ok d81_l3_ok
private def d90_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d90_tl_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 6 d90_tl = true := rfl
private def d91 : DesubTree := (DG 1 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 5) d91 = true := rfl
private def d90_l5 : List DesubTree := d91 :: d90_tl
private theorem d90_l5_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 5 d90_l5 = true := checkDesubChildren_cons_of d91_ok d90_tl_ok
private def d92 : DesubTree := (DG 1 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 4) d92 = true := rfl
private def d90_l4 : List DesubTree := d92 :: d90_l5
private theorem d90_l4_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 4 d90_l4 = true := checkDesubChildren_cons_of d92_ok d90_l5_ok
private def d93 : DesubTree := (DG 1 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 3) d93 = true := rfl
private def d90_l3 : List DesubTree := d93 :: d90_l4
private theorem d90_l3_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 3 d90_l3 = true := checkDesubChildren_cons_of d93_ok d90_l4_ok
private def d94 : DesubTree := (DG 1 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 2) d94 = true := rfl
private def d90_l2 : List DesubTree := d94 :: d90_l3
private theorem d90_l2_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 2 d90_l2 = true := checkDesubChildren_cons_of d94_ok d90_l3_ok
private def d95 : DesubTree := (DG 1 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 1) d95 = true := rfl
private def d90_l1 : List DesubTree := d95 :: d90_l2
private theorem d90_l1_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 1 d90_l1 = true := checkDesubChildren_cons_of d95_ok d90_l2_ok
private def d96 : DesubTree := (DG 1 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 1).setS 1 0) d96 = true := rfl
private def d90_l0 : List DesubTree := d96 :: d90_l1
private theorem d90_l0_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 1) 1 T 0 d90_l0 = true := checkDesubChildren_cons_of d96_ok d90_l1_ok
private def d90 : DesubTree := BS 1 d90_l0
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 1) d90 = true := checkDesubTree_branchS_of rfl d90_l0_ok
private def d81_l1 : List DesubTree := d90 :: d81_l2
private theorem d81_l1_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 1 d81_l1 = true := checkDesubChildren_cons_of d90_ok d81_l2_ok
private def d97_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 0) 1 T 4 d97_tl = true := rfl
private def d98 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 0).setS 1 3) d98 = true := rfl
private def d97_l3 : List DesubTree := d98 :: d97_tl
private theorem d97_l3_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 0) 1 T 3 d97_l3 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DG 1 0)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 0).setS 1 2) d99 = true := rfl
private def d97_l2 : List DesubTree := d99 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 0) 1 T 2 d97_l2 = true := checkDesubChildren_cons_of d99_ok d97_l3_ok
private def d100 : DesubTree := (DG 1 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 0).setS 1 1) d100 = true := rfl
private def d97_l1 : List DesubTree := d100 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 0) 1 T 1 d97_l1 = true := checkDesubChildren_cons_of d100_ok d97_l2_ok
private def d101 : DesubTree := (DG 1 0)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2419 ((A0.setP 0 0).setS 1 0) d101 = true := rfl
private def d97_l0 : List DesubTree := d101 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS1Tbl st_2419 (A0.setP 0 0) 1 T 0 d97_l0 = true := checkDesubChildren_cons_of d101_ok d97_l1_ok
private def d97 : DesubTree := BS 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2419 (A0.setP 0 0) d97 = true := checkDesubTree_branchS_of rfl d97_l0_ok
private def d81_l0 : List DesubTree := d97 :: d81_l1
private theorem d81_l0_ok : checkDesubChildren certSigmaS1Tbl st_2419 A0 0 F 0 d81_l0 = true := checkDesubChildren_cons_of d97_ok d81_l1_ok
private def d81 : DesubTree := BP 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2419 A0 d81 = true := checkDesubTree_branchP_of rfl d81_l0_ok
private theorem st_2419_ok : ∃ st mv, certSigmaS1Tbl.get 2419 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2419) (mv := MD d81) rfl (checkSigmaMove_desub_of rfl d81_ok)

private def st_2420 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 7)
private def d102_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d102_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 7 d102_tl = true := rfl
private def d103 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 6) d103 = true := rfl
private def d102_l6 : List DesubTree := d103 :: d102_tl
private theorem d102_l6_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 6 d102_l6 = true := checkDesubChildren_cons_of d103_ok d102_tl_ok
private def d104 : DesubTree := (DR 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 5) d104 = true := rfl
private def d102_l5 : List DesubTree := d104 :: d102_l6
private theorem d102_l5_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 5 d102_l5 = true := checkDesubChildren_cons_of d104_ok d102_l6_ok
private def d105 : DesubTree := (DR 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 4) d105 = true := rfl
private def d102_l4 : List DesubTree := d105 :: d102_l5
private theorem d102_l4_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 4 d102_l4 = true := checkDesubChildren_cons_of d105_ok d102_l5_ok
private def d106 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 3) d106 = true := rfl
private def d102_l3 : List DesubTree := d106 :: d102_l4
private theorem d102_l3_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 3 d102_l3 = true := checkDesubChildren_cons_of d106_ok d102_l4_ok
private def d107 : DesubTree := (DR 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 2) d107 = true := rfl
private def d102_l2 : List DesubTree := d107 :: d102_l3
private theorem d102_l2_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 2 d102_l2 = true := checkDesubChildren_cons_of d107_ok d102_l3_ok
private def d108_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d108_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 6 d108_tl = true := rfl
private def d109 : DesubTree := (DG 1 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 5) d109 = true := rfl
private def d108_l5 : List DesubTree := d109 :: d108_tl
private theorem d108_l5_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 5 d108_l5 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d110 : DesubTree := (DG 1 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 4) d110 = true := rfl
private def d108_l4 : List DesubTree := d110 :: d108_l5
private theorem d108_l4_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 4 d108_l4 = true := checkDesubChildren_cons_of d110_ok d108_l5_ok
private def d111 : DesubTree := (DG 1 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 3) d111 = true := rfl
private def d108_l3 : List DesubTree := d111 :: d108_l4
private theorem d108_l3_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 3 d108_l3 = true := checkDesubChildren_cons_of d111_ok d108_l4_ok
private def d112 : DesubTree := (DG 1 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 2) d112 = true := rfl
private def d108_l2 : List DesubTree := d112 :: d108_l3
private theorem d108_l2_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 2 d108_l2 = true := checkDesubChildren_cons_of d112_ok d108_l3_ok
private def d113 : DesubTree := (DG 1 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 1) d113 = true := rfl
private def d108_l1 : List DesubTree := d113 :: d108_l2
private theorem d108_l1_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 1 d108_l1 = true := checkDesubChildren_cons_of d113_ok d108_l2_ok
private def d114 : DesubTree := (DG 1 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 1).setS 1 0) d114 = true := rfl
private def d108_l0 : List DesubTree := d114 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 1) 1 T 0 d108_l0 = true := checkDesubChildren_cons_of d114_ok d108_l1_ok
private def d108 : DesubTree := BS 1 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 1) d108 = true := checkDesubTree_branchS_of rfl d108_l0_ok
private def d102_l1 : List DesubTree := d108 :: d102_l2
private theorem d102_l1_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 1 d102_l1 = true := checkDesubChildren_cons_of d108_ok d102_l2_ok
private def d115_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d115_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 6 d115_tl = true := rfl
private def d116_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 5) 2 F 1 d116_tl = true := rfl
private def d117_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d117_tl = true := rfl
private def d118 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d118 = true := rfl
private def d117_l3 : List DesubTree := d118 :: d117_tl
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d117_l3 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DG 0 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d119 = true := rfl
private def d117_l2 : List DesubTree := d119 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d117_l2 = true := checkDesubChildren_cons_of d119_ok d117_l3_ok
private def d120 : DesubTree := (DG 0 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d120 = true := rfl
private def d117_l1 : List DesubTree := d120 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d117_l1 = true := checkDesubChildren_cons_of d120_ok d117_l2_ok
private def d121 : DesubTree := (DG 0 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d121 = true := rfl
private def d117_l0 : List DesubTree := d121 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d117_l0 = true := checkDesubChildren_cons_of d121_ok d117_l1_ok
private def d117 : DesubTree := BS 0 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 5).setP 2 0) d117 = true := checkDesubTree_branchS_of rfl d117_l0_ok
private def d116_l0 : List DesubTree := d117 :: d116_tl
private theorem d116_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 5) 2 F 0 d116_l0 = true := checkDesubChildren_cons_of d117_ok d116_tl_ok
private def d116 : DesubTree := BP 2 d116_l0
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 5) d116 = true := checkDesubTree_branchP_of rfl d116_l0_ok
private def d115_l5 : List DesubTree := d116 :: d115_tl
private theorem d115_l5_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 5 d115_l5 = true := checkDesubChildren_cons_of d116_ok d115_tl_ok
private def d122 : DesubTree := (DG 1 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 4) d122 = true := rfl
private def d115_l4 : List DesubTree := d122 :: d115_l5
private theorem d115_l4_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 4 d115_l4 = true := checkDesubChildren_cons_of d122_ok d115_l5_ok
private def d123_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 3) 2 F 1 d123_tl = true := rfl
private def d124_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d124_tl = true := rfl
private def d125 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d125 = true := rfl
private def d124_l3 : List DesubTree := d125 :: d124_tl
private theorem d124_l3_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d124_l3 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d126 = true := rfl
private def d124_l2 : List DesubTree := d126 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d124_l2 = true := checkDesubChildren_cons_of d126_ok d124_l3_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d127 = true := rfl
private def d124_l1 : List DesubTree := d127 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d124_l1 = true := checkDesubChildren_cons_of d127_ok d124_l2_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2420 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d128 = true := rfl
private def d124_l0 : List DesubTree := d128 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d124_l0 = true := checkDesubChildren_cons_of d128_ok d124_l1_ok
private def d124 : DesubTree := BS 0 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2420 (((A0.setP 0 0).setS 1 3).setP 2 0) d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def d123_l0 : List DesubTree := d124 :: d123_tl
private theorem d123_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 3) 2 F 0 d123_l0 = true := checkDesubChildren_cons_of d124_ok d123_tl_ok
private def d123 : DesubTree := BP 2 d123_l0
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 3) d123 = true := checkDesubTree_branchP_of rfl d123_l0_ok
private def d115_l3 : List DesubTree := d123 :: d115_l4
private theorem d115_l3_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 3 d115_l3 = true := checkDesubChildren_cons_of d123_ok d115_l4_ok
private def d129 : DesubTree := (DG 1 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 2) d129 = true := rfl
private def d115_l2 : List DesubTree := d129 :: d115_l3
private theorem d115_l2_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 2 d115_l2 = true := checkDesubChildren_cons_of d129_ok d115_l3_ok
private def d130 : DesubTree := (DG 1 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 1) d130 = true := rfl
private def d115_l1 : List DesubTree := d130 :: d115_l2
private theorem d115_l1_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 1 d115_l1 = true := checkDesubChildren_cons_of d130_ok d115_l2_ok
private def d131 : DesubTree := (DG 1 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2420 ((A0.setP 0 0).setS 1 0) d131 = true := rfl
private def d115_l0 : List DesubTree := d131 :: d115_l1
private theorem d115_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 (A0.setP 0 0) 1 T 0 d115_l0 = true := checkDesubChildren_cons_of d131_ok d115_l1_ok
private def d115 : DesubTree := BS 1 d115_l0
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2420 (A0.setP 0 0) d115 = true := checkDesubTree_branchS_of rfl d115_l0_ok
private def d102_l0 : List DesubTree := d115 :: d102_l1
private theorem d102_l0_ok : checkDesubChildren certSigmaS1Tbl st_2420 A0 0 F 0 d102_l0 = true := checkDesubChildren_cons_of d115_ok d102_l1_ok
private def d102 : DesubTree := BP 0 d102_l0
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2420 A0 d102 = true := checkDesubTree_branchP_of rfl d102_l0_ok
private theorem st_2420_ok : ∃ st mv, certSigmaS1Tbl.get 2420 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2420) (mv := MD d102) rfl (checkSigmaMove_desub_of rfl d102_ok)

private def st_2421 : SState := (SS [(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d132_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 7 d132_tl = true := rfl
private def d133 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 6) d133 = true := rfl
private def d132_l6 : List DesubTree := d133 :: d132_tl
private theorem d132_l6_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 6 d132_l6 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d134 : DesubTree := (DR 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 5) d134 = true := rfl
private def d132_l5 : List DesubTree := d134 :: d132_l6
private theorem d132_l5_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 5 d132_l5 = true := checkDesubChildren_cons_of d134_ok d132_l6_ok
private def d135 : DesubTree := (DR 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 4) d135 = true := rfl
private def d132_l4 : List DesubTree := d135 :: d132_l5
private theorem d132_l4_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 4 d132_l4 = true := checkDesubChildren_cons_of d135_ok d132_l5_ok
private def d136 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 3) d136 = true := rfl
private def d132_l3 : List DesubTree := d136 :: d132_l4
private theorem d132_l3_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 3 d132_l3 = true := checkDesubChildren_cons_of d136_ok d132_l4_ok
private def d137 : DesubTree := (DR 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 2) d137 = true := rfl
private def d132_l2 : List DesubTree := d137 :: d132_l3
private theorem d132_l2_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 2 d132_l2 = true := checkDesubChildren_cons_of d137_ok d132_l3_ok
private def d138_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d138_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 6 d138_tl = true := rfl
private def d139 : DesubTree := (DG 1 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 5) d139 = true := rfl
private def d138_l5 : List DesubTree := d139 :: d138_tl
private theorem d138_l5_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 5 d138_l5 = true := checkDesubChildren_cons_of d139_ok d138_tl_ok
private def d140 : DesubTree := (DG 1 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 4) d140 = true := rfl
private def d138_l4 : List DesubTree := d140 :: d138_l5
private theorem d138_l4_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 4 d138_l4 = true := checkDesubChildren_cons_of d140_ok d138_l5_ok
private def d141 : DesubTree := (DG 1 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 3) d141 = true := rfl
private def d138_l3 : List DesubTree := d141 :: d138_l4
private theorem d138_l3_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 3 d138_l3 = true := checkDesubChildren_cons_of d141_ok d138_l4_ok
private def d142 : DesubTree := (DG 1 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 2) d142 = true := rfl
private def d138_l2 : List DesubTree := d142 :: d138_l3
private theorem d138_l2_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 2 d138_l2 = true := checkDesubChildren_cons_of d142_ok d138_l3_ok
private def d143 : DesubTree := (DG 1 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 1) d143 = true := rfl
private def d138_l1 : List DesubTree := d143 :: d138_l2
private theorem d138_l1_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 1 d138_l1 = true := checkDesubChildren_cons_of d143_ok d138_l2_ok
private def d144 : DesubTree := (DG 1 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 1).setS 1 0) d144 = true := rfl
private def d138_l0 : List DesubTree := d144 :: d138_l1
private theorem d138_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 1) 1 T 0 d138_l0 = true := checkDesubChildren_cons_of d144_ok d138_l1_ok
private def d138 : DesubTree := BS 1 d138_l0
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 1) d138 = true := checkDesubTree_branchS_of rfl d138_l0_ok
private def d132_l1 : List DesubTree := d138 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 1 d132_l1 = true := checkDesubChildren_cons_of d138_ok d132_l2_ok
private def d145_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d145_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 6 d145_tl = true := rfl
private def d146_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 5) 2 F 1 d146_tl = true := rfl
private def d147_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d147_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d147_tl = true := rfl
private def d148 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d148 = true := rfl
private def d147_l3 : List DesubTree := d148 :: d147_tl
private theorem d147_l3_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d147_l3 = true := checkDesubChildren_cons_of d148_ok d147_tl_ok
private def d149 : DesubTree := (DG 0 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d149 = true := rfl
private def d147_l2 : List DesubTree := d149 :: d147_l3
private theorem d147_l2_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d147_l2 = true := checkDesubChildren_cons_of d149_ok d147_l3_ok
private def d150 : DesubTree := (DG 0 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d150 = true := rfl
private def d147_l1 : List DesubTree := d150 :: d147_l2
private theorem d147_l1_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d147_l1 = true := checkDesubChildren_cons_of d150_ok d147_l2_ok
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d151 = true := rfl
private def d147_l0 : List DesubTree := d151 :: d147_l1
private theorem d147_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d147_l0 = true := checkDesubChildren_cons_of d151_ok d147_l1_ok
private def d147 : DesubTree := BS 0 d147_l0
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 5).setP 2 0) d147 = true := checkDesubTree_branchS_of rfl d147_l0_ok
private def d146_l0 : List DesubTree := d147 :: d146_tl
private theorem d146_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 5) 2 F 0 d146_l0 = true := checkDesubChildren_cons_of d147_ok d146_tl_ok
private def d146 : DesubTree := BP 2 d146_l0
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 5) d146 = true := checkDesubTree_branchP_of rfl d146_l0_ok
private def d145_l5 : List DesubTree := d146 :: d145_tl
private theorem d145_l5_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 5 d145_l5 = true := checkDesubChildren_cons_of d146_ok d145_tl_ok
private def d152 : DesubTree := (DG 1 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 4) d152 = true := rfl
private def d145_l4 : List DesubTree := d152 :: d145_l5
private theorem d145_l4_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 4 d145_l4 = true := checkDesubChildren_cons_of d152_ok d145_l5_ok
private def d153_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 3) 2 F 1 d153_tl = true := rfl
private def d154_tl : List DesubTree := [(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d154_tl_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d154_tl = true := rfl
private def d155 : DesubTree := (BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d155 = true := rfl
private def d154_l3 : List DesubTree := d155 :: d154_tl
private theorem d154_l3_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d154_l3 = true := checkDesubChildren_cons_of d155_ok d154_tl_ok
private def d156 : DesubTree := (DG 0 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d156 = true := rfl
private def d154_l2 : List DesubTree := d156 :: d154_l3
private theorem d154_l2_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d154_l2 = true := checkDesubChildren_cons_of d156_ok d154_l3_ok
private def d157 : DesubTree := (DG 0 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d157 = true := rfl
private def d154_l1 : List DesubTree := d157 :: d154_l2
private theorem d154_l1_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d154_l1 = true := checkDesubChildren_cons_of d157_ok d154_l2_ok
private def d158 : DesubTree := (DG 0 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2421 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d158 = true := rfl
private def d154_l0 : List DesubTree := d158 :: d154_l1
private theorem d154_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d154_l0 = true := checkDesubChildren_cons_of d158_ok d154_l1_ok
private def d154 : DesubTree := BS 0 d154_l0
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2421 (((A0.setP 0 0).setS 1 3).setP 2 0) d154 = true := checkDesubTree_branchS_of rfl d154_l0_ok
private def d153_l0 : List DesubTree := d154 :: d153_tl
private theorem d153_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 3) 2 F 0 d153_l0 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d153 : DesubTree := BP 2 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 3) d153 = true := checkDesubTree_branchP_of rfl d153_l0_ok
private def d145_l3 : List DesubTree := d153 :: d145_l4
private theorem d145_l3_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 3 d145_l3 = true := checkDesubChildren_cons_of d153_ok d145_l4_ok
private def d159 : DesubTree := (DG 1 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 2) d159 = true := rfl
private def d145_l2 : List DesubTree := d159 :: d145_l3
private theorem d145_l2_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 2 d145_l2 = true := checkDesubChildren_cons_of d159_ok d145_l3_ok
private def d160 : DesubTree := (DG 1 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 1) d160 = true := rfl
private def d145_l1 : List DesubTree := d160 :: d145_l2
private theorem d145_l1_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 1 d145_l1 = true := checkDesubChildren_cons_of d160_ok d145_l2_ok
private def d161 : DesubTree := (DG 1 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2421 ((A0.setP 0 0).setS 1 0) d161 = true := rfl
private def d145_l0 : List DesubTree := d161 :: d145_l1
private theorem d145_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 (A0.setP 0 0) 1 T 0 d145_l0 = true := checkDesubChildren_cons_of d161_ok d145_l1_ok
private def d145 : DesubTree := BS 1 d145_l0
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2421 (A0.setP 0 0) d145 = true := checkDesubTree_branchS_of rfl d145_l0_ok
private def d132_l0 : List DesubTree := d145 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS1Tbl st_2421 A0 0 F 0 d132_l0 = true := checkDesubChildren_cons_of d145_ok d132_l1_ok
private def d132 : DesubTree := BP 0 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2421 A0 d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private theorem st_2421_ok : ∃ st mv, certSigmaS1Tbl.get 2421 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2421) (mv := MD d132) rfl (checkSigmaMove_desub_of rfl d132_ok)

private def st_2422 : SState := (SS [(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d162_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d162_tl_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 7 d162_tl = true := rfl
private def d163 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 6) d163 = true := rfl
private def d162_l6 : List DesubTree := d163 :: d162_tl
private theorem d162_l6_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 6 d162_l6 = true := checkDesubChildren_cons_of d163_ok d162_tl_ok
private def d164 : DesubTree := (DR 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 5) d164 = true := rfl
private def d162_l5 : List DesubTree := d164 :: d162_l6
private theorem d162_l5_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 5 d162_l5 = true := checkDesubChildren_cons_of d164_ok d162_l6_ok
private def d165 : DesubTree := (DR 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 4) d165 = true := rfl
private def d162_l4 : List DesubTree := d165 :: d162_l5
private theorem d162_l4_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 4 d162_l4 = true := checkDesubChildren_cons_of d165_ok d162_l5_ok
private def d166 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 3) d166 = true := rfl
private def d162_l3 : List DesubTree := d166 :: d162_l4
private theorem d162_l3_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 3 d162_l3 = true := checkDesubChildren_cons_of d166_ok d162_l4_ok
private def d167 : DesubTree := (DR 0)
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 2) d167 = true := rfl
private def d162_l2 : List DesubTree := d167 :: d162_l3
private theorem d162_l2_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 2 d162_l2 = true := checkDesubChildren_cons_of d167_ok d162_l3_ok
private def d168_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 6 d168_tl = true := rfl
private def d169 : DesubTree := (DG 1 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 5) d169 = true := rfl
private def d168_l5 : List DesubTree := d169 :: d168_tl
private theorem d168_l5_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 5 d168_l5 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d170 : DesubTree := (DG 1 0)
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 4) d170 = true := rfl
private def d168_l4 : List DesubTree := d170 :: d168_l5
private theorem d168_l4_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 4 d168_l4 = true := checkDesubChildren_cons_of d170_ok d168_l5_ok
private def d171 : DesubTree := (DG 1 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 3) d171 = true := rfl
private def d168_l3 : List DesubTree := d171 :: d168_l4
private theorem d168_l3_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 3 d168_l3 = true := checkDesubChildren_cons_of d171_ok d168_l4_ok
private def d172 : DesubTree := (DG 1 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 2) d172 = true := rfl
private def d168_l2 : List DesubTree := d172 :: d168_l3
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 2 d168_l2 = true := checkDesubChildren_cons_of d172_ok d168_l3_ok
private def d173 : DesubTree := (DG 1 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 1) d173 = true := rfl
private def d168_l1 : List DesubTree := d173 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 1 d168_l1 = true := checkDesubChildren_cons_of d173_ok d168_l2_ok
private def d174 : DesubTree := (DG 1 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 1).setS 1 0) d174 = true := rfl
private def d168_l0 : List DesubTree := d174 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 1) 1 T 0 d168_l0 = true := checkDesubChildren_cons_of d174_ok d168_l1_ok
private def d168 : DesubTree := BS 1 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 1) d168 = true := checkDesubTree_branchS_of rfl d168_l0_ok
private def d162_l1 : List DesubTree := d168 :: d162_l2
private theorem d162_l1_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 1 d162_l1 = true := checkDesubChildren_cons_of d168_ok d162_l2_ok
private def d175_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d175_tl_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 6 d175_tl = true := rfl
private def d176_tl : List DesubTree := [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d176_tl_ok : checkDesubChildren certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 5) 2 F 0 d176_tl = true := rfl
private def d176 : DesubTree := BP 2 d176_tl
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 5) d176 = true := checkDesubTree_branchP_of rfl d176_tl_ok
private def d175_l5 : List DesubTree := d176 :: d175_tl
private theorem d175_l5_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 5 d175_l5 = true := checkDesubChildren_cons_of d176_ok d175_tl_ok
private def d177 : DesubTree := (DG 1 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 4) d177 = true := rfl
private def d175_l4 : List DesubTree := d177 :: d175_l5
private theorem d175_l4_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 4 d175_l4 = true := checkDesubChildren_cons_of d177_ok d175_l5_ok
private def d178 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 3) d178 = true := rfl
private def d175_l3 : List DesubTree := d178 :: d175_l4
private theorem d175_l3_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 3 d175_l3 = true := checkDesubChildren_cons_of d178_ok d175_l4_ok
private def d179 : DesubTree := (DG 1 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 2) d179 = true := rfl
private def d175_l2 : List DesubTree := d179 :: d175_l3
private theorem d175_l2_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 2 d175_l2 = true := checkDesubChildren_cons_of d179_ok d175_l3_ok
private def d180 : DesubTree := (DG 1 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 1) d180 = true := rfl
private def d175_l1 : List DesubTree := d180 :: d175_l2
private theorem d175_l1_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 1 d175_l1 = true := checkDesubChildren_cons_of d180_ok d175_l2_ok
private def d181 : DesubTree := (DG 1 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2422 ((A0.setP 0 0).setS 1 0) d181 = true := rfl
private def d175_l0 : List DesubTree := d181 :: d175_l1
private theorem d175_l0_ok : checkDesubChildren certSigmaS1Tbl st_2422 (A0.setP 0 0) 1 T 0 d175_l0 = true := checkDesubChildren_cons_of d181_ok d175_l1_ok
private def d175 : DesubTree := BS 1 d175_l0
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2422 (A0.setP 0 0) d175 = true := checkDesubTree_branchS_of rfl d175_l0_ok
private def d162_l0 : List DesubTree := d175 :: d162_l1
private theorem d162_l0_ok : checkDesubChildren certSigmaS1Tbl st_2422 A0 0 F 0 d162_l0 = true := checkDesubChildren_cons_of d175_ok d162_l1_ok
private def d162 : DesubTree := BP 0 d162_l0
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2422 A0 d162 = true := checkDesubTree_branchP_of rfl d162_l0_ok
private theorem st_2422_ok : ∃ st mv, certSigmaS1Tbl.get 2422 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2422) (mv := MD d162) rfl (checkSigmaMove_desub_of rfl d162_ok)

private def st_2423 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 7)
private def d182_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 A0 0 F 2 d182_tl = true := rfl
private def d183_tl : List DesubTree := []
private theorem d183_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 11 d183_tl = true := rfl
private def d184_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d184_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 10) 1 F 2 d184_tl = true := rfl
private def d185_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d185_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d185_tl = true := rfl
private def d186 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d186 = true := rfl
private def d185_l8 : List DesubTree := d186 :: d185_tl
private theorem d185_l8_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d185_l8 = true := checkDesubChildren_cons_of d186_ok d185_tl_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d187 = true := rfl
private def d185_l7 : List DesubTree := d187 :: d185_l8
private theorem d185_l7_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d185_l7 = true := checkDesubChildren_cons_of d187_ok d185_l8_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d188 = true := rfl
private def d185_l6 : List DesubTree := d188 :: d185_l7
private theorem d185_l6_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d185_l6 = true := checkDesubChildren_cons_of d188_ok d185_l7_ok
private def d189 : DesubTree := (DL 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d189 = true := rfl
private def d185_l5 : List DesubTree := d189 :: d185_l6
private theorem d185_l5_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d185_l5 = true := checkDesubChildren_cons_of d189_ok d185_l6_ok
private def d190 : DesubTree := (DL 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d190 = true := rfl
private def d185_l4 : List DesubTree := d190 :: d185_l5
private theorem d185_l4_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d185_l4 = true := checkDesubChildren_cons_of d190_ok d185_l5_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d191 = true := rfl
private def d185_l3 : List DesubTree := d191 :: d185_l4
private theorem d185_l3_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d185_l3 = true := checkDesubChildren_cons_of d191_ok d185_l4_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d192 = true := rfl
private def d185_l2 : List DesubTree := d192 :: d185_l3
private theorem d185_l2_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d185_l2 = true := checkDesubChildren_cons_of d192_ok d185_l3_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d193 = true := rfl
private def d185_l1 : List DesubTree := d193 :: d185_l2
private theorem d185_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d185_l1 = true := checkDesubChildren_cons_of d193_ok d185_l2_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d194 = true := rfl
private def d185_l0 : List DesubTree := d194 :: d185_l1
private theorem d185_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d185_l0 = true := checkDesubChildren_cons_of d194_ok d185_l1_ok
private def d185 : DesubTree := BS 0 d185_l0
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 1) d185 = true := checkDesubTree_branchS_of rfl d185_l0_ok
private def d184_l1 : List DesubTree := d185 :: d184_tl
private theorem d184_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 10) 1 F 1 d184_l1 = true := checkDesubChildren_cons_of d185_ok d184_tl_ok
private def d195 : DesubTree := (DR 4)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 10).setP 1 0) d195 = true := rfl
private def d184_l0 : List DesubTree := d195 :: d184_l1
private theorem d184_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 10) 1 F 0 d184_l0 = true := checkDesubChildren_cons_of d195_ok d184_l1_ok
private def d184 : DesubTree := BP 1 d184_l0
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 10) d184 = true := checkDesubTree_branchP_of rfl d184_l0_ok
private def d183_l10 : List DesubTree := d184 :: d183_tl
private theorem d183_l10_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 10 d183_l10 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d196 : DesubTree := (DG 2 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 9) d196 = true := rfl
private def d183_l9 : List DesubTree := d196 :: d183_l10
private theorem d183_l9_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 9 d183_l9 = true := checkDesubChildren_cons_of d196_ok d183_l10_ok
private def d197_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 8) 1 F 2 d197_tl = true := rfl
private def d198_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d198_tl_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d198_tl = true := rfl
private def d199 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d199 = true := rfl
private def d198_l8 : List DesubTree := d199 :: d198_tl
private theorem d198_l8_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d198_l8 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d200 : DesubTree := (DL 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d200 = true := rfl
private def d198_l7 : List DesubTree := d200 :: d198_l8
private theorem d198_l7_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d198_l7 = true := checkDesubChildren_cons_of d200_ok d198_l8_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d201 = true := rfl
private def d198_l6 : List DesubTree := d201 :: d198_l7
private theorem d198_l6_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d198_l6 = true := checkDesubChildren_cons_of d201_ok d198_l7_ok
private def d202 : DesubTree := (DL 0)
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d202 = true := rfl
private def d198_l5 : List DesubTree := d202 :: d198_l6
private theorem d198_l5_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d198_l5 = true := checkDesubChildren_cons_of d202_ok d198_l6_ok
private def d203 : DesubTree := (DL 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d203 = true := rfl
private def d198_l4 : List DesubTree := d203 :: d198_l5
private theorem d198_l4_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d198_l4 = true := checkDesubChildren_cons_of d203_ok d198_l5_ok
private def d204 : DesubTree := (DL 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d204 = true := rfl
private def d198_l3 : List DesubTree := d204 :: d198_l4
private theorem d198_l3_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d198_l3 = true := checkDesubChildren_cons_of d204_ok d198_l4_ok
private def d205 : DesubTree := (DL 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d205 = true := rfl
private def d198_l2 : List DesubTree := d205 :: d198_l3
private theorem d198_l2_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d198_l2 = true := checkDesubChildren_cons_of d205_ok d198_l3_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d206 = true := rfl
private def d198_l1 : List DesubTree := d206 :: d198_l2
private theorem d198_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d198_l1 = true := checkDesubChildren_cons_of d206_ok d198_l2_ok
private def d207 : DesubTree := (DL 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2423 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d207 = true := rfl
private def d198_l0 : List DesubTree := d207 :: d198_l1
private theorem d198_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d198_l0 = true := checkDesubChildren_cons_of d207_ok d198_l1_ok
private def d198 : DesubTree := BS 0 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 1) d198 = true := checkDesubTree_branchS_of rfl d198_l0_ok
private def d197_l1 : List DesubTree := d198 :: d197_tl
private theorem d197_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 8) 1 F 1 d197_l1 = true := checkDesubChildren_cons_of d198_ok d197_tl_ok
private def d208 : DesubTree := (DR 4)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2423 (((A0.setP 0 1).setS 1 8).setP 1 0) d208 = true := rfl
private def d197_l0 : List DesubTree := d208 :: d197_l1
private theorem d197_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 8) 1 F 0 d197_l0 = true := checkDesubChildren_cons_of d208_ok d197_l1_ok
private def d197 : DesubTree := BP 1 d197_l0
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 8) d197 = true := checkDesubTree_branchP_of rfl d197_l0_ok
private def d183_l8 : List DesubTree := d197 :: d183_l9
private theorem d183_l8_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 8 d183_l8 = true := checkDesubChildren_cons_of d197_ok d183_l9_ok
private def d209 : DesubTree := (DG 2 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 7) d209 = true := rfl
private def d183_l7 : List DesubTree := d209 :: d183_l8
private theorem d183_l7_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 7 d183_l7 = true := checkDesubChildren_cons_of d209_ok d183_l8_ok
private def d210 : DesubTree := (DG 2 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 6) d210 = true := rfl
private def d183_l6 : List DesubTree := d210 :: d183_l7
private theorem d183_l6_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 6 d183_l6 = true := checkDesubChildren_cons_of d210_ok d183_l7_ok
private def d211 : DesubTree := (DG 2 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 5) d211 = true := rfl
private def d183_l5 : List DesubTree := d211 :: d183_l6
private theorem d183_l5_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 5 d183_l5 = true := checkDesubChildren_cons_of d211_ok d183_l6_ok
private def d212 : DesubTree := (DG 2 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 4) d212 = true := rfl
private def d183_l4 : List DesubTree := d212 :: d183_l5
private theorem d183_l4_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 4 d183_l4 = true := checkDesubChildren_cons_of d212_ok d183_l5_ok
private def d213 : DesubTree := (DG 2 0)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 3) d213 = true := rfl
private def d183_l3 : List DesubTree := d213 :: d183_l4
private theorem d183_l3_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 3 d183_l3 = true := checkDesubChildren_cons_of d213_ok d183_l4_ok
private def d214 : DesubTree := (DG 2 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 2) d214 = true := rfl
private def d183_l2 : List DesubTree := d214 :: d183_l3
private theorem d183_l2_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 2 d183_l2 = true := checkDesubChildren_cons_of d214_ok d183_l3_ok
private def d215 : DesubTree := (DG 2 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 1) d215 = true := rfl
private def d183_l1 : List DesubTree := d215 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 1 d183_l1 = true := checkDesubChildren_cons_of d215_ok d183_l2_ok
private def d216 : DesubTree := (DG 2 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2423 ((A0.setP 0 1).setS 1 0) d216 = true := rfl
private def d183_l0 : List DesubTree := d216 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 (A0.setP 0 1) 1 T 0 d183_l0 = true := checkDesubChildren_cons_of d216_ok d183_l1_ok
private def d183 : DesubTree := BS 1 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2423 (A0.setP 0 1) d183 = true := checkDesubTree_branchS_of rfl d183_l0_ok
private def d182_l1 : List DesubTree := d183 :: d182_tl
private theorem d182_l1_ok : checkDesubChildren certSigmaS1Tbl st_2423 A0 0 F 1 d182_l1 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d217 : DesubTree := (DR 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2423 (A0.setP 0 0) d217 = true := rfl
private def d182_l0 : List DesubTree := d217 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS1Tbl st_2423 A0 0 F 0 d182_l0 = true := checkDesubChildren_cons_of d217_ok d182_l1_ok
private def d182 : DesubTree := BP 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2423 A0 d182 = true := checkDesubTree_branchP_of rfl d182_l0_ok
private theorem st_2423_ok : ∃ st mv, certSigmaS1Tbl.get 2423 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2423) (mv := MD d182) rfl (checkSigmaMove_desub_of rfl d182_ok)

private def st_2424 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d218_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS1Tbl st_2424 A0 0 F 2 d218_tl = true := rfl
private def d219_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d219_tl_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 9 d219_tl = true := rfl
private def d220 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 8) d220 = true := rfl
private def d219_l8 : List DesubTree := d220 :: d219_tl
private theorem d219_l8_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 8 d219_l8 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 7) d221 = true := rfl
private def d219_l7 : List DesubTree := d221 :: d219_l8
private theorem d219_l7_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 7 d219_l7 = true := checkDesubChildren_cons_of d221_ok d219_l8_ok
private def d222 : DesubTree := (DL 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 6) d222 = true := rfl
private def d219_l6 : List DesubTree := d222 :: d219_l7
private theorem d219_l6_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 6 d219_l6 = true := checkDesubChildren_cons_of d222_ok d219_l7_ok
private def d223 : DesubTree := (DL 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 5) d223 = true := rfl
private def d219_l5 : List DesubTree := d223 :: d219_l6
private theorem d219_l5_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 5 d219_l5 = true := checkDesubChildren_cons_of d223_ok d219_l6_ok
private def d224 : DesubTree := (DL 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 4) d224 = true := rfl
private def d219_l4 : List DesubTree := d224 :: d219_l5
private theorem d219_l4_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 4 d219_l4 = true := checkDesubChildren_cons_of d224_ok d219_l5_ok
private def d225 : DesubTree := (DL 0)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 3) d225 = true := rfl
private def d219_l3 : List DesubTree := d225 :: d219_l4
private theorem d219_l3_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 3 d219_l3 = true := checkDesubChildren_cons_of d225_ok d219_l4_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 2) d226 = true := rfl
private def d219_l2 : List DesubTree := d226 :: d219_l3
private theorem d219_l2_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 2 d219_l2 = true := checkDesubChildren_cons_of d226_ok d219_l3_ok
private def d227 : DesubTree := (DL 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 1) d227 = true := rfl
private def d219_l1 : List DesubTree := d227 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 1 d219_l1 = true := checkDesubChildren_cons_of d227_ok d219_l2_ok
private def d228 : DesubTree := (DL 0)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2424 ((A0.setP 0 1).setS 0 0) d228 = true := rfl
private def d219_l0 : List DesubTree := d228 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS1Tbl st_2424 (A0.setP 0 1) 0 T 0 d219_l0 = true := checkDesubChildren_cons_of d228_ok d219_l1_ok
private def d219 : DesubTree := BS 0 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2424 (A0.setP 0 1) d219 = true := checkDesubTree_branchS_of rfl d219_l0_ok
private def d218_l1 : List DesubTree := d219 :: d218_tl
private theorem d218_l1_ok : checkDesubChildren certSigmaS1Tbl st_2424 A0 0 F 1 d218_l1 = true := checkDesubChildren_cons_of d219_ok d218_tl_ok
private def d229 : DesubTree := (DR 0)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2424 (A0.setP 0 0) d229 = true := rfl
private def d218_l0 : List DesubTree := d229 :: d218_l1
private theorem d218_l0_ok : checkDesubChildren certSigmaS1Tbl st_2424 A0 0 F 0 d218_l0 = true := checkDesubChildren_cons_of d229_ok d218_l1_ok
private def d218 : DesubTree := BP 0 d218_l0
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2424 A0 d218 = true := checkDesubTree_branchP_of rfl d218_l0_ok
private theorem st_2424_ok : ∃ st mv, certSigmaS1Tbl.get 2424 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2424) (mv := MD d218) rfl (checkSigmaMove_desub_of rfl d218_ok)

private def st_2425 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d230_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d230_tl_ok : checkDesubChildren certSigmaS1Tbl st_2425 A0 0 F 2 d230_tl = true := rfl
private def d231_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d231_tl_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 9 d231_tl = true := rfl
private def d232 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 8) d232 = true := rfl
private def d231_l8 : List DesubTree := d232 :: d231_tl
private theorem d231_l8_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 8 d231_l8 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 7) d233 = true := rfl
private def d231_l7 : List DesubTree := d233 :: d231_l8
private theorem d231_l7_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 7 d231_l7 = true := checkDesubChildren_cons_of d233_ok d231_l8_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 6) d234 = true := rfl
private def d231_l6 : List DesubTree := d234 :: d231_l7
private theorem d231_l6_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 6 d231_l6 = true := checkDesubChildren_cons_of d234_ok d231_l7_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 5) d235 = true := rfl
private def d231_l5 : List DesubTree := d235 :: d231_l6
private theorem d231_l5_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 5 d231_l5 = true := checkDesubChildren_cons_of d235_ok d231_l6_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 4) d236 = true := rfl
private def d231_l4 : List DesubTree := d236 :: d231_l5
private theorem d231_l4_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 4 d231_l4 = true := checkDesubChildren_cons_of d236_ok d231_l5_ok
private def d237 : DesubTree := (DL 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 3) d237 = true := rfl
private def d231_l3 : List DesubTree := d237 :: d231_l4
private theorem d231_l3_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 3 d231_l3 = true := checkDesubChildren_cons_of d237_ok d231_l4_ok
private def d238 : DesubTree := (DL 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 2) d238 = true := rfl
private def d231_l2 : List DesubTree := d238 :: d231_l3
private theorem d231_l2_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 2 d231_l2 = true := checkDesubChildren_cons_of d238_ok d231_l3_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 1) d239 = true := rfl
private def d231_l1 : List DesubTree := d239 :: d231_l2
private theorem d231_l1_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 1 d231_l1 = true := checkDesubChildren_cons_of d239_ok d231_l2_ok
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2425 ((A0.setP 0 1).setS 0 0) d240 = true := rfl
private def d231_l0 : List DesubTree := d240 :: d231_l1
private theorem d231_l0_ok : checkDesubChildren certSigmaS1Tbl st_2425 (A0.setP 0 1) 0 T 0 d231_l0 = true := checkDesubChildren_cons_of d240_ok d231_l1_ok
private def d231 : DesubTree := BS 0 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2425 (A0.setP 0 1) d231 = true := checkDesubTree_branchS_of rfl d231_l0_ok
private def d230_l1 : List DesubTree := d231 :: d230_tl
private theorem d230_l1_ok : checkDesubChildren certSigmaS1Tbl st_2425 A0 0 F 1 d230_l1 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d241 : DesubTree := (DR 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2425 (A0.setP 0 0) d241 = true := rfl
private def d230_l0 : List DesubTree := d241 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS1Tbl st_2425 A0 0 F 0 d230_l0 = true := checkDesubChildren_cons_of d241_ok d230_l1_ok
private def d230 : DesubTree := BP 0 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2425 A0 d230 = true := checkDesubTree_branchP_of rfl d230_l0_ok
private theorem st_2425_ok : ∃ st mv, certSigmaS1Tbl.get 2425 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2425) (mv := MD d230) rfl (checkSigmaMove_desub_of rfl d230_ok)

private def st_2426 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d242_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl st_2426 A0 0 F 0 d242_tl = true := rfl
private def d242 : DesubTree := BP 0 d242_tl
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2426 A0 d242 = true := checkDesubTree_branchP_of rfl d242_tl_ok
private theorem st_2426_ok : ∃ st mv, certSigmaS1Tbl.get 2426 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2426) (mv := MD d242) rfl (checkSigmaMove_desub_of rfl d242_ok)

private def st_2427 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 3)
private def d243_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d243_tl_ok : checkDesubChildren certSigmaS1Tbl st_2427 A0 0 F 2 d243_tl = true := rfl
private def d244_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d244_tl_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 9 d244_tl = true := rfl
private def d245 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 8) d245 = true := rfl
private def d244_l8 : List DesubTree := d245 :: d244_tl
private theorem d244_l8_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 8 d244_l8 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 7) d246 = true := rfl
private def d244_l7 : List DesubTree := d246 :: d244_l8
private theorem d244_l7_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 7 d244_l7 = true := checkDesubChildren_cons_of d246_ok d244_l8_ok
private def d247 : DesubTree := (DL 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 6) d247 = true := rfl
private def d244_l6 : List DesubTree := d247 :: d244_l7
private theorem d244_l6_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 6 d244_l6 = true := checkDesubChildren_cons_of d247_ok d244_l7_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 5) d248 = true := rfl
private def d244_l5 : List DesubTree := d248 :: d244_l6
private theorem d244_l5_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 5 d244_l5 = true := checkDesubChildren_cons_of d248_ok d244_l6_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 4) d249 = true := rfl
private def d244_l4 : List DesubTree := d249 :: d244_l5
private theorem d244_l4_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 4 d244_l4 = true := checkDesubChildren_cons_of d249_ok d244_l5_ok
private def d250 : DesubTree := (DL 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 3) d250 = true := rfl
private def d244_l3 : List DesubTree := d250 :: d244_l4
private theorem d244_l3_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 3 d244_l3 = true := checkDesubChildren_cons_of d250_ok d244_l4_ok
private def d251 : DesubTree := (DL 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 2) d251 = true := rfl
private def d244_l2 : List DesubTree := d251 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 2 d244_l2 = true := checkDesubChildren_cons_of d251_ok d244_l3_ok
private def d252 : DesubTree := (DL 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 1) d252 = true := rfl
private def d244_l1 : List DesubTree := d252 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 1 d244_l1 = true := checkDesubChildren_cons_of d252_ok d244_l2_ok
private def d253 : DesubTree := (DL 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2427 ((A0.setP 0 1).setS 0 0) d253 = true := rfl
private def d244_l0 : List DesubTree := d253 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS1Tbl st_2427 (A0.setP 0 1) 0 T 0 d244_l0 = true := checkDesubChildren_cons_of d253_ok d244_l1_ok
private def d244 : DesubTree := BS 0 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2427 (A0.setP 0 1) d244 = true := checkDesubTree_branchS_of rfl d244_l0_ok
private def d243_l1 : List DesubTree := d244 :: d243_tl
private theorem d243_l1_ok : checkDesubChildren certSigmaS1Tbl st_2427 A0 0 F 1 d243_l1 = true := checkDesubChildren_cons_of d244_ok d243_tl_ok
private def d254 : DesubTree := (DR 0)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2427 (A0.setP 0 0) d254 = true := rfl
private def d243_l0 : List DesubTree := d254 :: d243_l1
private theorem d243_l0_ok : checkDesubChildren certSigmaS1Tbl st_2427 A0 0 F 0 d243_l0 = true := checkDesubChildren_cons_of d254_ok d243_l1_ok
private def d243 : DesubTree := BP 0 d243_l0
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2427 A0 d243 = true := checkDesubTree_branchP_of rfl d243_l0_ok
private theorem st_2427_ok : ∃ st mv, certSigmaS1Tbl.get 2427 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2427) (mv := MD d243) rfl (checkSigmaMove_desub_of rfl d243_ok)

private def sl0 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2428 sl0 = true := rfl

private def st_2429 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 3)
private def d255_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d255_tl_ok : checkDesubChildren certSigmaS1Tbl st_2429 A0 0 T 0 d255_tl = true := rfl
private def d255 : DesubTree := BS 0 d255_tl
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2429 A0 d255 = true := checkDesubTree_branchS_of rfl d255_tl_ok
private theorem st_2429_ok : ∃ st mv, certSigmaS1Tbl.get 2429 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2429) (mv := MD d255) rfl (checkSigmaMove_desub_of rfl d255_ok)

private def st_2430 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 7)
private def d256_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d256_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 A0 0 F 2 d256_tl = true := rfl
private def d257_tl : List DesubTree := []
private theorem d257_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 11 d257_tl = true := rfl
private def d258_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 10) 1 F 2 d258_tl = true := rfl
private def d259_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d259_tl = true := rfl
private def d260 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d260 = true := rfl
private def d259_l8 : List DesubTree := d260 :: d259_tl
private theorem d259_l8_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d259_l8 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d261 = true := rfl
private def d259_l7 : List DesubTree := d261 :: d259_l8
private theorem d259_l7_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d259_l7 = true := checkDesubChildren_cons_of d261_ok d259_l8_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d262 = true := rfl
private def d259_l6 : List DesubTree := d262 :: d259_l7
private theorem d259_l6_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d259_l6 = true := checkDesubChildren_cons_of d262_ok d259_l7_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d263 = true := rfl
private def d259_l5 : List DesubTree := d263 :: d259_l6
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d259_l5 = true := checkDesubChildren_cons_of d263_ok d259_l6_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d264 = true := rfl
private def d259_l4 : List DesubTree := d264 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d259_l4 = true := checkDesubChildren_cons_of d264_ok d259_l5_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d265 = true := rfl
private def d259_l3 : List DesubTree := d265 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d259_l3 = true := checkDesubChildren_cons_of d265_ok d259_l4_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d266 = true := rfl
private def d259_l2 : List DesubTree := d266 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d259_l2 = true := checkDesubChildren_cons_of d266_ok d259_l3_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d267 = true := rfl
private def d259_l1 : List DesubTree := d267 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d259_l1 = true := checkDesubChildren_cons_of d267_ok d259_l2_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d268 = true := rfl
private def d259_l0 : List DesubTree := d268 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d259_l0 = true := checkDesubChildren_cons_of d268_ok d259_l1_ok
private def d259 : DesubTree := BS 0 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 1) d259 = true := checkDesubTree_branchS_of rfl d259_l0_ok
private def d258_l1 : List DesubTree := d259 :: d258_tl
private theorem d258_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 10) 1 F 1 d258_l1 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d269 : DesubTree := (DR 4)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 10).setP 1 0) d269 = true := rfl
private def d258_l0 : List DesubTree := d269 :: d258_l1
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 10) 1 F 0 d258_l0 = true := checkDesubChildren_cons_of d269_ok d258_l1_ok
private def d258 : DesubTree := BP 1 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 10) d258 = true := checkDesubTree_branchP_of rfl d258_l0_ok
private def d257_l10 : List DesubTree := d258 :: d257_tl
private theorem d257_l10_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 10 d257_l10 = true := checkDesubChildren_cons_of d258_ok d257_tl_ok
private def d270 : DesubTree := (DG 2 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 9) d270 = true := rfl
private def d257_l9 : List DesubTree := d270 :: d257_l10
private theorem d257_l9_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 9 d257_l9 = true := checkDesubChildren_cons_of d270_ok d257_l10_ok
private def d271_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 8) 1 F 2 d271_tl = true := rfl
private def d272_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d272_tl_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d272_tl = true := rfl
private def d273 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d273 = true := rfl
private def d272_l8 : List DesubTree := d273 :: d272_tl
private theorem d272_l8_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d272_l8 = true := checkDesubChildren_cons_of d273_ok d272_tl_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d274 = true := rfl
private def d272_l7 : List DesubTree := d274 :: d272_l8
private theorem d272_l7_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d272_l7 = true := checkDesubChildren_cons_of d274_ok d272_l8_ok
private def d275 : DesubTree := (DL 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d275 = true := rfl
private def d272_l6 : List DesubTree := d275 :: d272_l7
private theorem d272_l6_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d272_l6 = true := checkDesubChildren_cons_of d275_ok d272_l7_ok
private def d276 : DesubTree := (DL 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d276 = true := rfl
private def d272_l5 : List DesubTree := d276 :: d272_l6
private theorem d272_l5_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d272_l5 = true := checkDesubChildren_cons_of d276_ok d272_l6_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d277 = true := rfl
private def d272_l4 : List DesubTree := d277 :: d272_l5
private theorem d272_l4_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d272_l4 = true := checkDesubChildren_cons_of d277_ok d272_l5_ok
private def d278 : DesubTree := (DL 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d278 = true := rfl
private def d272_l3 : List DesubTree := d278 :: d272_l4
private theorem d272_l3_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d272_l3 = true := checkDesubChildren_cons_of d278_ok d272_l4_ok
private def d279 : DesubTree := (DL 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d279 = true := rfl
private def d272_l2 : List DesubTree := d279 :: d272_l3
private theorem d272_l2_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d272_l2 = true := checkDesubChildren_cons_of d279_ok d272_l3_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d280 = true := rfl
private def d272_l1 : List DesubTree := d280 :: d272_l2
private theorem d272_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d272_l1 = true := checkDesubChildren_cons_of d280_ok d272_l2_ok
private def d281 : DesubTree := (DL 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2430 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d281 = true := rfl
private def d272_l0 : List DesubTree := d281 :: d272_l1
private theorem d272_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d272_l0 = true := checkDesubChildren_cons_of d281_ok d272_l1_ok
private def d272 : DesubTree := BS 0 d272_l0
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 1) d272 = true := checkDesubTree_branchS_of rfl d272_l0_ok
private def d271_l1 : List DesubTree := d272 :: d271_tl
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 8) 1 F 1 d271_l1 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d282 : DesubTree := (DR 4)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2430 (((A0.setP 0 1).setS 1 8).setP 1 0) d282 = true := rfl
private def d271_l0 : List DesubTree := d282 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 8) 1 F 0 d271_l0 = true := checkDesubChildren_cons_of d282_ok d271_l1_ok
private def d271 : DesubTree := BP 1 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 8) d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def d257_l8 : List DesubTree := d271 :: d257_l9
private theorem d257_l8_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 8 d257_l8 = true := checkDesubChildren_cons_of d271_ok d257_l9_ok
private def d283 : DesubTree := (DG 2 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 7) d283 = true := rfl
private def d257_l7 : List DesubTree := d283 :: d257_l8
private theorem d257_l7_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 7 d257_l7 = true := checkDesubChildren_cons_of d283_ok d257_l8_ok
private def d284 : DesubTree := (DG 2 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 6) d284 = true := rfl
private def d257_l6 : List DesubTree := d284 :: d257_l7
private theorem d257_l6_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 6 d257_l6 = true := checkDesubChildren_cons_of d284_ok d257_l7_ok
private def d285 : DesubTree := (DG 2 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 5) d285 = true := rfl
private def d257_l5 : List DesubTree := d285 :: d257_l6
private theorem d257_l5_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 5 d257_l5 = true := checkDesubChildren_cons_of d285_ok d257_l6_ok
private def d286 : DesubTree := (DG 2 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 4) d286 = true := rfl
private def d257_l4 : List DesubTree := d286 :: d257_l5
private theorem d257_l4_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 4 d257_l4 = true := checkDesubChildren_cons_of d286_ok d257_l5_ok
private def d287 : DesubTree := (DG 2 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 3) d287 = true := rfl
private def d257_l3 : List DesubTree := d287 :: d257_l4
private theorem d257_l3_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 3 d257_l3 = true := checkDesubChildren_cons_of d287_ok d257_l4_ok
private def d288 : DesubTree := (DG 2 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 2) d288 = true := rfl
private def d257_l2 : List DesubTree := d288 :: d257_l3
private theorem d257_l2_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 2 d257_l2 = true := checkDesubChildren_cons_of d288_ok d257_l3_ok
private def d289 : DesubTree := (DG 2 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 1) d289 = true := rfl
private def d257_l1 : List DesubTree := d289 :: d257_l2
private theorem d257_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 1 d257_l1 = true := checkDesubChildren_cons_of d289_ok d257_l2_ok
private def d290 : DesubTree := (DG 2 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2430 ((A0.setP 0 1).setS 1 0) d290 = true := rfl
private def d257_l0 : List DesubTree := d290 :: d257_l1
private theorem d257_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 (A0.setP 0 1) 1 T 0 d257_l0 = true := checkDesubChildren_cons_of d290_ok d257_l1_ok
private def d257 : DesubTree := BS 1 d257_l0
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2430 (A0.setP 0 1) d257 = true := checkDesubTree_branchS_of rfl d257_l0_ok
private def d256_l1 : List DesubTree := d257 :: d256_tl
private theorem d256_l1_ok : checkDesubChildren certSigmaS1Tbl st_2430 A0 0 F 1 d256_l1 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d291 : DesubTree := (DR 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2430 (A0.setP 0 0) d291 = true := rfl
private def d256_l0 : List DesubTree := d291 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS1Tbl st_2430 A0 0 F 0 d256_l0 = true := checkDesubChildren_cons_of d291_ok d256_l1_ok
private def d256 : DesubTree := BP 0 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2430 A0 d256 = true := checkDesubTree_branchP_of rfl d256_l0_ok
private theorem st_2430_ok : ∃ st mv, certSigmaS1Tbl.get 2430 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2430) (mv := MD d256) rfl (checkSigmaMove_desub_of rfl d256_ok)

private def st_2431 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d292_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d292_tl_ok : checkDesubChildren certSigmaS1Tbl st_2431 A0 0 F 2 d292_tl = true := rfl
private def d293_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d293_tl_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 9 d293_tl = true := rfl
private def d294 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 8) d294 = true := rfl
private def d293_l8 : List DesubTree := d294 :: d293_tl
private theorem d293_l8_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 8 d293_l8 = true := checkDesubChildren_cons_of d294_ok d293_tl_ok
private def d295 : DesubTree := (DL 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 7) d295 = true := rfl
private def d293_l7 : List DesubTree := d295 :: d293_l8
private theorem d293_l7_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 7 d293_l7 = true := checkDesubChildren_cons_of d295_ok d293_l8_ok
private def d296 : DesubTree := (DL 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 6) d296 = true := rfl
private def d293_l6 : List DesubTree := d296 :: d293_l7
private theorem d293_l6_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 6 d293_l6 = true := checkDesubChildren_cons_of d296_ok d293_l7_ok
private def d297 : DesubTree := (DL 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 5) d297 = true := rfl
private def d293_l5 : List DesubTree := d297 :: d293_l6
private theorem d293_l5_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 5 d293_l5 = true := checkDesubChildren_cons_of d297_ok d293_l6_ok
private def d298 : DesubTree := (DL 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 4) d298 = true := rfl
private def d293_l4 : List DesubTree := d298 :: d293_l5
private theorem d293_l4_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 4 d293_l4 = true := checkDesubChildren_cons_of d298_ok d293_l5_ok
private def d299 : DesubTree := (DL 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 3) d299 = true := rfl
private def d293_l3 : List DesubTree := d299 :: d293_l4
private theorem d293_l3_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 3 d293_l3 = true := checkDesubChildren_cons_of d299_ok d293_l4_ok
private def d300 : DesubTree := (DL 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 2) d300 = true := rfl
private def d293_l2 : List DesubTree := d300 :: d293_l3
private theorem d293_l2_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 2 d293_l2 = true := checkDesubChildren_cons_of d300_ok d293_l3_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 1) d301 = true := rfl
private def d293_l1 : List DesubTree := d301 :: d293_l2
private theorem d293_l1_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 1 d293_l1 = true := checkDesubChildren_cons_of d301_ok d293_l2_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2431 ((A0.setP 0 1).setS 0 0) d302 = true := rfl
private def d293_l0 : List DesubTree := d302 :: d293_l1
private theorem d293_l0_ok : checkDesubChildren certSigmaS1Tbl st_2431 (A0.setP 0 1) 0 T 0 d293_l0 = true := checkDesubChildren_cons_of d302_ok d293_l1_ok
private def d293 : DesubTree := BS 0 d293_l0
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2431 (A0.setP 0 1) d293 = true := checkDesubTree_branchS_of rfl d293_l0_ok
private def d292_l1 : List DesubTree := d293 :: d292_tl
private theorem d292_l1_ok : checkDesubChildren certSigmaS1Tbl st_2431 A0 0 F 1 d292_l1 = true := checkDesubChildren_cons_of d293_ok d292_tl_ok
private def d303 : DesubTree := (DR 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2431 (A0.setP 0 0) d303 = true := rfl
private def d292_l0 : List DesubTree := d303 :: d292_l1
private theorem d292_l0_ok : checkDesubChildren certSigmaS1Tbl st_2431 A0 0 F 0 d292_l0 = true := checkDesubChildren_cons_of d303_ok d292_l1_ok
private def d292 : DesubTree := BP 0 d292_l0
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2431 A0 d292 = true := checkDesubTree_branchP_of rfl d292_l0_ok
private theorem st_2431_ok : ∃ st mv, certSigmaS1Tbl.get 2431 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2431) (mv := MD d292) rfl (checkSigmaMove_desub_of rfl d292_ok)

private def st_2432 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d304_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d304_tl_ok : checkDesubChildren certSigmaS1Tbl st_2432 A0 0 F 2 d304_tl = true := rfl
private def d305_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d305_tl_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 9 d305_tl = true := rfl
private def d306 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 8) d306 = true := rfl
private def d305_l8 : List DesubTree := d306 :: d305_tl
private theorem d305_l8_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 8 d305_l8 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 7) d307 = true := rfl
private def d305_l7 : List DesubTree := d307 :: d305_l8
private theorem d305_l7_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 7 d305_l7 = true := checkDesubChildren_cons_of d307_ok d305_l8_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 6) d308 = true := rfl
private def d305_l6 : List DesubTree := d308 :: d305_l7
private theorem d305_l6_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 6 d305_l6 = true := checkDesubChildren_cons_of d308_ok d305_l7_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 5) d309 = true := rfl
private def d305_l5 : List DesubTree := d309 :: d305_l6
private theorem d305_l5_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 5 d305_l5 = true := checkDesubChildren_cons_of d309_ok d305_l6_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 4) d310 = true := rfl
private def d305_l4 : List DesubTree := d310 :: d305_l5
private theorem d305_l4_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 4 d305_l4 = true := checkDesubChildren_cons_of d310_ok d305_l5_ok
private def d311 : DesubTree := (DL 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 3) d311 = true := rfl
private def d305_l3 : List DesubTree := d311 :: d305_l4
private theorem d305_l3_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 3 d305_l3 = true := checkDesubChildren_cons_of d311_ok d305_l4_ok
private def d312 : DesubTree := (DL 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 2) d312 = true := rfl
private def d305_l2 : List DesubTree := d312 :: d305_l3
private theorem d305_l2_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 2 d305_l2 = true := checkDesubChildren_cons_of d312_ok d305_l3_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 1) d313 = true := rfl
private def d305_l1 : List DesubTree := d313 :: d305_l2
private theorem d305_l1_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 1 d305_l1 = true := checkDesubChildren_cons_of d313_ok d305_l2_ok
private def d314 : DesubTree := (DL 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2432 ((A0.setP 0 1).setS 0 0) d314 = true := rfl
private def d305_l0 : List DesubTree := d314 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS1Tbl st_2432 (A0.setP 0 1) 0 T 0 d305_l0 = true := checkDesubChildren_cons_of d314_ok d305_l1_ok
private def d305 : DesubTree := BS 0 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2432 (A0.setP 0 1) d305 = true := checkDesubTree_branchS_of rfl d305_l0_ok
private def d304_l1 : List DesubTree := d305 :: d304_tl
private theorem d304_l1_ok : checkDesubChildren certSigmaS1Tbl st_2432 A0 0 F 1 d304_l1 = true := checkDesubChildren_cons_of d305_ok d304_tl_ok
private def d315 : DesubTree := (DR 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2432 (A0.setP 0 0) d315 = true := rfl
private def d304_l0 : List DesubTree := d315 :: d304_l1
private theorem d304_l0_ok : checkDesubChildren certSigmaS1Tbl st_2432 A0 0 F 0 d304_l0 = true := checkDesubChildren_cons_of d315_ok d304_l1_ok
private def d304 : DesubTree := BP 0 d304_l0
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2432 A0 d304 = true := checkDesubTree_branchP_of rfl d304_l0_ok
private theorem st_2432_ok : ∃ st mv, certSigmaS1Tbl.get 2432 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2432) (mv := MD d304) rfl (checkSigmaMove_desub_of rfl d304_ok)

private def st_2433 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 3)
private def d316_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS1Tbl st_2433 A0 0 F 2 d316_tl = true := rfl
private def d317_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d317_tl_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 9 d317_tl = true := rfl
private def d318 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 8) d318 = true := rfl
private def d317_l8 : List DesubTree := d318 :: d317_tl
private theorem d317_l8_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 8 d317_l8 = true := checkDesubChildren_cons_of d318_ok d317_tl_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 7) d319 = true := rfl
private def d317_l7 : List DesubTree := d319 :: d317_l8
private theorem d317_l7_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 7 d317_l7 = true := checkDesubChildren_cons_of d319_ok d317_l8_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 6) d320 = true := rfl
private def d317_l6 : List DesubTree := d320 :: d317_l7
private theorem d317_l6_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 6 d317_l6 = true := checkDesubChildren_cons_of d320_ok d317_l7_ok
private def d321 : DesubTree := (DL 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 5) d321 = true := rfl
private def d317_l5 : List DesubTree := d321 :: d317_l6
private theorem d317_l5_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 5 d317_l5 = true := checkDesubChildren_cons_of d321_ok d317_l6_ok
private def d322 : DesubTree := (DL 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 4) d322 = true := rfl
private def d317_l4 : List DesubTree := d322 :: d317_l5
private theorem d317_l4_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 4 d317_l4 = true := checkDesubChildren_cons_of d322_ok d317_l5_ok
private def d323 : DesubTree := (DL 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 3) d323 = true := rfl
private def d317_l3 : List DesubTree := d323 :: d317_l4
private theorem d317_l3_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 3 d317_l3 = true := checkDesubChildren_cons_of d323_ok d317_l4_ok
private def d324 : DesubTree := (DL 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 2) d324 = true := rfl
private def d317_l2 : List DesubTree := d324 :: d317_l3
private theorem d317_l2_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 2 d317_l2 = true := checkDesubChildren_cons_of d324_ok d317_l3_ok
private def d325 : DesubTree := (DL 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 1) d325 = true := rfl
private def d317_l1 : List DesubTree := d325 :: d317_l2
private theorem d317_l1_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 1 d317_l1 = true := checkDesubChildren_cons_of d325_ok d317_l2_ok
private def d326 : DesubTree := (DL 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2433 ((A0.setP 0 1).setS 0 0) d326 = true := rfl
private def d317_l0 : List DesubTree := d326 :: d317_l1
private theorem d317_l0_ok : checkDesubChildren certSigmaS1Tbl st_2433 (A0.setP 0 1) 0 T 0 d317_l0 = true := checkDesubChildren_cons_of d326_ok d317_l1_ok
private def d317 : DesubTree := BS 0 d317_l0
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2433 (A0.setP 0 1) d317 = true := checkDesubTree_branchS_of rfl d317_l0_ok
private def d316_l1 : List DesubTree := d317 :: d316_tl
private theorem d316_l1_ok : checkDesubChildren certSigmaS1Tbl st_2433 A0 0 F 1 d316_l1 = true := checkDesubChildren_cons_of d317_ok d316_tl_ok
private def d327 : DesubTree := (DR 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2433 (A0.setP 0 0) d327 = true := rfl
private def d316_l0 : List DesubTree := d327 :: d316_l1
private theorem d316_l0_ok : checkDesubChildren certSigmaS1Tbl st_2433 A0 0 F 0 d316_l0 = true := checkDesubChildren_cons_of d327_ok d316_l1_ok
private def d316 : DesubTree := BP 0 d316_l0
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2433 A0 d316 = true := checkDesubTree_branchP_of rfl d316_l0_ok
private theorem st_2433_ok : ∃ st mv, certSigmaS1Tbl.get 2433 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2433) (mv := MD d316) rfl (checkSigmaMove_desub_of rfl d316_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2434 sl1 = true := rfl

private def st_2436 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def d328_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl st_2436 A0 0 F 2 d328_tl = true := rfl
private def d329_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d329_tl_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 9 d329_tl = true := rfl
private def d330 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 8) d330 = true := rfl
private def d329_l8 : List DesubTree := d330 :: d329_tl
private theorem d329_l8_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 8 d329_l8 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 7) d331 = true := rfl
private def d329_l7 : List DesubTree := d331 :: d329_l8
private theorem d329_l7_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 7 d329_l7 = true := checkDesubChildren_cons_of d331_ok d329_l8_ok
private def d332 : DesubTree := (DL 0)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 6) d332 = true := rfl
private def d329_l6 : List DesubTree := d332 :: d329_l7
private theorem d329_l6_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 6 d329_l6 = true := checkDesubChildren_cons_of d332_ok d329_l7_ok
private def d333 : DesubTree := (DL 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 5) d333 = true := rfl
private def d329_l5 : List DesubTree := d333 :: d329_l6
private theorem d329_l5_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 5 d329_l5 = true := checkDesubChildren_cons_of d333_ok d329_l6_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 4) d334 = true := rfl
private def d329_l4 : List DesubTree := d334 :: d329_l5
private theorem d329_l4_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 4 d329_l4 = true := checkDesubChildren_cons_of d334_ok d329_l5_ok
private def d335 : DesubTree := (DL 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 3) d335 = true := rfl
private def d329_l3 : List DesubTree := d335 :: d329_l4
private theorem d329_l3_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 3 d329_l3 = true := checkDesubChildren_cons_of d335_ok d329_l4_ok
private def d336 : DesubTree := (DL 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 2) d336 = true := rfl
private def d329_l2 : List DesubTree := d336 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 2 d329_l2 = true := checkDesubChildren_cons_of d336_ok d329_l3_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 1) d337 = true := rfl
private def d329_l1 : List DesubTree := d337 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 1 d329_l1 = true := checkDesubChildren_cons_of d337_ok d329_l2_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2436 ((A0.setP 0 1).setS 0 0) d338 = true := rfl
private def d329_l0 : List DesubTree := d338 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS1Tbl st_2436 (A0.setP 0 1) 0 T 0 d329_l0 = true := checkDesubChildren_cons_of d338_ok d329_l1_ok
private def d329 : DesubTree := BS 0 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2436 (A0.setP 0 1) d329 = true := checkDesubTree_branchS_of rfl d329_l0_ok
private def d328_l1 : List DesubTree := d329 :: d328_tl
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl st_2436 A0 0 F 1 d328_l1 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d339 : DesubTree := (DR 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2436 (A0.setP 0 0) d339 = true := rfl
private def d328_l0 : List DesubTree := d339 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl st_2436 A0 0 F 0 d328_l0 = true := checkDesubChildren_cons_of d339_ok d328_l1_ok
private def d328 : DesubTree := BP 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2436 A0 d328 = true := checkDesubTree_branchP_of rfl d328_l0_ok
private theorem st_2436_ok : ∃ st mv, certSigmaS1Tbl.get 2436 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2436) (mv := MD d328) rfl (checkSigmaMove_desub_of rfl d328_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2437 sl2 = true := rfl

private def st_2438 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F])] 7)
private def d340_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d340_tl_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 7 d340_tl = true := rfl
private def d341_tl : List DesubTree := [(DG 2 1)]
private theorem d341_tl_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 8 d341_tl = true := rfl
private def d342_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 690 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 7) 1 T 0 d342_tl = true := rfl
private def d342 : DesubTree := BS 1 d342_tl
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 7) d342 = true := checkDesubTree_branchS_of rfl d342_tl_ok
private def d341_l7 : List DesubTree := d342 :: d341_tl
private theorem d341_l7_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 7 d341_l7 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d343 : DesubTree := (DG 2 1)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 6) d343 = true := rfl
private def d341_l6 : List DesubTree := d343 :: d341_l7
private theorem d341_l6_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 6 d341_l6 = true := checkDesubChildren_cons_of d343_ok d341_l7_ok
private def d344 : DesubTree := (DG 2 1)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 5) d344 = true := rfl
private def d341_l5 : List DesubTree := d344 :: d341_l6
private theorem d341_l5_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 5 d341_l5 = true := checkDesubChildren_cons_of d344_ok d341_l6_ok
private def d345 : DesubTree := (DG 2 1)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 4) d345 = true := rfl
private def d341_l4 : List DesubTree := d345 :: d341_l5
private theorem d341_l4_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 4 d341_l4 = true := checkDesubChildren_cons_of d345_ok d341_l5_ok
private def d346 : DesubTree := (DG 2 1)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 3) d346 = true := rfl
private def d341_l3 : List DesubTree := d346 :: d341_l4
private theorem d341_l3_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 3 d341_l3 = true := checkDesubChildren_cons_of d346_ok d341_l4_ok
private def d347 : DesubTree := (DG 2 1)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 2) d347 = true := rfl
private def d341_l2 : List DesubTree := d347 :: d341_l3
private theorem d341_l2_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 2 d341_l2 = true := checkDesubChildren_cons_of d347_ok d341_l3_ok
private def d348 : DesubTree := (DG 2 1)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 1) d348 = true := rfl
private def d341_l1 : List DesubTree := d348 :: d341_l2
private theorem d341_l1_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 1 d341_l1 = true := checkDesubChildren_cons_of d348_ok d341_l2_ok
private def d349 : DesubTree := (DG 2 1)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2438 ((A0.setS 0 6).setP 1 0) d349 = true := rfl
private def d341_l0 : List DesubTree := d349 :: d341_l1
private theorem d341_l0_ok : checkDesubChildren certSigmaS1Tbl st_2438 (A0.setS 0 6) 1 F 0 d341_l0 = true := checkDesubChildren_cons_of d349_ok d341_l1_ok
private def d341 : DesubTree := BP 1 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 6) d341 = true := checkDesubTree_branchP_of rfl d341_l0_ok
private def d340_l6 : List DesubTree := d341 :: d340_tl
private theorem d340_l6_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 6 d340_l6 = true := checkDesubChildren_cons_of d341_ok d340_tl_ok
private def d350 : DesubTree := (DL 0)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 5) d350 = true := rfl
private def d340_l5 : List DesubTree := d350 :: d340_l6
private theorem d340_l5_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 5 d340_l5 = true := checkDesubChildren_cons_of d350_ok d340_l6_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 4) d351 = true := rfl
private def d340_l4 : List DesubTree := d351 :: d340_l5
private theorem d340_l4_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 4 d340_l4 = true := checkDesubChildren_cons_of d351_ok d340_l5_ok
private def d352 : DesubTree := (DL 0)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 3) d352 = true := rfl
private def d340_l3 : List DesubTree := d352 :: d340_l4
private theorem d340_l3_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 3 d340_l3 = true := checkDesubChildren_cons_of d352_ok d340_l4_ok
private def d353 : DesubTree := (DL 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 2) d353 = true := rfl
private def d340_l2 : List DesubTree := d353 :: d340_l3
private theorem d340_l2_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 2 d340_l2 = true := checkDesubChildren_cons_of d353_ok d340_l3_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 1) d354 = true := rfl
private def d340_l1 : List DesubTree := d354 :: d340_l2
private theorem d340_l1_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 1 d340_l1 = true := checkDesubChildren_cons_of d354_ok d340_l2_ok
private def d355 : DesubTree := (DL 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2438 (A0.setS 0 0) d355 = true := rfl
private def d340_l0 : List DesubTree := d355 :: d340_l1
private theorem d340_l0_ok : checkDesubChildren certSigmaS1Tbl st_2438 A0 0 T 0 d340_l0 = true := checkDesubChildren_cons_of d355_ok d340_l1_ok
private def d340 : DesubTree := BS 0 d340_l0
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2438 A0 d340 = true := checkDesubTree_branchS_of rfl d340_l0_ok
private theorem st_2438_ok : ∃ st mv, certSigmaS1Tbl.get 2438 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2438) (mv := MD d340) rfl (checkSigmaMove_desub_of rfl d340_ok)

private def st_2439 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d356_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d356_tl_ok : checkDesubChildren certSigmaS1Tbl st_2439 A0 0 T 0 d356_tl = true := rfl
private def d356 : DesubTree := BS 0 d356_tl
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2439 A0 d356 = true := checkDesubTree_branchS_of rfl d356_tl_ok
private theorem st_2439_ok : ∃ st mv, certSigmaS1Tbl.get 2439 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2439) (mv := MD d356) rfl (checkSigmaMove_desub_of rfl d356_ok)

private def st_2440 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d357_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d357_tl_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 7 d357_tl = true := rfl
private def d358_tl : List DesubTree := [(DG 2 1)]
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 8 d358_tl = true := rfl
private def d359_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1051 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d359_tl_ok : checkDesubChildren certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 7) 1 T 0 d359_tl = true := rfl
private def d359 : DesubTree := BS 1 d359_tl
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 7) d359 = true := checkDesubTree_branchS_of rfl d359_tl_ok
private def d358_l7 : List DesubTree := d359 :: d358_tl
private theorem d358_l7_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 7 d358_l7 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d360 : DesubTree := (DG 2 1)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 6) d360 = true := rfl
private def d358_l6 : List DesubTree := d360 :: d358_l7
private theorem d358_l6_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 6 d358_l6 = true := checkDesubChildren_cons_of d360_ok d358_l7_ok
private def d361 : DesubTree := (DG 2 1)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 5) d361 = true := rfl
private def d358_l5 : List DesubTree := d361 :: d358_l6
private theorem d358_l5_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 5 d358_l5 = true := checkDesubChildren_cons_of d361_ok d358_l6_ok
private def d362 : DesubTree := (DG 2 1)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 4) d362 = true := rfl
private def d358_l4 : List DesubTree := d362 :: d358_l5
private theorem d358_l4_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 4 d358_l4 = true := checkDesubChildren_cons_of d362_ok d358_l5_ok
private def d363 : DesubTree := (DG 2 1)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 3) d363 = true := rfl
private def d358_l3 : List DesubTree := d363 :: d358_l4
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 3 d358_l3 = true := checkDesubChildren_cons_of d363_ok d358_l4_ok
private def d364 : DesubTree := (DG 2 1)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 2) d364 = true := rfl
private def d358_l2 : List DesubTree := d364 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 2 d358_l2 = true := checkDesubChildren_cons_of d364_ok d358_l3_ok
private def d365 : DesubTree := (DG 2 1)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 1) d365 = true := rfl
private def d358_l1 : List DesubTree := d365 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 1 d358_l1 = true := checkDesubChildren_cons_of d365_ok d358_l2_ok
private def d366 : DesubTree := (DG 2 1)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2440 ((A0.setS 0 6).setP 1 0) d366 = true := rfl
private def d358_l0 : List DesubTree := d366 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl st_2440 (A0.setS 0 6) 1 F 0 d358_l0 = true := checkDesubChildren_cons_of d366_ok d358_l1_ok
private def d358 : DesubTree := BP 1 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 6) d358 = true := checkDesubTree_branchP_of rfl d358_l0_ok
private def d357_l6 : List DesubTree := d358 :: d357_tl
private theorem d357_l6_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 6 d357_l6 = true := checkDesubChildren_cons_of d358_ok d357_tl_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 5) d367 = true := rfl
private def d357_l5 : List DesubTree := d367 :: d357_l6
private theorem d357_l5_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 5 d357_l5 = true := checkDesubChildren_cons_of d367_ok d357_l6_ok
private def d368 : DesubTree := (DL 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 4) d368 = true := rfl
private def d357_l4 : List DesubTree := d368 :: d357_l5
private theorem d357_l4_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 4 d357_l4 = true := checkDesubChildren_cons_of d368_ok d357_l5_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 3) d369 = true := rfl
private def d357_l3 : List DesubTree := d369 :: d357_l4
private theorem d357_l3_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 3 d357_l3 = true := checkDesubChildren_cons_of d369_ok d357_l4_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 2) d370 = true := rfl
private def d357_l2 : List DesubTree := d370 :: d357_l3
private theorem d357_l2_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 2 d357_l2 = true := checkDesubChildren_cons_of d370_ok d357_l3_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 1) d371 = true := rfl
private def d357_l1 : List DesubTree := d371 :: d357_l2
private theorem d357_l1_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 1 d357_l1 = true := checkDesubChildren_cons_of d371_ok d357_l2_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2440 (A0.setS 0 0) d372 = true := rfl
private def d357_l0 : List DesubTree := d372 :: d357_l1
private theorem d357_l0_ok : checkDesubChildren certSigmaS1Tbl st_2440 A0 0 T 0 d357_l0 = true := checkDesubChildren_cons_of d372_ok d357_l1_ok
private def d357 : DesubTree := BS 0 d357_l0
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2440 A0 d357 = true := checkDesubTree_branchS_of rfl d357_l0_ok
private theorem st_2440_ok : ∃ st mv, certSigmaS1Tbl.get 2440 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2440) (mv := MD d357) rfl (checkSigmaMove_desub_of rfl d357_ok)

private def st_2441 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F])] 7)
private def d373_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d373_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 A0 0 F 2 d373_tl = true := rfl
private def d374_tl : List DesubTree := []
private theorem d374_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 11 d374_tl = true := rfl
private def d375_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 10) 1 F 2 d375_tl = true := rfl
private def d376_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d376_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d376_tl = true := rfl
private def d377 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d377 = true := rfl
private def d376_l8 : List DesubTree := d377 :: d376_tl
private theorem d376_l8_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d376_l8 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d378 = true := rfl
private def d376_l7 : List DesubTree := d378 :: d376_l8
private theorem d376_l7_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d376_l7 = true := checkDesubChildren_cons_of d378_ok d376_l8_ok
private def d379 : DesubTree := (DL 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d379 = true := rfl
private def d376_l6 : List DesubTree := d379 :: d376_l7
private theorem d376_l6_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d376_l6 = true := checkDesubChildren_cons_of d379_ok d376_l7_ok
private def d380 : DesubTree := (DL 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d380 = true := rfl
private def d376_l5 : List DesubTree := d380 :: d376_l6
private theorem d376_l5_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d376_l5 = true := checkDesubChildren_cons_of d380_ok d376_l6_ok
private def d381 : DesubTree := (DL 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d381 = true := rfl
private def d376_l4 : List DesubTree := d381 :: d376_l5
private theorem d376_l4_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d376_l4 = true := checkDesubChildren_cons_of d381_ok d376_l5_ok
private def d382 : DesubTree := (DL 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d382 = true := rfl
private def d376_l3 : List DesubTree := d382 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d376_l3 = true := checkDesubChildren_cons_of d382_ok d376_l4_ok
private def d383 : DesubTree := (DL 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d383 = true := rfl
private def d376_l2 : List DesubTree := d383 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d376_l2 = true := checkDesubChildren_cons_of d383_ok d376_l3_ok
private def d384 : DesubTree := (DL 0)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d384 = true := rfl
private def d376_l1 : List DesubTree := d384 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d376_l1 = true := checkDesubChildren_cons_of d384_ok d376_l2_ok
private def d385 : DesubTree := (DL 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d385 = true := rfl
private def d376_l0 : List DesubTree := d385 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d376_l0 = true := checkDesubChildren_cons_of d385_ok d376_l1_ok
private def d376 : DesubTree := BS 0 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 1) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d375_l1 : List DesubTree := d376 :: d375_tl
private theorem d375_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 10) 1 F 1 d375_l1 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d386 : DesubTree := (DR 4)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 10).setP 1 0) d386 = true := rfl
private def d375_l0 : List DesubTree := d386 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 10) 1 F 0 d375_l0 = true := checkDesubChildren_cons_of d386_ok d375_l1_ok
private def d375 : DesubTree := BP 1 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 10) d375 = true := checkDesubTree_branchP_of rfl d375_l0_ok
private def d374_l10 : List DesubTree := d375 :: d374_tl
private theorem d374_l10_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 10 d374_l10 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 9) d387 = true := rfl
private def d374_l9 : List DesubTree := d387 :: d374_l10
private theorem d374_l9_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 9 d374_l9 = true := checkDesubChildren_cons_of d387_ok d374_l10_ok
private def d388_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d388_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 8) 1 F 2 d388_tl = true := rfl
private def d389_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d389_tl_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d389_tl = true := rfl
private def d390 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d390 = true := rfl
private def d389_l8 : List DesubTree := d390 :: d389_tl
private theorem d389_l8_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d389_l8 = true := checkDesubChildren_cons_of d390_ok d389_tl_ok
private def d391 : DesubTree := (DL 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d391 = true := rfl
private def d389_l7 : List DesubTree := d391 :: d389_l8
private theorem d389_l7_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d389_l7 = true := checkDesubChildren_cons_of d391_ok d389_l8_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d392 = true := rfl
private def d389_l6 : List DesubTree := d392 :: d389_l7
private theorem d389_l6_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d389_l6 = true := checkDesubChildren_cons_of d392_ok d389_l7_ok
private def d393 : DesubTree := (DL 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d393 = true := rfl
private def d389_l5 : List DesubTree := d393 :: d389_l6
private theorem d389_l5_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d389_l5 = true := checkDesubChildren_cons_of d393_ok d389_l6_ok
private def d394 : DesubTree := (DL 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d394 = true := rfl
private def d389_l4 : List DesubTree := d394 :: d389_l5
private theorem d389_l4_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d389_l4 = true := checkDesubChildren_cons_of d394_ok d389_l5_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d395 = true := rfl
private def d389_l3 : List DesubTree := d395 :: d389_l4
private theorem d389_l3_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d389_l3 = true := checkDesubChildren_cons_of d395_ok d389_l4_ok
private def d396 : DesubTree := (DL 0)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d396 = true := rfl
private def d389_l2 : List DesubTree := d396 :: d389_l3
private theorem d389_l2_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d389_l2 = true := checkDesubChildren_cons_of d396_ok d389_l3_ok
private def d397 : DesubTree := (DL 0)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d397 = true := rfl
private def d389_l1 : List DesubTree := d397 :: d389_l2
private theorem d389_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d389_l1 = true := checkDesubChildren_cons_of d397_ok d389_l2_ok
private def d398 : DesubTree := (DL 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2441 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d398 = true := rfl
private def d389_l0 : List DesubTree := d398 :: d389_l1
private theorem d389_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d389_l0 = true := checkDesubChildren_cons_of d398_ok d389_l1_ok
private def d389 : DesubTree := BS 0 d389_l0
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 1) d389 = true := checkDesubTree_branchS_of rfl d389_l0_ok
private def d388_l1 : List DesubTree := d389 :: d388_tl
private theorem d388_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 8) 1 F 1 d388_l1 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d399 : DesubTree := (DR 4)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2441 (((A0.setP 0 1).setS 1 8).setP 1 0) d399 = true := rfl
private def d388_l0 : List DesubTree := d399 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 8) 1 F 0 d388_l0 = true := checkDesubChildren_cons_of d399_ok d388_l1_ok
private def d388 : DesubTree := BP 1 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 8) d388 = true := checkDesubTree_branchP_of rfl d388_l0_ok
private def d374_l8 : List DesubTree := d388 :: d374_l9
private theorem d374_l8_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 8 d374_l8 = true := checkDesubChildren_cons_of d388_ok d374_l9_ok
private def d400 : DesubTree := (DG 2 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 7) d400 = true := rfl
private def d374_l7 : List DesubTree := d400 :: d374_l8
private theorem d374_l7_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 7 d374_l7 = true := checkDesubChildren_cons_of d400_ok d374_l8_ok
private def d401 : DesubTree := (DG 2 0)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 6) d401 = true := rfl
private def d374_l6 : List DesubTree := d401 :: d374_l7
private theorem d374_l6_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 6 d374_l6 = true := checkDesubChildren_cons_of d401_ok d374_l7_ok
private def d402 : DesubTree := (DG 2 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 5) d402 = true := rfl
private def d374_l5 : List DesubTree := d402 :: d374_l6
private theorem d374_l5_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 5 d374_l5 = true := checkDesubChildren_cons_of d402_ok d374_l6_ok
private def d403 : DesubTree := (DG 2 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 4) d403 = true := rfl
private def d374_l4 : List DesubTree := d403 :: d374_l5
private theorem d374_l4_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 4 d374_l4 = true := checkDesubChildren_cons_of d403_ok d374_l5_ok
private def d404 : DesubTree := (DG 2 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 3) d404 = true := rfl
private def d374_l3 : List DesubTree := d404 :: d374_l4
private theorem d374_l3_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 3 d374_l3 = true := checkDesubChildren_cons_of d404_ok d374_l4_ok
private def d405 : DesubTree := (DG 2 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 2) d405 = true := rfl
private def d374_l2 : List DesubTree := d405 :: d374_l3
private theorem d374_l2_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 2 d374_l2 = true := checkDesubChildren_cons_of d405_ok d374_l3_ok
private def d406 : DesubTree := (DG 2 0)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 1) d406 = true := rfl
private def d374_l1 : List DesubTree := d406 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 1 d374_l1 = true := checkDesubChildren_cons_of d406_ok d374_l2_ok
private def d407 : DesubTree := (DG 2 0)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2441 ((A0.setP 0 1).setS 1 0) d407 = true := rfl
private def d374_l0 : List DesubTree := d407 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 (A0.setP 0 1) 1 T 0 d374_l0 = true := checkDesubChildren_cons_of d407_ok d374_l1_ok
private def d374 : DesubTree := BS 1 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2441 (A0.setP 0 1) d374 = true := checkDesubTree_branchS_of rfl d374_l0_ok
private def d373_l1 : List DesubTree := d374 :: d373_tl
private theorem d373_l1_ok : checkDesubChildren certSigmaS1Tbl st_2441 A0 0 F 1 d373_l1 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d408 : DesubTree := (DR 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2441 (A0.setP 0 0) d408 = true := rfl
private def d373_l0 : List DesubTree := d408 :: d373_l1
private theorem d373_l0_ok : checkDesubChildren certSigmaS1Tbl st_2441 A0 0 F 0 d373_l0 = true := checkDesubChildren_cons_of d408_ok d373_l1_ok
private def d373 : DesubTree := BP 0 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2441 A0 d373 = true := checkDesubTree_branchP_of rfl d373_l0_ok
private theorem st_2441_ok : ∃ st mv, certSigmaS1Tbl.get 2441 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2441) (mv := MD d373) rfl (checkSigmaMove_desub_of rfl d373_ok)

private def st_2442 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d409_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d409_tl_ok : checkDesubChildren certSigmaS1Tbl st_2442 A0 0 F 2 d409_tl = true := rfl
private def d410_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d410_tl_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 9 d410_tl = true := rfl
private def d411 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 8) d411 = true := rfl
private def d410_l8 : List DesubTree := d411 :: d410_tl
private theorem d410_l8_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 8 d410_l8 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 7) d412 = true := rfl
private def d410_l7 : List DesubTree := d412 :: d410_l8
private theorem d410_l7_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 7 d410_l7 = true := checkDesubChildren_cons_of d412_ok d410_l8_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 6) d413 = true := rfl
private def d410_l6 : List DesubTree := d413 :: d410_l7
private theorem d410_l6_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 6 d410_l6 = true := checkDesubChildren_cons_of d413_ok d410_l7_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 5) d414 = true := rfl
private def d410_l5 : List DesubTree := d414 :: d410_l6
private theorem d410_l5_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 5 d410_l5 = true := checkDesubChildren_cons_of d414_ok d410_l6_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 4) d415 = true := rfl
private def d410_l4 : List DesubTree := d415 :: d410_l5
private theorem d410_l4_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 4 d410_l4 = true := checkDesubChildren_cons_of d415_ok d410_l5_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 3) d416 = true := rfl
private def d410_l3 : List DesubTree := d416 :: d410_l4
private theorem d410_l3_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 3 d410_l3 = true := checkDesubChildren_cons_of d416_ok d410_l4_ok
private def d417 : DesubTree := (DL 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 2) d417 = true := rfl
private def d410_l2 : List DesubTree := d417 :: d410_l3
private theorem d410_l2_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 2 d410_l2 = true := checkDesubChildren_cons_of d417_ok d410_l3_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 1) d418 = true := rfl
private def d410_l1 : List DesubTree := d418 :: d410_l2
private theorem d410_l1_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 1 d410_l1 = true := checkDesubChildren_cons_of d418_ok d410_l2_ok
private def d419 : DesubTree := (DL 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2442 ((A0.setP 0 1).setS 0 0) d419 = true := rfl
private def d410_l0 : List DesubTree := d419 :: d410_l1
private theorem d410_l0_ok : checkDesubChildren certSigmaS1Tbl st_2442 (A0.setP 0 1) 0 T 0 d410_l0 = true := checkDesubChildren_cons_of d419_ok d410_l1_ok
private def d410 : DesubTree := BS 0 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2442 (A0.setP 0 1) d410 = true := checkDesubTree_branchS_of rfl d410_l0_ok
private def d409_l1 : List DesubTree := d410 :: d409_tl
private theorem d409_l1_ok : checkDesubChildren certSigmaS1Tbl st_2442 A0 0 F 1 d409_l1 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d420 : DesubTree := (DR 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2442 (A0.setP 0 0) d420 = true := rfl
private def d409_l0 : List DesubTree := d420 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS1Tbl st_2442 A0 0 F 0 d409_l0 = true := checkDesubChildren_cons_of d420_ok d409_l1_ok
private def d409 : DesubTree := BP 0 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2442 A0 d409 = true := checkDesubTree_branchP_of rfl d409_l0_ok
private theorem st_2442_ok : ∃ st mv, certSigmaS1Tbl.get 2442 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2442) (mv := MD d409) rfl (checkSigmaMove_desub_of rfl d409_ok)

private def st_2443 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d421_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d421_tl_ok : checkDesubChildren certSigmaS1Tbl st_2443 A0 0 F 2 d421_tl = true := rfl
private def d422_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d422_tl_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 9 d422_tl = true := rfl
private def d423 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 8) d423 = true := rfl
private def d422_l8 : List DesubTree := d423 :: d422_tl
private theorem d422_l8_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 8 d422_l8 = true := checkDesubChildren_cons_of d423_ok d422_tl_ok
private def d424 : DesubTree := (DL 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 7) d424 = true := rfl
private def d422_l7 : List DesubTree := d424 :: d422_l8
private theorem d422_l7_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 7 d422_l7 = true := checkDesubChildren_cons_of d424_ok d422_l8_ok
private def d425 : DesubTree := (DL 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 6) d425 = true := rfl
private def d422_l6 : List DesubTree := d425 :: d422_l7
private theorem d422_l6_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 6 d422_l6 = true := checkDesubChildren_cons_of d425_ok d422_l7_ok
private def d426 : DesubTree := (DL 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 5) d426 = true := rfl
private def d422_l5 : List DesubTree := d426 :: d422_l6
private theorem d422_l5_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 5 d422_l5 = true := checkDesubChildren_cons_of d426_ok d422_l6_ok
private def d427 : DesubTree := (DL 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 4) d427 = true := rfl
private def d422_l4 : List DesubTree := d427 :: d422_l5
private theorem d422_l4_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 4 d422_l4 = true := checkDesubChildren_cons_of d427_ok d422_l5_ok
private def d428 : DesubTree := (DL 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 3) d428 = true := rfl
private def d422_l3 : List DesubTree := d428 :: d422_l4
private theorem d422_l3_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 3 d422_l3 = true := checkDesubChildren_cons_of d428_ok d422_l4_ok
private def d429 : DesubTree := (DL 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 2) d429 = true := rfl
private def d422_l2 : List DesubTree := d429 :: d422_l3
private theorem d422_l2_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 2 d422_l2 = true := checkDesubChildren_cons_of d429_ok d422_l3_ok
private def d430 : DesubTree := (DL 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 1) d430 = true := rfl
private def d422_l1 : List DesubTree := d430 :: d422_l2
private theorem d422_l1_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 1 d422_l1 = true := checkDesubChildren_cons_of d430_ok d422_l2_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2443 ((A0.setP 0 1).setS 0 0) d431 = true := rfl
private def d422_l0 : List DesubTree := d431 :: d422_l1
private theorem d422_l0_ok : checkDesubChildren certSigmaS1Tbl st_2443 (A0.setP 0 1) 0 T 0 d422_l0 = true := checkDesubChildren_cons_of d431_ok d422_l1_ok
private def d422 : DesubTree := BS 0 d422_l0
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2443 (A0.setP 0 1) d422 = true := checkDesubTree_branchS_of rfl d422_l0_ok
private def d421_l1 : List DesubTree := d422 :: d421_tl
private theorem d421_l1_ok : checkDesubChildren certSigmaS1Tbl st_2443 A0 0 F 1 d421_l1 = true := checkDesubChildren_cons_of d422_ok d421_tl_ok
private def d432 : DesubTree := (DR 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2443 (A0.setP 0 0) d432 = true := rfl
private def d421_l0 : List DesubTree := d432 :: d421_l1
private theorem d421_l0_ok : checkDesubChildren certSigmaS1Tbl st_2443 A0 0 F 0 d421_l0 = true := checkDesubChildren_cons_of d432_ok d421_l1_ok
private def d421 : DesubTree := BP 0 d421_l0
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2443 A0 d421 = true := checkDesubTree_branchP_of rfl d421_l0_ok
private theorem st_2443_ok : ∃ st mv, certSigmaS1Tbl.get 2443 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2443) (mv := MD d421) rfl (checkSigmaMove_desub_of rfl d421_ok)

private def st_2444 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d433_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS1Tbl st_2444 A0 0 F 2 d433_tl = true := rfl
private def d434_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 9 d434_tl = true := rfl
private def d435 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 8) d435 = true := rfl
private def d434_l8 : List DesubTree := d435 :: d434_tl
private theorem d434_l8_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 8 d434_l8 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d436 : DesubTree := (DL 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 7) d436 = true := rfl
private def d434_l7 : List DesubTree := d436 :: d434_l8
private theorem d434_l7_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 7 d434_l7 = true := checkDesubChildren_cons_of d436_ok d434_l8_ok
private def d437 : DesubTree := (DL 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 6) d437 = true := rfl
private def d434_l6 : List DesubTree := d437 :: d434_l7
private theorem d434_l6_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 6 d434_l6 = true := checkDesubChildren_cons_of d437_ok d434_l7_ok
private def d438 : DesubTree := (DL 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 5) d438 = true := rfl
private def d434_l5 : List DesubTree := d438 :: d434_l6
private theorem d434_l5_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 5 d434_l5 = true := checkDesubChildren_cons_of d438_ok d434_l6_ok
private def d439 : DesubTree := (DL 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 4) d439 = true := rfl
private def d434_l4 : List DesubTree := d439 :: d434_l5
private theorem d434_l4_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 4 d434_l4 = true := checkDesubChildren_cons_of d439_ok d434_l5_ok
private def d440 : DesubTree := (DL 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 3) d440 = true := rfl
private def d434_l3 : List DesubTree := d440 :: d434_l4
private theorem d434_l3_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 3 d434_l3 = true := checkDesubChildren_cons_of d440_ok d434_l4_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 2) d441 = true := rfl
private def d434_l2 : List DesubTree := d441 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 2 d434_l2 = true := checkDesubChildren_cons_of d441_ok d434_l3_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 1) d442 = true := rfl
private def d434_l1 : List DesubTree := d442 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 1 d434_l1 = true := checkDesubChildren_cons_of d442_ok d434_l2_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2444 ((A0.setP 0 1).setS 0 0) d443 = true := rfl
private def d434_l0 : List DesubTree := d443 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS1Tbl st_2444 (A0.setP 0 1) 0 T 0 d434_l0 = true := checkDesubChildren_cons_of d443_ok d434_l1_ok
private def d434 : DesubTree := BS 0 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2444 (A0.setP 0 1) d434 = true := checkDesubTree_branchS_of rfl d434_l0_ok
private def d433_l1 : List DesubTree := d434 :: d433_tl
private theorem d433_l1_ok : checkDesubChildren certSigmaS1Tbl st_2444 A0 0 F 1 d433_l1 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d444 : DesubTree := (DR 0)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2444 (A0.setP 0 0) d444 = true := rfl
private def d433_l0 : List DesubTree := d444 :: d433_l1
private theorem d433_l0_ok : checkDesubChildren certSigmaS1Tbl st_2444 A0 0 F 0 d433_l0 = true := checkDesubChildren_cons_of d444_ok d433_l1_ok
private def d433 : DesubTree := BP 0 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2444 A0 d433 = true := checkDesubTree_branchP_of rfl d433_l0_ok
private theorem st_2444_ok : ∃ st mv, certSigmaS1Tbl.get 2444 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2444) (mv := MD d433) rfl (checkSigmaMove_desub_of rfl d433_ok)

private def st_2445 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 3)
private def d445_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS1Tbl st_2445 A0 0 F 2 d445_tl = true := rfl
private def d446_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d446_tl_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 9 d446_tl = true := rfl
private def d447 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 8) d447 = true := rfl
private def d446_l8 : List DesubTree := d447 :: d446_tl
private theorem d446_l8_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 8 d446_l8 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d448 : DesubTree := (DL 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 7) d448 = true := rfl
private def d446_l7 : List DesubTree := d448 :: d446_l8
private theorem d446_l7_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 7 d446_l7 = true := checkDesubChildren_cons_of d448_ok d446_l8_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 6) d449 = true := rfl
private def d446_l6 : List DesubTree := d449 :: d446_l7
private theorem d446_l6_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 6 d446_l6 = true := checkDesubChildren_cons_of d449_ok d446_l7_ok
private def d450 : DesubTree := (DL 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 5) d450 = true := rfl
private def d446_l5 : List DesubTree := d450 :: d446_l6
private theorem d446_l5_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 5 d446_l5 = true := checkDesubChildren_cons_of d450_ok d446_l6_ok
private def d451 : DesubTree := (DL 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 4) d451 = true := rfl
private def d446_l4 : List DesubTree := d451 :: d446_l5
private theorem d446_l4_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 4 d446_l4 = true := checkDesubChildren_cons_of d451_ok d446_l5_ok
private def d452 : DesubTree := (DL 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 3) d452 = true := rfl
private def d446_l3 : List DesubTree := d452 :: d446_l4
private theorem d446_l3_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 3 d446_l3 = true := checkDesubChildren_cons_of d452_ok d446_l4_ok
private def d453 : DesubTree := (DL 0)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 2) d453 = true := rfl
private def d446_l2 : List DesubTree := d453 :: d446_l3
private theorem d446_l2_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 2 d446_l2 = true := checkDesubChildren_cons_of d453_ok d446_l3_ok
private def d454 : DesubTree := (DL 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 1) d454 = true := rfl
private def d446_l1 : List DesubTree := d454 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 1 d446_l1 = true := checkDesubChildren_cons_of d454_ok d446_l2_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2445 ((A0.setP 0 1).setS 0 0) d455 = true := rfl
private def d446_l0 : List DesubTree := d455 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS1Tbl st_2445 (A0.setP 0 1) 0 T 0 d446_l0 = true := checkDesubChildren_cons_of d455_ok d446_l1_ok
private def d446 : DesubTree := BS 0 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2445 (A0.setP 0 1) d446 = true := checkDesubTree_branchS_of rfl d446_l0_ok
private def d445_l1 : List DesubTree := d446 :: d445_tl
private theorem d445_l1_ok : checkDesubChildren certSigmaS1Tbl st_2445 A0 0 F 1 d445_l1 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d456 : DesubTree := (DR 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2445 (A0.setP 0 0) d456 = true := rfl
private def d445_l0 : List DesubTree := d456 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS1Tbl st_2445 A0 0 F 0 d445_l0 = true := checkDesubChildren_cons_of d456_ok d445_l1_ok
private def d445 : DesubTree := BP 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2445 A0 d445 = true := checkDesubTree_branchP_of rfl d445_l0_ok
private theorem st_2445_ok : ∃ st mv, certSigmaS1Tbl.get 2445 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2445) (mv := MD d445) rfl (checkSigmaMove_desub_of rfl d445_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2446 sl3 = true := rfl

private def st_2448 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 7)
private def d457_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d457_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 A0 0 F 2 d457_tl = true := rfl
private def d458_tl : List DesubTree := []
private theorem d458_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 11 d458_tl = true := rfl
private def d459_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d459_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 10) 1 F 2 d459_tl = true := rfl
private def d460_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 9 d460_tl = true := rfl
private def d461 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 8) d461 = true := rfl
private def d460_l8 : List DesubTree := d461 :: d460_tl
private theorem d460_l8_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 8 d460_l8 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d462 : DesubTree := (DL 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 7) d462 = true := rfl
private def d460_l7 : List DesubTree := d462 :: d460_l8
private theorem d460_l7_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 7 d460_l7 = true := checkDesubChildren_cons_of d462_ok d460_l8_ok
private def d463 : DesubTree := (DL 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 6) d463 = true := rfl
private def d460_l6 : List DesubTree := d463 :: d460_l7
private theorem d460_l6_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 6 d460_l6 = true := checkDesubChildren_cons_of d463_ok d460_l7_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 5) d464 = true := rfl
private def d460_l5 : List DesubTree := d464 :: d460_l6
private theorem d460_l5_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 5 d460_l5 = true := checkDesubChildren_cons_of d464_ok d460_l6_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 4) d465 = true := rfl
private def d460_l4 : List DesubTree := d465 :: d460_l5
private theorem d460_l4_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 4 d460_l4 = true := checkDesubChildren_cons_of d465_ok d460_l5_ok
private def d466 : DesubTree := (DL 0)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 3) d466 = true := rfl
private def d460_l3 : List DesubTree := d466 :: d460_l4
private theorem d460_l3_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 3 d460_l3 = true := checkDesubChildren_cons_of d466_ok d460_l4_ok
private def d467 : DesubTree := (DL 0)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 2) d467 = true := rfl
private def d460_l2 : List DesubTree := d467 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 2 d460_l2 = true := checkDesubChildren_cons_of d467_ok d460_l3_ok
private def d468 : DesubTree := (DL 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 1) d468 = true := rfl
private def d460_l1 : List DesubTree := d468 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 1 d460_l1 = true := checkDesubChildren_cons_of d468_ok d460_l2_ok
private def d469 : DesubTree := (DL 0)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 10).setP 1 1).setS 0 0) d469 = true := rfl
private def d460_l0 : List DesubTree := d469 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) 0 T 0 d460_l0 = true := checkDesubChildren_cons_of d469_ok d460_l1_ok
private def d460 : DesubTree := BS 0 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 1) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d459_l1 : List DesubTree := d460 :: d459_tl
private theorem d459_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 10) 1 F 1 d459_l1 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d470 : DesubTree := (DR 4)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 10).setP 1 0) d470 = true := rfl
private def d459_l0 : List DesubTree := d470 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 10) 1 F 0 d459_l0 = true := checkDesubChildren_cons_of d470_ok d459_l1_ok
private def d459 : DesubTree := BP 1 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 10) d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private def d458_l10 : List DesubTree := d459 :: d458_tl
private theorem d458_l10_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 10 d458_l10 = true := checkDesubChildren_cons_of d459_ok d458_tl_ok
private def d471 : DesubTree := (DG 2 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 9) d471 = true := rfl
private def d458_l9 : List DesubTree := d471 :: d458_l10
private theorem d458_l9_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 9 d458_l9 = true := checkDesubChildren_cons_of d471_ok d458_l10_ok
private def d472_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d472_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 8) 1 F 2 d472_tl = true := rfl
private def d473_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d473_tl_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 9 d473_tl = true := rfl
private def d474 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 8) d474 = true := rfl
private def d473_l8 : List DesubTree := d474 :: d473_tl
private theorem d473_l8_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 8 d473_l8 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d475 : DesubTree := (DL 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 7) d475 = true := rfl
private def d473_l7 : List DesubTree := d475 :: d473_l8
private theorem d473_l7_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 7 d473_l7 = true := checkDesubChildren_cons_of d475_ok d473_l8_ok
private def d476 : DesubTree := (DL 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 6) d476 = true := rfl
private def d473_l6 : List DesubTree := d476 :: d473_l7
private theorem d473_l6_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 6 d473_l6 = true := checkDesubChildren_cons_of d476_ok d473_l7_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 5) d477 = true := rfl
private def d473_l5 : List DesubTree := d477 :: d473_l6
private theorem d473_l5_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 5 d473_l5 = true := checkDesubChildren_cons_of d477_ok d473_l6_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 4) d478 = true := rfl
private def d473_l4 : List DesubTree := d478 :: d473_l5
private theorem d473_l4_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 4 d473_l4 = true := checkDesubChildren_cons_of d478_ok d473_l5_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 3) d479 = true := rfl
private def d473_l3 : List DesubTree := d479 :: d473_l4
private theorem d473_l3_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 3 d473_l3 = true := checkDesubChildren_cons_of d479_ok d473_l4_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 2) d480 = true := rfl
private def d473_l2 : List DesubTree := d480 :: d473_l3
private theorem d473_l2_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 2 d473_l2 = true := checkDesubChildren_cons_of d480_ok d473_l3_ok
private def d481 : DesubTree := (DL 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 1) d481 = true := rfl
private def d473_l1 : List DesubTree := d481 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 1 d473_l1 = true := checkDesubChildren_cons_of d481_ok d473_l2_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2448 ((((A0.setP 0 1).setS 1 8).setP 1 1).setS 0 0) d482 = true := rfl
private def d473_l0 : List DesubTree := d482 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) 0 T 0 d473_l0 = true := checkDesubChildren_cons_of d482_ok d473_l1_ok
private def d473 : DesubTree := BS 0 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 1) d473 = true := checkDesubTree_branchS_of rfl d473_l0_ok
private def d472_l1 : List DesubTree := d473 :: d472_tl
private theorem d472_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 8) 1 F 1 d472_l1 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d483 : DesubTree := (DR 4)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2448 (((A0.setP 0 1).setS 1 8).setP 1 0) d483 = true := rfl
private def d472_l0 : List DesubTree := d483 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 8) 1 F 0 d472_l0 = true := checkDesubChildren_cons_of d483_ok d472_l1_ok
private def d472 : DesubTree := BP 1 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 8) d472 = true := checkDesubTree_branchP_of rfl d472_l0_ok
private def d458_l8 : List DesubTree := d472 :: d458_l9
private theorem d458_l8_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 8 d458_l8 = true := checkDesubChildren_cons_of d472_ok d458_l9_ok
private def d484 : DesubTree := (DG 2 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 7) d484 = true := rfl
private def d458_l7 : List DesubTree := d484 :: d458_l8
private theorem d458_l7_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 7 d458_l7 = true := checkDesubChildren_cons_of d484_ok d458_l8_ok
private def d485 : DesubTree := (DG 2 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 6) d485 = true := rfl
private def d458_l6 : List DesubTree := d485 :: d458_l7
private theorem d458_l6_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 6 d458_l6 = true := checkDesubChildren_cons_of d485_ok d458_l7_ok
private def d486 : DesubTree := (DG 2 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 5) d486 = true := rfl
private def d458_l5 : List DesubTree := d486 :: d458_l6
private theorem d458_l5_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 5 d458_l5 = true := checkDesubChildren_cons_of d486_ok d458_l6_ok
private def d487 : DesubTree := (DG 2 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 4) d487 = true := rfl
private def d458_l4 : List DesubTree := d487 :: d458_l5
private theorem d458_l4_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 4 d458_l4 = true := checkDesubChildren_cons_of d487_ok d458_l5_ok
private def d488 : DesubTree := (DG 2 0)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 3) d488 = true := rfl
private def d458_l3 : List DesubTree := d488 :: d458_l4
private theorem d458_l3_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 3 d458_l3 = true := checkDesubChildren_cons_of d488_ok d458_l4_ok
private def d489 : DesubTree := (DG 2 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 2) d489 = true := rfl
private def d458_l2 : List DesubTree := d489 :: d458_l3
private theorem d458_l2_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 2 d458_l2 = true := checkDesubChildren_cons_of d489_ok d458_l3_ok
private def d490 : DesubTree := (DG 2 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 1) d490 = true := rfl
private def d458_l1 : List DesubTree := d490 :: d458_l2
private theorem d458_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 1 d458_l1 = true := checkDesubChildren_cons_of d490_ok d458_l2_ok
private def d491 : DesubTree := (DG 2 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2448 ((A0.setP 0 1).setS 1 0) d491 = true := rfl
private def d458_l0 : List DesubTree := d491 :: d458_l1
private theorem d458_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 (A0.setP 0 1) 1 T 0 d458_l0 = true := checkDesubChildren_cons_of d491_ok d458_l1_ok
private def d458 : DesubTree := BS 1 d458_l0
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2448 (A0.setP 0 1) d458 = true := checkDesubTree_branchS_of rfl d458_l0_ok
private def d457_l1 : List DesubTree := d458 :: d457_tl
private theorem d457_l1_ok : checkDesubChildren certSigmaS1Tbl st_2448 A0 0 F 1 d457_l1 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d492 : DesubTree := (DR 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2448 (A0.setP 0 0) d492 = true := rfl
private def d457_l0 : List DesubTree := d492 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS1Tbl st_2448 A0 0 F 0 d457_l0 = true := checkDesubChildren_cons_of d492_ok d457_l1_ok
private def d457 : DesubTree := BP 0 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2448 A0 d457 = true := checkDesubTree_branchP_of rfl d457_l0_ok
private theorem st_2448_ok : ∃ st mv, certSigmaS1Tbl.get 2448 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2448) (mv := MD d457) rfl (checkSigmaMove_desub_of rfl d457_ok)

private def st_2449 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d493_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d493_tl_ok : checkDesubChildren certSigmaS1Tbl st_2449 A0 0 F 2 d493_tl = true := rfl
private def d494_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 9 d494_tl = true := rfl
private def d495 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 8) d495 = true := rfl
private def d494_l8 : List DesubTree := d495 :: d494_tl
private theorem d494_l8_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 8 d494_l8 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 7) d496 = true := rfl
private def d494_l7 : List DesubTree := d496 :: d494_l8
private theorem d494_l7_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 7 d494_l7 = true := checkDesubChildren_cons_of d496_ok d494_l8_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 6) d497 = true := rfl
private def d494_l6 : List DesubTree := d497 :: d494_l7
private theorem d494_l6_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 6 d494_l6 = true := checkDesubChildren_cons_of d497_ok d494_l7_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 5) d498 = true := rfl
private def d494_l5 : List DesubTree := d498 :: d494_l6
private theorem d494_l5_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 5 d494_l5 = true := checkDesubChildren_cons_of d498_ok d494_l6_ok
private def d499 : DesubTree := (DL 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 4) d499 = true := rfl
private def d494_l4 : List DesubTree := d499 :: d494_l5
private theorem d494_l4_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 4 d494_l4 = true := checkDesubChildren_cons_of d499_ok d494_l5_ok
private def d500 : DesubTree := (DL 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 3) d500 = true := rfl
private def d494_l3 : List DesubTree := d500 :: d494_l4
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 3 d494_l3 = true := checkDesubChildren_cons_of d500_ok d494_l4_ok
private def d501 : DesubTree := (DL 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 2) d501 = true := rfl
private def d494_l2 : List DesubTree := d501 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 2 d494_l2 = true := checkDesubChildren_cons_of d501_ok d494_l3_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 1) d502 = true := rfl
private def d494_l1 : List DesubTree := d502 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 1 d494_l1 = true := checkDesubChildren_cons_of d502_ok d494_l2_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2449 ((A0.setP 0 1).setS 0 0) d503 = true := rfl
private def d494_l0 : List DesubTree := d503 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl st_2449 (A0.setP 0 1) 0 T 0 d494_l0 = true := checkDesubChildren_cons_of d503_ok d494_l1_ok
private def d494 : DesubTree := BS 0 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2449 (A0.setP 0 1) d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private def d493_l1 : List DesubTree := d494 :: d493_tl
private theorem d493_l1_ok : checkDesubChildren certSigmaS1Tbl st_2449 A0 0 F 1 d493_l1 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d504 : DesubTree := (DR 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2449 (A0.setP 0 0) d504 = true := rfl
private def d493_l0 : List DesubTree := d504 :: d493_l1
private theorem d493_l0_ok : checkDesubChildren certSigmaS1Tbl st_2449 A0 0 F 0 d493_l0 = true := checkDesubChildren_cons_of d504_ok d493_l1_ok
private def d493 : DesubTree := BP 0 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2449 A0 d493 = true := checkDesubTree_branchP_of rfl d493_l0_ok
private theorem st_2449_ok : ∃ st mv, certSigmaS1Tbl.get 2449 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2449) (mv := MD d493) rfl (checkSigmaMove_desub_of rfl d493_ok)

private def st_2450 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d505_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d505_tl_ok : checkDesubChildren certSigmaS1Tbl st_2450 A0 0 F 2 d505_tl = true := rfl
private def d506_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d506_tl_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 9 d506_tl = true := rfl
private def d507 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 8) d507 = true := rfl
private def d506_l8 : List DesubTree := d507 :: d506_tl
private theorem d506_l8_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 8 d506_l8 = true := checkDesubChildren_cons_of d507_ok d506_tl_ok
private def d508 : DesubTree := (DL 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 7) d508 = true := rfl
private def d506_l7 : List DesubTree := d508 :: d506_l8
private theorem d506_l7_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 7 d506_l7 = true := checkDesubChildren_cons_of d508_ok d506_l8_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 6) d509 = true := rfl
private def d506_l6 : List DesubTree := d509 :: d506_l7
private theorem d506_l6_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 6 d506_l6 = true := checkDesubChildren_cons_of d509_ok d506_l7_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 5) d510 = true := rfl
private def d506_l5 : List DesubTree := d510 :: d506_l6
private theorem d506_l5_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 5 d506_l5 = true := checkDesubChildren_cons_of d510_ok d506_l6_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 4) d511 = true := rfl
private def d506_l4 : List DesubTree := d511 :: d506_l5
private theorem d506_l4_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 4 d506_l4 = true := checkDesubChildren_cons_of d511_ok d506_l5_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 3) d512 = true := rfl
private def d506_l3 : List DesubTree := d512 :: d506_l4
private theorem d506_l3_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 3 d506_l3 = true := checkDesubChildren_cons_of d512_ok d506_l4_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 2) d513 = true := rfl
private def d506_l2 : List DesubTree := d513 :: d506_l3
private theorem d506_l2_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 2 d506_l2 = true := checkDesubChildren_cons_of d513_ok d506_l3_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 1) d514 = true := rfl
private def d506_l1 : List DesubTree := d514 :: d506_l2
private theorem d506_l1_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 1 d506_l1 = true := checkDesubChildren_cons_of d514_ok d506_l2_ok
private def d515 : DesubTree := (DL 0)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2450 ((A0.setP 0 1).setS 0 0) d515 = true := rfl
private def d506_l0 : List DesubTree := d515 :: d506_l1
private theorem d506_l0_ok : checkDesubChildren certSigmaS1Tbl st_2450 (A0.setP 0 1) 0 T 0 d506_l0 = true := checkDesubChildren_cons_of d515_ok d506_l1_ok
private def d506 : DesubTree := BS 0 d506_l0
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2450 (A0.setP 0 1) d506 = true := checkDesubTree_branchS_of rfl d506_l0_ok
private def d505_l1 : List DesubTree := d506 :: d505_tl
private theorem d505_l1_ok : checkDesubChildren certSigmaS1Tbl st_2450 A0 0 F 1 d505_l1 = true := checkDesubChildren_cons_of d506_ok d505_tl_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2450 (A0.setP 0 0) d516 = true := rfl
private def d505_l0 : List DesubTree := d516 :: d505_l1
private theorem d505_l0_ok : checkDesubChildren certSigmaS1Tbl st_2450 A0 0 F 0 d505_l0 = true := checkDesubChildren_cons_of d516_ok d505_l1_ok
private def d505 : DesubTree := BP 0 d505_l0
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2450 A0 d505 = true := checkDesubTree_branchP_of rfl d505_l0_ok
private theorem st_2450_ok : ∃ st mv, certSigmaS1Tbl.get 2450 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2450) (mv := MD d505) rfl (checkSigmaMove_desub_of rfl d505_ok)

private def st_2451 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d517_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS1Tbl st_2451 A0 0 F 2 d517_tl = true := rfl
private def d518_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d518_tl_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 9 d518_tl = true := rfl
private def d519 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 8) d519 = true := rfl
private def d518_l8 : List DesubTree := d519 :: d518_tl
private theorem d518_l8_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 8 d518_l8 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d520 : DesubTree := (DL 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 7) d520 = true := rfl
private def d518_l7 : List DesubTree := d520 :: d518_l8
private theorem d518_l7_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 7 d518_l7 = true := checkDesubChildren_cons_of d520_ok d518_l8_ok
private def d521 : DesubTree := (DL 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 6) d521 = true := rfl
private def d518_l6 : List DesubTree := d521 :: d518_l7
private theorem d518_l6_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 6 d518_l6 = true := checkDesubChildren_cons_of d521_ok d518_l7_ok
private def d522 : DesubTree := (DL 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 5) d522 = true := rfl
private def d518_l5 : List DesubTree := d522 :: d518_l6
private theorem d518_l5_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 5 d518_l5 = true := checkDesubChildren_cons_of d522_ok d518_l6_ok
private def d523 : DesubTree := (DL 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 4) d523 = true := rfl
private def d518_l4 : List DesubTree := d523 :: d518_l5
private theorem d518_l4_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 4 d518_l4 = true := checkDesubChildren_cons_of d523_ok d518_l5_ok
private def d524 : DesubTree := (DL 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 3) d524 = true := rfl
private def d518_l3 : List DesubTree := d524 :: d518_l4
private theorem d518_l3_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 3 d518_l3 = true := checkDesubChildren_cons_of d524_ok d518_l4_ok
private def d525 : DesubTree := (DL 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 2) d525 = true := rfl
private def d518_l2 : List DesubTree := d525 :: d518_l3
private theorem d518_l2_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 2 d518_l2 = true := checkDesubChildren_cons_of d525_ok d518_l3_ok
private def d526 : DesubTree := (DL 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 1) d526 = true := rfl
private def d518_l1 : List DesubTree := d526 :: d518_l2
private theorem d518_l1_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 1 d518_l1 = true := checkDesubChildren_cons_of d526_ok d518_l2_ok
private def d527 : DesubTree := (DL 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2451 ((A0.setP 0 1).setS 0 0) d527 = true := rfl
private def d518_l0 : List DesubTree := d527 :: d518_l1
private theorem d518_l0_ok : checkDesubChildren certSigmaS1Tbl st_2451 (A0.setP 0 1) 0 T 0 d518_l0 = true := checkDesubChildren_cons_of d527_ok d518_l1_ok
private def d518 : DesubTree := BS 0 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2451 (A0.setP 0 1) d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private def d517_l1 : List DesubTree := d518 :: d517_tl
private theorem d517_l1_ok : checkDesubChildren certSigmaS1Tbl st_2451 A0 0 F 1 d517_l1 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d528 : DesubTree := (DR 0)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2451 (A0.setP 0 0) d528 = true := rfl
private def d517_l0 : List DesubTree := d528 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS1Tbl st_2451 A0 0 F 0 d517_l0 = true := checkDesubChildren_cons_of d528_ok d517_l1_ok
private def d517 : DesubTree := BP 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2451 A0 d517 = true := checkDesubTree_branchP_of rfl d517_l0_ok
private theorem st_2451_ok : ∃ st mv, certSigmaS1Tbl.get 2451 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2451) (mv := MD d517) rfl (checkSigmaMove_desub_of rfl d517_ok)

private def st_2452 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F])] 7)
private def d529_tl : List DesubTree := []
private theorem d529_tl_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 11 d529_tl = true := rfl
private def d530_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d530_tl_ok : checkDesubChildren certSigmaS1Tbl st_2452 (A0.setS 0 10) 1 F 2 d530_tl = true := rfl
private def d531_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d531_tl_ok : checkDesubChildren certSigmaS1Tbl st_2452 ((A0.setS 0 10).setP 1 1) 1 T 0 d531_tl = true := rfl
private def d531 : DesubTree := BS 1 d531_tl
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2452 ((A0.setS 0 10).setP 1 1) d531 = true := checkDesubTree_branchS_of rfl d531_tl_ok
private def d530_l1 : List DesubTree := d531 :: d530_tl
private theorem d530_l1_ok : checkDesubChildren certSigmaS1Tbl st_2452 (A0.setS 0 10) 1 F 1 d530_l1 = true := checkDesubChildren_cons_of d531_ok d530_tl_ok
private def d532 : DesubTree := (DG 2 1)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2452 ((A0.setS 0 10).setP 1 0) d532 = true := rfl
private def d530_l0 : List DesubTree := d532 :: d530_l1
private theorem d530_l0_ok : checkDesubChildren certSigmaS1Tbl st_2452 (A0.setS 0 10) 1 F 0 d530_l0 = true := checkDesubChildren_cons_of d532_ok d530_l1_ok
private def d530 : DesubTree := BP 1 d530_l0
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 10) d530 = true := checkDesubTree_branchP_of rfl d530_l0_ok
private def d529_l10 : List DesubTree := d530 :: d529_tl
private theorem d529_l10_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 10 d529_l10 = true := checkDesubChildren_cons_of d530_ok d529_tl_ok
private def d533 : DesubTree := (DL 0)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 9) d533 = true := rfl
private def d529_l9 : List DesubTree := d533 :: d529_l10
private theorem d529_l9_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 9 d529_l9 = true := checkDesubChildren_cons_of d533_ok d529_l10_ok
private def d534 : DesubTree := (DL 0)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 8) d534 = true := rfl
private def d529_l8 : List DesubTree := d534 :: d529_l9
private theorem d529_l8_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 8 d529_l8 = true := checkDesubChildren_cons_of d534_ok d529_l9_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 7) d535 = true := rfl
private def d529_l7 : List DesubTree := d535 :: d529_l8
private theorem d529_l7_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 7 d529_l7 = true := checkDesubChildren_cons_of d535_ok d529_l8_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 6) d536 = true := rfl
private def d529_l6 : List DesubTree := d536 :: d529_l7
private theorem d529_l6_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 6 d529_l6 = true := checkDesubChildren_cons_of d536_ok d529_l7_ok
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 5) d537 = true := rfl
private def d529_l5 : List DesubTree := d537 :: d529_l6
private theorem d529_l5_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 5 d529_l5 = true := checkDesubChildren_cons_of d537_ok d529_l6_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 4) d538 = true := rfl
private def d529_l4 : List DesubTree := d538 :: d529_l5
private theorem d529_l4_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 4 d529_l4 = true := checkDesubChildren_cons_of d538_ok d529_l5_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 3) d539 = true := rfl
private def d529_l3 : List DesubTree := d539 :: d529_l4
private theorem d529_l3_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 3 d529_l3 = true := checkDesubChildren_cons_of d539_ok d529_l4_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 2) d540 = true := rfl
private def d529_l2 : List DesubTree := d540 :: d529_l3
private theorem d529_l2_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 2 d529_l2 = true := checkDesubChildren_cons_of d540_ok d529_l3_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 1) d541 = true := rfl
private def d529_l1 : List DesubTree := d541 :: d529_l2
private theorem d529_l1_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 1 d529_l1 = true := checkDesubChildren_cons_of d541_ok d529_l2_ok
private def d542 : DesubTree := (DL 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2452 (A0.setS 0 0) d542 = true := rfl
private def d529_l0 : List DesubTree := d542 :: d529_l1
private theorem d529_l0_ok : checkDesubChildren certSigmaS1Tbl st_2452 A0 0 T 0 d529_l0 = true := checkDesubChildren_cons_of d542_ok d529_l1_ok
private def d529 : DesubTree := BS 0 d529_l0
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2452 A0 d529 = true := checkDesubTree_branchS_of rfl d529_l0_ok
private theorem st_2452_ok : ∃ st mv, certSigmaS1Tbl.get 2452 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2452) (mv := MD d529) rfl (checkSigmaMove_desub_of rfl d529_ok)

private def st_2453 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d543_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d543_tl_ok : checkDesubChildren certSigmaS1Tbl st_2453 A0 0 T 0 d543_tl = true := rfl
private def d543 : DesubTree := BS 0 d543_tl
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2453 A0 d543 = true := checkDesubTree_branchS_of rfl d543_tl_ok
private theorem st_2453_ok : ∃ st mv, certSigmaS1Tbl.get 2453 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2453) (mv := MD d543) rfl (checkSigmaMove_desub_of rfl d543_ok)

private def st_2454 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F])] 7)
private def d544_tl : List DesubTree := [(DL 0)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 10 d544_tl = true := rfl
private def d545_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d545_tl_ok : checkDesubChildren certSigmaS1Tbl st_2454 (A0.setS 0 9) 1 F 4 d545_tl = true := rfl
private def d546_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS1Tbl st_2454 ((A0.setS 0 9).setP 1 3) 1 T 0 d546_tl = true := rfl
private def d546 : DesubTree := BS 1 d546_tl
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2454 ((A0.setS 0 9).setP 1 3) d546 = true := checkDesubTree_branchS_of rfl d546_tl_ok
private def d545_l3 : List DesubTree := d546 :: d545_tl
private theorem d545_l3_ok : checkDesubChildren certSigmaS1Tbl st_2454 (A0.setS 0 9) 1 F 3 d545_l3 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d547 : DesubTree := (DG 2 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2454 ((A0.setS 0 9).setP 1 2) d547 = true := rfl
private def d545_l2 : List DesubTree := d547 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS1Tbl st_2454 (A0.setS 0 9) 1 F 2 d545_l2 = true := checkDesubChildren_cons_of d547_ok d545_l3_ok
private def d548 : DesubTree := (DG 2 1)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2454 ((A0.setS 0 9).setP 1 1) d548 = true := rfl
private def d545_l1 : List DesubTree := d548 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS1Tbl st_2454 (A0.setS 0 9) 1 F 1 d545_l1 = true := checkDesubChildren_cons_of d548_ok d545_l2_ok
private def d549 : DesubTree := (DG 2 1)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2454 ((A0.setS 0 9).setP 1 0) d549 = true := rfl
private def d545_l0 : List DesubTree := d549 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS1Tbl st_2454 (A0.setS 0 9) 1 F 0 d545_l0 = true := checkDesubChildren_cons_of d549_ok d545_l1_ok
private def d545 : DesubTree := BP 1 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 9) d545 = true := checkDesubTree_branchP_of rfl d545_l0_ok
private def d544_l9 : List DesubTree := d545 :: d544_tl
private theorem d544_l9_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 9 d544_l9 = true := checkDesubChildren_cons_of d545_ok d544_tl_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 8) d550 = true := rfl
private def d544_l8 : List DesubTree := d550 :: d544_l9
private theorem d544_l8_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 8 d544_l8 = true := checkDesubChildren_cons_of d550_ok d544_l9_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 7) d551 = true := rfl
private def d544_l7 : List DesubTree := d551 :: d544_l8
private theorem d544_l7_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 7 d544_l7 = true := checkDesubChildren_cons_of d551_ok d544_l8_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 6) d552 = true := rfl
private def d544_l6 : List DesubTree := d552 :: d544_l7
private theorem d544_l6_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 6 d544_l6 = true := checkDesubChildren_cons_of d552_ok d544_l7_ok
private def d553 : DesubTree := (DL 0)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 5) d553 = true := rfl
private def d544_l5 : List DesubTree := d553 :: d544_l6
private theorem d544_l5_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 5 d544_l5 = true := checkDesubChildren_cons_of d553_ok d544_l6_ok
private def d554 : DesubTree := (DL 0)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 4) d554 = true := rfl
private def d544_l4 : List DesubTree := d554 :: d544_l5
private theorem d544_l4_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 4 d544_l4 = true := checkDesubChildren_cons_of d554_ok d544_l5_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 3) d555 = true := rfl
private def d544_l3 : List DesubTree := d555 :: d544_l4
private theorem d544_l3_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 3 d544_l3 = true := checkDesubChildren_cons_of d555_ok d544_l4_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 2) d556 = true := rfl
private def d544_l2 : List DesubTree := d556 :: d544_l3
private theorem d544_l2_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 2 d544_l2 = true := checkDesubChildren_cons_of d556_ok d544_l3_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 1) d557 = true := rfl
private def d544_l1 : List DesubTree := d557 :: d544_l2
private theorem d544_l1_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 1 d544_l1 = true := checkDesubChildren_cons_of d557_ok d544_l2_ok
private def d558 : DesubTree := (DL 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2454 (A0.setS 0 0) d558 = true := rfl
private def d544_l0 : List DesubTree := d558 :: d544_l1
private theorem d544_l0_ok : checkDesubChildren certSigmaS1Tbl st_2454 A0 0 T 0 d544_l0 = true := checkDesubChildren_cons_of d558_ok d544_l1_ok
private def d544 : DesubTree := BS 0 d544_l0
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2454 A0 d544 = true := checkDesubTree_branchS_of rfl d544_l0_ok
private theorem st_2454_ok : ∃ st mv, certSigmaS1Tbl.get 2454 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2454) (mv := MD d544) rfl (checkSigmaMove_desub_of rfl d544_ok)

private def st_2455 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d559_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS1Tbl st_2455 A0 0 T 0 d559_tl = true := rfl
private def d559 : DesubTree := BS 0 d559_tl
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2455 A0 d559 = true := checkDesubTree_branchS_of rfl d559_tl_ok
private theorem st_2455_ok : ∃ st mv, certSigmaS1Tbl.get 2455 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2455) (mv := MD d559) rfl (checkSigmaMove_desub_of rfl d559_ok)

private def st_2456 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F])] 3)
private def d560_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d560_tl_ok : checkDesubChildren certSigmaS1Tbl st_2456 A0 0 T 0 d560_tl = true := rfl
private def d560 : DesubTree := BS 0 d560_tl
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2456 A0 d560 = true := checkDesubTree_branchS_of rfl d560_tl_ok
private theorem st_2456_ok : ∃ st mv, certSigmaS1Tbl.get 2456 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2456) (mv := MD d560) rfl (checkSigmaMove_desub_of rfl d560_ok)

private def st_2457 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F])] 7)
private def d561_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS1Tbl st_2457 A0 0 F 4 d561_tl = true := rfl
private def d562_tl : List DesubTree := [(DG 2 0)]
private theorem d562_tl_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 10 d562_tl = true := rfl
private def d563_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d563_tl_ok : checkDesubChildren certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 9) 1 F 0 d563_tl = true := rfl
private def d563 : DesubTree := BP 1 d563_tl
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 9) d563 = true := checkDesubTree_branchP_of rfl d563_tl_ok
private def d562_l9 : List DesubTree := d563 :: d562_tl
private theorem d562_l9_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 9 d562_l9 = true := checkDesubChildren_cons_of d563_ok d562_tl_ok
private def d564 : DesubTree := (DG 2 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 8) d564 = true := rfl
private def d562_l8 : List DesubTree := d564 :: d562_l9
private theorem d562_l8_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 8 d562_l8 = true := checkDesubChildren_cons_of d564_ok d562_l9_ok
private def d565 : DesubTree := (DG 2 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 7) d565 = true := rfl
private def d562_l7 : List DesubTree := d565 :: d562_l8
private theorem d562_l7_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 7 d562_l7 = true := checkDesubChildren_cons_of d565_ok d562_l8_ok
private def d566 : DesubTree := (DG 2 0)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 6) d566 = true := rfl
private def d562_l6 : List DesubTree := d566 :: d562_l7
private theorem d562_l6_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 6 d562_l6 = true := checkDesubChildren_cons_of d566_ok d562_l7_ok
private def d567 : DesubTree := (DG 2 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 5) d567 = true := rfl
private def d562_l5 : List DesubTree := d567 :: d562_l6
private theorem d562_l5_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 5 d562_l5 = true := checkDesubChildren_cons_of d567_ok d562_l6_ok
private def d568 : DesubTree := (DG 2 0)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 4) d568 = true := rfl
private def d562_l4 : List DesubTree := d568 :: d562_l5
private theorem d562_l4_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 4 d562_l4 = true := checkDesubChildren_cons_of d568_ok d562_l5_ok
private def d569 : DesubTree := (DG 2 0)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 3) d569 = true := rfl
private def d562_l3 : List DesubTree := d569 :: d562_l4
private theorem d562_l3_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 3 d562_l3 = true := checkDesubChildren_cons_of d569_ok d562_l4_ok
private def d570 : DesubTree := (DG 2 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 2) d570 = true := rfl
private def d562_l2 : List DesubTree := d570 :: d562_l3
private theorem d562_l2_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 2 d562_l2 = true := checkDesubChildren_cons_of d570_ok d562_l3_ok
private def d571 : DesubTree := (DG 2 0)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 1) d571 = true := rfl
private def d562_l1 : List DesubTree := d571 :: d562_l2
private theorem d562_l1_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 1 d562_l1 = true := checkDesubChildren_cons_of d571_ok d562_l2_ok
private def d572 : DesubTree := (DG 2 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2457 ((A0.setP 0 3).setS 1 0) d572 = true := rfl
private def d562_l0 : List DesubTree := d572 :: d562_l1
private theorem d562_l0_ok : checkDesubChildren certSigmaS1Tbl st_2457 (A0.setP 0 3) 1 T 0 d562_l0 = true := checkDesubChildren_cons_of d572_ok d562_l1_ok
private def d562 : DesubTree := BS 1 d562_l0
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2457 (A0.setP 0 3) d562 = true := checkDesubTree_branchS_of rfl d562_l0_ok
private def d561_l3 : List DesubTree := d562 :: d561_tl
private theorem d561_l3_ok : checkDesubChildren certSigmaS1Tbl st_2457 A0 0 F 3 d561_l3 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d573 : DesubTree := (DR 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2457 (A0.setP 0 2) d573 = true := rfl
private def d561_l2 : List DesubTree := d573 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS1Tbl st_2457 A0 0 F 2 d561_l2 = true := checkDesubChildren_cons_of d573_ok d561_l3_ok
private def d574 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2457 (A0.setP 0 1) d574 = true := rfl
private def d561_l1 : List DesubTree := d574 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS1Tbl st_2457 A0 0 F 1 d561_l1 = true := checkDesubChildren_cons_of d574_ok d561_l2_ok
private def d575 : DesubTree := (DR 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2457 (A0.setP 0 0) d575 = true := rfl
private def d561_l0 : List DesubTree := d575 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS1Tbl st_2457 A0 0 F 0 d561_l0 = true := checkDesubChildren_cons_of d575_ok d561_l1_ok
private def d561 : DesubTree := BP 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2457 A0 d561 = true := checkDesubTree_branchP_of rfl d561_l0_ok
private theorem st_2457_ok : ∃ st mv, certSigmaS1Tbl.get 2457 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2457) (mv := MD d561) rfl (checkSigmaMove_desub_of rfl d561_ok)

private def st_2458 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d576_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d576_tl_ok : checkDesubChildren certSigmaS1Tbl st_2458 A0 0 F 2 d576_tl = true := rfl
private def d577 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2458 (A0.setP 0 1) d577 = true := rfl
private def d576_l1 : List DesubTree := d577 :: d576_tl
private theorem d576_l1_ok : checkDesubChildren certSigmaS1Tbl st_2458 A0 0 F 1 d576_l1 = true := checkDesubChildren_cons_of d577_ok d576_tl_ok
private def d578 : DesubTree := (DR 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2458 (A0.setP 0 0) d578 = true := rfl
private def d576_l0 : List DesubTree := d578 :: d576_l1
private theorem d576_l0_ok : checkDesubChildren certSigmaS1Tbl st_2458 A0 0 F 0 d576_l0 = true := checkDesubChildren_cons_of d578_ok d576_l1_ok
private def d576 : DesubTree := BP 0 d576_l0
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2458 A0 d576 = true := checkDesubTree_branchP_of rfl d576_l0_ok
private theorem st_2458_ok : ∃ st mv, certSigmaS1Tbl.get 2458 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2458) (mv := MD d576) rfl (checkSigmaMove_desub_of rfl d576_ok)

private def st_2459 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 7)
private def d579_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d579_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 A0 0 F 1 d579_tl = true := rfl
private def d580_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d580_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 6 d580_tl = true := rfl
private def d581_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 5) 1 F 1 d581_tl = true := rfl
private def d582_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d582_tl = true := rfl
private def d583 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d583 = true := rfl
private def d582_l3 : List DesubTree := d583 :: d582_tl
private theorem d582_l3_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d582_l3 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d584 : DesubTree := (DL 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d584 = true := rfl
private def d582_l2 : List DesubTree := d584 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d582_l2 = true := checkDesubChildren_cons_of d584_ok d582_l3_ok
private def d585 : DesubTree := (DL 0)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d585 = true := rfl
private def d582_l1 : List DesubTree := d585 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d582_l1 = true := checkDesubChildren_cons_of d585_ok d582_l2_ok
private def d586 : DesubTree := (DL 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d586 = true := rfl
private def d582_l0 : List DesubTree := d586 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d582_l0 = true := checkDesubChildren_cons_of d586_ok d582_l1_ok
private def d582 : DesubTree := BS 0 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 5).setP 1 0) d582 = true := checkDesubTree_branchS_of rfl d582_l0_ok
private def d581_l0 : List DesubTree := d582 :: d581_tl
private theorem d581_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 5) 1 F 0 d581_l0 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d581 : DesubTree := BP 1 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 5) d581 = true := checkDesubTree_branchP_of rfl d581_l0_ok
private def d580_l5 : List DesubTree := d581 :: d580_tl
private theorem d580_l5_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 5 d580_l5 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d587 : DesubTree := (DG 2 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 4) d587 = true := rfl
private def d580_l4 : List DesubTree := d587 :: d580_l5
private theorem d580_l4_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 4 d580_l4 = true := checkDesubChildren_cons_of d587_ok d580_l5_ok
private def d588_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 3) 1 F 1 d588_tl = true := rfl
private def d589_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d589_tl = true := rfl
private def d590 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d590 = true := rfl
private def d589_l3 : List DesubTree := d590 :: d589_tl
private theorem d589_l3_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d589_l3 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d591 : DesubTree := (DL 0)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d591 = true := rfl
private def d589_l2 : List DesubTree := d591 :: d589_l3
private theorem d589_l2_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d589_l2 = true := checkDesubChildren_cons_of d591_ok d589_l3_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d592 = true := rfl
private def d589_l1 : List DesubTree := d592 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d589_l1 = true := checkDesubChildren_cons_of d592_ok d589_l2_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2459 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d593 = true := rfl
private def d589_l0 : List DesubTree := d593 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d589_l0 = true := checkDesubChildren_cons_of d593_ok d589_l1_ok
private def d589 : DesubTree := BS 0 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2459 (((A0.setP 0 0).setS 1 3).setP 1 0) d589 = true := checkDesubTree_branchS_of rfl d589_l0_ok
private def d588_l0 : List DesubTree := d589 :: d588_tl
private theorem d588_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 3) 1 F 0 d588_l0 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d588 : DesubTree := BP 1 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 3) d588 = true := checkDesubTree_branchP_of rfl d588_l0_ok
private def d580_l3 : List DesubTree := d588 :: d580_l4
private theorem d580_l3_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 3 d580_l3 = true := checkDesubChildren_cons_of d588_ok d580_l4_ok
private def d594 : DesubTree := (DG 2 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 2) d594 = true := rfl
private def d580_l2 : List DesubTree := d594 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 2 d580_l2 = true := checkDesubChildren_cons_of d594_ok d580_l3_ok
private def d595 : DesubTree := (DG 2 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 1) d595 = true := rfl
private def d580_l1 : List DesubTree := d595 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 1 d580_l1 = true := checkDesubChildren_cons_of d595_ok d580_l2_ok
private def d596 : DesubTree := (DG 2 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2459 ((A0.setP 0 0).setS 1 0) d596 = true := rfl
private def d580_l0 : List DesubTree := d596 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 (A0.setP 0 0) 1 T 0 d580_l0 = true := checkDesubChildren_cons_of d596_ok d580_l1_ok
private def d580 : DesubTree := BS 1 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2459 (A0.setP 0 0) d580 = true := checkDesubTree_branchS_of rfl d580_l0_ok
private def d579_l0 : List DesubTree := d580 :: d579_tl
private theorem d579_l0_ok : checkDesubChildren certSigmaS1Tbl st_2459 A0 0 F 0 d579_l0 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d579 : DesubTree := BP 0 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2459 A0 d579 = true := checkDesubTree_branchP_of rfl d579_l0_ok
private theorem st_2459_ok : ∃ st mv, certSigmaS1Tbl.get 2459 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2459) (mv := MD d579) rfl (checkSigmaMove_desub_of rfl d579_ok)

private def st_2460 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d597_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d597_tl_ok : checkDesubChildren certSigmaS1Tbl st_2460 A0 0 F 1 d597_tl = true := rfl
private def d598_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS1Tbl st_2460 (A0.setP 0 0) 0 T 4 d598_tl = true := rfl
private def d599 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2460 ((A0.setP 0 0).setS 0 3) d599 = true := rfl
private def d598_l3 : List DesubTree := d599 :: d598_tl
private theorem d598_l3_ok : checkDesubChildren certSigmaS1Tbl st_2460 (A0.setP 0 0) 0 T 3 d598_l3 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2460 ((A0.setP 0 0).setS 0 2) d600 = true := rfl
private def d598_l2 : List DesubTree := d600 :: d598_l3
private theorem d598_l2_ok : checkDesubChildren certSigmaS1Tbl st_2460 (A0.setP 0 0) 0 T 2 d598_l2 = true := checkDesubChildren_cons_of d600_ok d598_l3_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2460 ((A0.setP 0 0).setS 0 1) d601 = true := rfl
private def d598_l1 : List DesubTree := d601 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS1Tbl st_2460 (A0.setP 0 0) 0 T 1 d598_l1 = true := checkDesubChildren_cons_of d601_ok d598_l2_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2460 ((A0.setP 0 0).setS 0 0) d602 = true := rfl
private def d598_l0 : List DesubTree := d602 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS1Tbl st_2460 (A0.setP 0 0) 0 T 0 d598_l0 = true := checkDesubChildren_cons_of d602_ok d598_l1_ok
private def d598 : DesubTree := BS 0 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2460 (A0.setP 0 0) d598 = true := checkDesubTree_branchS_of rfl d598_l0_ok
private def d597_l0 : List DesubTree := d598 :: d597_tl
private theorem d597_l0_ok : checkDesubChildren certSigmaS1Tbl st_2460 A0 0 F 0 d597_l0 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d597 : DesubTree := BP 0 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2460 A0 d597 = true := checkDesubTree_branchP_of rfl d597_l0_ok
private theorem st_2460_ok : ∃ st mv, certSigmaS1Tbl.get 2460 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2460) (mv := MD d597) rfl (checkSigmaMove_desub_of rfl d597_ok)

private def st_2461 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d603_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS1Tbl st_2461 A0 0 F 1 d603_tl = true := rfl
private def d604_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS1Tbl st_2461 (A0.setP 0 0) 0 T 4 d604_tl = true := rfl
private def d605 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2461 ((A0.setP 0 0).setS 0 3) d605 = true := rfl
private def d604_l3 : List DesubTree := d605 :: d604_tl
private theorem d604_l3_ok : checkDesubChildren certSigmaS1Tbl st_2461 (A0.setP 0 0) 0 T 3 d604_l3 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d606 : DesubTree := (DL 0)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2461 ((A0.setP 0 0).setS 0 2) d606 = true := rfl
private def d604_l2 : List DesubTree := d606 :: d604_l3
private theorem d604_l2_ok : checkDesubChildren certSigmaS1Tbl st_2461 (A0.setP 0 0) 0 T 2 d604_l2 = true := checkDesubChildren_cons_of d606_ok d604_l3_ok
private def d607 : DesubTree := (DL 0)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2461 ((A0.setP 0 0).setS 0 1) d607 = true := rfl
private def d604_l1 : List DesubTree := d607 :: d604_l2
private theorem d604_l1_ok : checkDesubChildren certSigmaS1Tbl st_2461 (A0.setP 0 0) 0 T 1 d604_l1 = true := checkDesubChildren_cons_of d607_ok d604_l2_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2461 ((A0.setP 0 0).setS 0 0) d608 = true := rfl
private def d604_l0 : List DesubTree := d608 :: d604_l1
private theorem d604_l0_ok : checkDesubChildren certSigmaS1Tbl st_2461 (A0.setP 0 0) 0 T 0 d604_l0 = true := checkDesubChildren_cons_of d608_ok d604_l1_ok
private def d604 : DesubTree := BS 0 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2461 (A0.setP 0 0) d604 = true := checkDesubTree_branchS_of rfl d604_l0_ok
private def d603_l0 : List DesubTree := d604 :: d603_tl
private theorem d603_l0_ok : checkDesubChildren certSigmaS1Tbl st_2461 A0 0 F 0 d603_l0 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d603 : DesubTree := BP 0 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2461 A0 d603 = true := checkDesubTree_branchP_of rfl d603_l0_ok
private theorem st_2461_ok : ∃ st mv, certSigmaS1Tbl.get 2461 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2461) (mv := MD d603) rfl (checkSigmaMove_desub_of rfl d603_ok)

private def st_2462 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d609_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS1Tbl st_2462 A0 0 F 0 d609_tl = true := rfl
private def d609 : DesubTree := BP 0 d609_tl
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2462 A0 d609 = true := checkDesubTree_branchP_of rfl d609_tl_ok
private theorem st_2462_ok : ∃ st mv, certSigmaS1Tbl.get 2462 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2462) (mv := MD d609) rfl (checkSigmaMove_desub_of rfl d609_ok)

private def st_2463 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 3)
private def d610_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl st_2463 A0 0 F 1 d610_tl = true := rfl
private def d611_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS1Tbl st_2463 (A0.setP 0 0) 0 T 4 d611_tl = true := rfl
private def d612 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2463 ((A0.setP 0 0).setS 0 3) d612 = true := rfl
private def d611_l3 : List DesubTree := d612 :: d611_tl
private theorem d611_l3_ok : checkDesubChildren certSigmaS1Tbl st_2463 (A0.setP 0 0) 0 T 3 d611_l3 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2463 ((A0.setP 0 0).setS 0 2) d613 = true := rfl
private def d611_l2 : List DesubTree := d613 :: d611_l3
private theorem d611_l2_ok : checkDesubChildren certSigmaS1Tbl st_2463 (A0.setP 0 0) 0 T 2 d611_l2 = true := checkDesubChildren_cons_of d613_ok d611_l3_ok
private def d614 : DesubTree := (DL 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2463 ((A0.setP 0 0).setS 0 1) d614 = true := rfl
private def d611_l1 : List DesubTree := d614 :: d611_l2
private theorem d611_l1_ok : checkDesubChildren certSigmaS1Tbl st_2463 (A0.setP 0 0) 0 T 1 d611_l1 = true := checkDesubChildren_cons_of d614_ok d611_l2_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2463 ((A0.setP 0 0).setS 0 0) d615 = true := rfl
private def d611_l0 : List DesubTree := d615 :: d611_l1
private theorem d611_l0_ok : checkDesubChildren certSigmaS1Tbl st_2463 (A0.setP 0 0) 0 T 0 d611_l0 = true := checkDesubChildren_cons_of d615_ok d611_l1_ok
private def d611 : DesubTree := BS 0 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2463 (A0.setP 0 0) d611 = true := checkDesubTree_branchS_of rfl d611_l0_ok
private def d610_l0 : List DesubTree := d611 :: d610_tl
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl st_2463 A0 0 F 0 d610_l0 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d610 : DesubTree := BP 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2463 A0 d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private theorem st_2463_ok : ∃ st mv, certSigmaS1Tbl.get 2463 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2463) (mv := MD d610) rfl (checkSigmaMove_desub_of rfl d610_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2464 sl4 = true := rfl

private def st_2465 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 3)
private def d616_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl st_2465 A0 0 T 0 d616_tl = true := rfl
private def d616 : DesubTree := BS 0 d616_tl
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2465 A0 d616 = true := checkDesubTree_branchS_of rfl d616_tl_ok
private theorem st_2465_ok : ∃ st mv, certSigmaS1Tbl.get 2465 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2465) (mv := MD d616) rfl (checkSigmaMove_desub_of rfl d616_ok)

private def st_2466 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 7)
private def d617_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 A0 0 F 1 d617_tl = true := rfl
private def d618_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 6 d618_tl = true := rfl
private def d619_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d619_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 5) 1 F 1 d619_tl = true := rfl
private def d620_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d620_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d620_tl = true := rfl
private def d621 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d621 = true := rfl
private def d620_l3 : List DesubTree := d621 :: d620_tl
private theorem d620_l3_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d620_l3 = true := checkDesubChildren_cons_of d621_ok d620_tl_ok
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d622 = true := rfl
private def d620_l2 : List DesubTree := d622 :: d620_l3
private theorem d620_l2_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d620_l2 = true := checkDesubChildren_cons_of d622_ok d620_l3_ok
private def d623 : DesubTree := (DL 0)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d623 = true := rfl
private def d620_l1 : List DesubTree := d623 :: d620_l2
private theorem d620_l1_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d620_l1 = true := checkDesubChildren_cons_of d623_ok d620_l2_ok
private def d624 : DesubTree := (DL 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d624 = true := rfl
private def d620_l0 : List DesubTree := d624 :: d620_l1
private theorem d620_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d620_l0 = true := checkDesubChildren_cons_of d624_ok d620_l1_ok
private def d620 : DesubTree := BS 0 d620_l0
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 5).setP 1 0) d620 = true := checkDesubTree_branchS_of rfl d620_l0_ok
private def d619_l0 : List DesubTree := d620 :: d619_tl
private theorem d619_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 5) 1 F 0 d619_l0 = true := checkDesubChildren_cons_of d620_ok d619_tl_ok
private def d619 : DesubTree := BP 1 d619_l0
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 5) d619 = true := checkDesubTree_branchP_of rfl d619_l0_ok
private def d618_l5 : List DesubTree := d619 :: d618_tl
private theorem d618_l5_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 5 d618_l5 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d625 : DesubTree := (DG 2 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 4) d625 = true := rfl
private def d618_l4 : List DesubTree := d625 :: d618_l5
private theorem d618_l4_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 4 d618_l4 = true := checkDesubChildren_cons_of d625_ok d618_l5_ok
private def d626_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d626_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 3) 1 F 1 d626_tl = true := rfl
private def d627_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d627_tl_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d627_tl = true := rfl
private def d628 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d628 = true := rfl
private def d627_l3 : List DesubTree := d628 :: d627_tl
private theorem d627_l3_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d627_l3 = true := checkDesubChildren_cons_of d628_ok d627_tl_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d629 = true := rfl
private def d627_l2 : List DesubTree := d629 :: d627_l3
private theorem d627_l2_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d627_l2 = true := checkDesubChildren_cons_of d629_ok d627_l3_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d630 = true := rfl
private def d627_l1 : List DesubTree := d630 :: d627_l2
private theorem d627_l1_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d627_l1 = true := checkDesubChildren_cons_of d630_ok d627_l2_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2466 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d631 = true := rfl
private def d627_l0 : List DesubTree := d631 :: d627_l1
private theorem d627_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d627_l0 = true := checkDesubChildren_cons_of d631_ok d627_l1_ok
private def d627 : DesubTree := BS 0 d627_l0
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2466 (((A0.setP 0 0).setS 1 3).setP 1 0) d627 = true := checkDesubTree_branchS_of rfl d627_l0_ok
private def d626_l0 : List DesubTree := d627 :: d626_tl
private theorem d626_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 3) 1 F 0 d626_l0 = true := checkDesubChildren_cons_of d627_ok d626_tl_ok
private def d626 : DesubTree := BP 1 d626_l0
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 3) d626 = true := checkDesubTree_branchP_of rfl d626_l0_ok
private def d618_l3 : List DesubTree := d626 :: d618_l4
private theorem d618_l3_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 3 d618_l3 = true := checkDesubChildren_cons_of d626_ok d618_l4_ok
private def d632 : DesubTree := (DG 2 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 2) d632 = true := rfl
private def d618_l2 : List DesubTree := d632 :: d618_l3
private theorem d618_l2_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 2 d618_l2 = true := checkDesubChildren_cons_of d632_ok d618_l3_ok
private def d633 : DesubTree := (DG 2 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 1) d633 = true := rfl
private def d618_l1 : List DesubTree := d633 :: d618_l2
private theorem d618_l1_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 1 d618_l1 = true := checkDesubChildren_cons_of d633_ok d618_l2_ok
private def d634 : DesubTree := (DG 2 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2466 ((A0.setP 0 0).setS 1 0) d634 = true := rfl
private def d618_l0 : List DesubTree := d634 :: d618_l1
private theorem d618_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 (A0.setP 0 0) 1 T 0 d618_l0 = true := checkDesubChildren_cons_of d634_ok d618_l1_ok
private def d618 : DesubTree := BS 1 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2466 (A0.setP 0 0) d618 = true := checkDesubTree_branchS_of rfl d618_l0_ok
private def d617_l0 : List DesubTree := d618 :: d617_tl
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl st_2466 A0 0 F 0 d617_l0 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d617 : DesubTree := BP 0 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2466 A0 d617 = true := checkDesubTree_branchP_of rfl d617_l0_ok
private theorem st_2466_ok : ∃ st mv, certSigmaS1Tbl.get 2466 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2466) (mv := MD d617) rfl (checkSigmaMove_desub_of rfl d617_ok)

private def st_2467 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d635_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d635_tl_ok : checkDesubChildren certSigmaS1Tbl st_2467 A0 0 F 1 d635_tl = true := rfl
private def d636_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d636_tl_ok : checkDesubChildren certSigmaS1Tbl st_2467 (A0.setP 0 0) 0 T 4 d636_tl = true := rfl
private def d637 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2467 ((A0.setP 0 0).setS 0 3) d637 = true := rfl
private def d636_l3 : List DesubTree := d637 :: d636_tl
private theorem d636_l3_ok : checkDesubChildren certSigmaS1Tbl st_2467 (A0.setP 0 0) 0 T 3 d636_l3 = true := checkDesubChildren_cons_of d637_ok d636_tl_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2467 ((A0.setP 0 0).setS 0 2) d638 = true := rfl
private def d636_l2 : List DesubTree := d638 :: d636_l3
private theorem d636_l2_ok : checkDesubChildren certSigmaS1Tbl st_2467 (A0.setP 0 0) 0 T 2 d636_l2 = true := checkDesubChildren_cons_of d638_ok d636_l3_ok
private def d639 : DesubTree := (DL 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2467 ((A0.setP 0 0).setS 0 1) d639 = true := rfl
private def d636_l1 : List DesubTree := d639 :: d636_l2
private theorem d636_l1_ok : checkDesubChildren certSigmaS1Tbl st_2467 (A0.setP 0 0) 0 T 1 d636_l1 = true := checkDesubChildren_cons_of d639_ok d636_l2_ok
private def d640 : DesubTree := (DL 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2467 ((A0.setP 0 0).setS 0 0) d640 = true := rfl
private def d636_l0 : List DesubTree := d640 :: d636_l1
private theorem d636_l0_ok : checkDesubChildren certSigmaS1Tbl st_2467 (A0.setP 0 0) 0 T 0 d636_l0 = true := checkDesubChildren_cons_of d640_ok d636_l1_ok
private def d636 : DesubTree := BS 0 d636_l0
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2467 (A0.setP 0 0) d636 = true := checkDesubTree_branchS_of rfl d636_l0_ok
private def d635_l0 : List DesubTree := d636 :: d635_tl
private theorem d635_l0_ok : checkDesubChildren certSigmaS1Tbl st_2467 A0 0 F 0 d635_l0 = true := checkDesubChildren_cons_of d636_ok d635_tl_ok
private def d635 : DesubTree := BP 0 d635_l0
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2467 A0 d635 = true := checkDesubTree_branchP_of rfl d635_l0_ok
private theorem st_2467_ok : ∃ st mv, certSigmaS1Tbl.get 2467 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2467) (mv := MD d635) rfl (checkSigmaMove_desub_of rfl d635_ok)

private def st_2468 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d641_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d641_tl_ok : checkDesubChildren certSigmaS1Tbl st_2468 A0 0 F 1 d641_tl = true := rfl
private def d642_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d642_tl_ok : checkDesubChildren certSigmaS1Tbl st_2468 (A0.setP 0 0) 0 T 4 d642_tl = true := rfl
private def d643 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2468 ((A0.setP 0 0).setS 0 3) d643 = true := rfl
private def d642_l3 : List DesubTree := d643 :: d642_tl
private theorem d642_l3_ok : checkDesubChildren certSigmaS1Tbl st_2468 (A0.setP 0 0) 0 T 3 d642_l3 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2468 ((A0.setP 0 0).setS 0 2) d644 = true := rfl
private def d642_l2 : List DesubTree := d644 :: d642_l3
private theorem d642_l2_ok : checkDesubChildren certSigmaS1Tbl st_2468 (A0.setP 0 0) 0 T 2 d642_l2 = true := checkDesubChildren_cons_of d644_ok d642_l3_ok
private def d645 : DesubTree := (DL 0)
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2468 ((A0.setP 0 0).setS 0 1) d645 = true := rfl
private def d642_l1 : List DesubTree := d645 :: d642_l2
private theorem d642_l1_ok : checkDesubChildren certSigmaS1Tbl st_2468 (A0.setP 0 0) 0 T 1 d642_l1 = true := checkDesubChildren_cons_of d645_ok d642_l2_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2468 ((A0.setP 0 0).setS 0 0) d646 = true := rfl
private def d642_l0 : List DesubTree := d646 :: d642_l1
private theorem d642_l0_ok : checkDesubChildren certSigmaS1Tbl st_2468 (A0.setP 0 0) 0 T 0 d642_l0 = true := checkDesubChildren_cons_of d646_ok d642_l1_ok
private def d642 : DesubTree := BS 0 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2468 (A0.setP 0 0) d642 = true := checkDesubTree_branchS_of rfl d642_l0_ok
private def d641_l0 : List DesubTree := d642 :: d641_tl
private theorem d641_l0_ok : checkDesubChildren certSigmaS1Tbl st_2468 A0 0 F 0 d641_l0 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d641 : DesubTree := BP 0 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2468 A0 d641 = true := checkDesubTree_branchP_of rfl d641_l0_ok
private theorem st_2468_ok : ∃ st mv, certSigmaS1Tbl.get 2468 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2468) (mv := MD d641) rfl (checkSigmaMove_desub_of rfl d641_ok)

private def st_2469 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 3)
private def d647_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl st_2469 A0 0 F 1 d647_tl = true := rfl
private def d648_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d648_tl_ok : checkDesubChildren certSigmaS1Tbl st_2469 (A0.setP 0 0) 0 T 4 d648_tl = true := rfl
private def d649 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2469 ((A0.setP 0 0).setS 0 3) d649 = true := rfl
private def d648_l3 : List DesubTree := d649 :: d648_tl
private theorem d648_l3_ok : checkDesubChildren certSigmaS1Tbl st_2469 (A0.setP 0 0) 0 T 3 d648_l3 = true := checkDesubChildren_cons_of d649_ok d648_tl_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2469 ((A0.setP 0 0).setS 0 2) d650 = true := rfl
private def d648_l2 : List DesubTree := d650 :: d648_l3
private theorem d648_l2_ok : checkDesubChildren certSigmaS1Tbl st_2469 (A0.setP 0 0) 0 T 2 d648_l2 = true := checkDesubChildren_cons_of d650_ok d648_l3_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2469 ((A0.setP 0 0).setS 0 1) d651 = true := rfl
private def d648_l1 : List DesubTree := d651 :: d648_l2
private theorem d648_l1_ok : checkDesubChildren certSigmaS1Tbl st_2469 (A0.setP 0 0) 0 T 1 d648_l1 = true := checkDesubChildren_cons_of d651_ok d648_l2_ok
private def d652 : DesubTree := (DL 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2469 ((A0.setP 0 0).setS 0 0) d652 = true := rfl
private def d648_l0 : List DesubTree := d652 :: d648_l1
private theorem d648_l0_ok : checkDesubChildren certSigmaS1Tbl st_2469 (A0.setP 0 0) 0 T 0 d648_l0 = true := checkDesubChildren_cons_of d652_ok d648_l1_ok
private def d648 : DesubTree := BS 0 d648_l0
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2469 (A0.setP 0 0) d648 = true := checkDesubTree_branchS_of rfl d648_l0_ok
private def d647_l0 : List DesubTree := d648 :: d647_tl
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl st_2469 A0 0 F 0 d647_l0 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d647 : DesubTree := BP 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2469 A0 d647 = true := checkDesubTree_branchP_of rfl d647_l0_ok
private theorem st_2469_ok : ∃ st mv, certSigmaS1Tbl.get 2469 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2469) (mv := MD d647) rfl (checkSigmaMove_desub_of rfl d647_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2470 sl5 = true := rfl

private def st_2472 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def d653_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS1Tbl st_2472 A0 0 F 1 d653_tl = true := rfl
private def d654_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl st_2472 (A0.setP 0 0) 0 T 4 d654_tl = true := rfl
private def d655 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2472 ((A0.setP 0 0).setS 0 3) d655 = true := rfl
private def d654_l3 : List DesubTree := d655 :: d654_tl
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl st_2472 (A0.setP 0 0) 0 T 3 d654_l3 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DL 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2472 ((A0.setP 0 0).setS 0 2) d656 = true := rfl
private def d654_l2 : List DesubTree := d656 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl st_2472 (A0.setP 0 0) 0 T 2 d654_l2 = true := checkDesubChildren_cons_of d656_ok d654_l3_ok
private def d657 : DesubTree := (DL 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2472 ((A0.setP 0 0).setS 0 1) d657 = true := rfl
private def d654_l1 : List DesubTree := d657 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl st_2472 (A0.setP 0 0) 0 T 1 d654_l1 = true := checkDesubChildren_cons_of d657_ok d654_l2_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2472 ((A0.setP 0 0).setS 0 0) d658 = true := rfl
private def d654_l0 : List DesubTree := d658 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl st_2472 (A0.setP 0 0) 0 T 0 d654_l0 = true := checkDesubChildren_cons_of d658_ok d654_l1_ok
private def d654 : DesubTree := BS 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2472 (A0.setP 0 0) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d653_l0 : List DesubTree := d654 :: d653_tl
private theorem d653_l0_ok : checkDesubChildren certSigmaS1Tbl st_2472 A0 0 F 0 d653_l0 = true := checkDesubChildren_cons_of d654_ok d653_tl_ok
private def d653 : DesubTree := BP 0 d653_l0
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2472 A0 d653 = true := checkDesubTree_branchP_of rfl d653_l0_ok
private theorem st_2472_ok : ∃ st mv, certSigmaS1Tbl.get 2472 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2472) (mv := MD d653) rfl (checkSigmaMove_desub_of rfl d653_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2473 sl6 = true := rfl

private def st_2474 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F])] 7)
private def d659_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d659_tl_ok : checkDesubChildren certSigmaS1Tbl st_2474 A0 0 T 3 d659_tl = true := rfl
private def d660_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d660_tl_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 7 d660_tl = true := rfl
private def d661_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 6) 1 T 0 d661_tl = true := rfl
private def d661 : DesubTree := BS 1 d661_tl
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 6) d661 = true := checkDesubTree_branchS_of rfl d661_tl_ok
private def d660_l6 : List DesubTree := d661 :: d660_tl
private theorem d660_l6_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 6 d660_l6 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d662 : DesubTree := (DG 2 1)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 5) d662 = true := rfl
private def d660_l5 : List DesubTree := d662 :: d660_l6
private theorem d660_l5_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 5 d660_l5 = true := checkDesubChildren_cons_of d662_ok d660_l6_ok
private def d663 : DesubTree := (DG 2 1)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 4) d663 = true := rfl
private def d660_l4 : List DesubTree := d663 :: d660_l5
private theorem d660_l4_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 4 d660_l4 = true := checkDesubChildren_cons_of d663_ok d660_l5_ok
private def d664 : DesubTree := (DG 2 1)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 3) d664 = true := rfl
private def d660_l3 : List DesubTree := d664 :: d660_l4
private theorem d660_l3_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 3 d660_l3 = true := checkDesubChildren_cons_of d664_ok d660_l4_ok
private def d665 : DesubTree := (DG 2 1)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 2) d665 = true := rfl
private def d660_l2 : List DesubTree := d665 :: d660_l3
private theorem d660_l2_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 2 d660_l2 = true := checkDesubChildren_cons_of d665_ok d660_l3_ok
private def d666 : DesubTree := (DG 2 1)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 1) d666 = true := rfl
private def d660_l1 : List DesubTree := d666 :: d660_l2
private theorem d660_l1_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 1 d660_l1 = true := checkDesubChildren_cons_of d666_ok d660_l2_ok
private def d667 : DesubTree := (DG 2 1)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2474 ((A0.setS 0 2).setP 1 0) d667 = true := rfl
private def d660_l0 : List DesubTree := d667 :: d660_l1
private theorem d660_l0_ok : checkDesubChildren certSigmaS1Tbl st_2474 (A0.setS 0 2) 1 F 0 d660_l0 = true := checkDesubChildren_cons_of d667_ok d660_l1_ok
private def d660 : DesubTree := BP 1 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2474 (A0.setS 0 2) d660 = true := checkDesubTree_branchP_of rfl d660_l0_ok
private def d659_l2 : List DesubTree := d660 :: d659_tl
private theorem d659_l2_ok : checkDesubChildren certSigmaS1Tbl st_2474 A0 0 T 2 d659_l2 = true := checkDesubChildren_cons_of d660_ok d659_tl_ok
private def d668 : DesubTree := (DL 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2474 (A0.setS 0 1) d668 = true := rfl
private def d659_l1 : List DesubTree := d668 :: d659_l2
private theorem d659_l1_ok : checkDesubChildren certSigmaS1Tbl st_2474 A0 0 T 1 d659_l1 = true := checkDesubChildren_cons_of d668_ok d659_l2_ok
private def d669 : DesubTree := (DL 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2474 (A0.setS 0 0) d669 = true := rfl
private def d659_l0 : List DesubTree := d669 :: d659_l1
private theorem d659_l0_ok : checkDesubChildren certSigmaS1Tbl st_2474 A0 0 T 0 d659_l0 = true := checkDesubChildren_cons_of d669_ok d659_l1_ok
private def d659 : DesubTree := BS 0 d659_l0
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2474 A0 d659 = true := checkDesubTree_branchS_of rfl d659_l0_ok
private theorem st_2474_ok : ∃ st mv, certSigmaS1Tbl.get 2474 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2474) (mv := MD d659) rfl (checkSigmaMove_desub_of rfl d659_ok)

private def st_2475 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F])] 7)
private def d670_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS1Tbl st_2475 A0 0 T 3 d670_tl = true := rfl
private def d671_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d671_tl_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 7 d671_tl = true := rfl
private def d672_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d672_tl_ok : checkDesubChildren certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 6) 1 T 0 d672_tl = true := rfl
private def d672 : DesubTree := BS 1 d672_tl
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 6) d672 = true := checkDesubTree_branchS_of rfl d672_tl_ok
private def d671_l6 : List DesubTree := d672 :: d671_tl
private theorem d671_l6_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 6 d671_l6 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d673 : DesubTree := (DG 2 1)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 5) d673 = true := rfl
private def d671_l5 : List DesubTree := d673 :: d671_l6
private theorem d671_l5_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 5 d671_l5 = true := checkDesubChildren_cons_of d673_ok d671_l6_ok
private def d674 : DesubTree := (DG 2 1)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 4) d674 = true := rfl
private def d671_l4 : List DesubTree := d674 :: d671_l5
private theorem d671_l4_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 4 d671_l4 = true := checkDesubChildren_cons_of d674_ok d671_l5_ok
private def d675 : DesubTree := (DG 2 1)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 3) d675 = true := rfl
private def d671_l3 : List DesubTree := d675 :: d671_l4
private theorem d671_l3_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 3 d671_l3 = true := checkDesubChildren_cons_of d675_ok d671_l4_ok
private def d676 : DesubTree := (DG 2 1)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 2) d676 = true := rfl
private def d671_l2 : List DesubTree := d676 :: d671_l3
private theorem d671_l2_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 2 d671_l2 = true := checkDesubChildren_cons_of d676_ok d671_l3_ok
private def d677 : DesubTree := (DG 2 1)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 1) d677 = true := rfl
private def d671_l1 : List DesubTree := d677 :: d671_l2
private theorem d671_l1_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 1 d671_l1 = true := checkDesubChildren_cons_of d677_ok d671_l2_ok
private def d678 : DesubTree := (DG 2 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2475 ((A0.setS 0 2).setP 1 0) d678 = true := rfl
private def d671_l0 : List DesubTree := d678 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS1Tbl st_2475 (A0.setS 0 2) 1 F 0 d671_l0 = true := checkDesubChildren_cons_of d678_ok d671_l1_ok
private def d671 : DesubTree := BP 1 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2475 (A0.setS 0 2) d671 = true := checkDesubTree_branchP_of rfl d671_l0_ok
private def d670_l2 : List DesubTree := d671 :: d670_tl
private theorem d670_l2_ok : checkDesubChildren certSigmaS1Tbl st_2475 A0 0 T 2 d670_l2 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d679 : DesubTree := (DL 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2475 (A0.setS 0 1) d679 = true := rfl
private def d670_l1 : List DesubTree := d679 :: d670_l2
private theorem d670_l1_ok : checkDesubChildren certSigmaS1Tbl st_2475 A0 0 T 1 d670_l1 = true := checkDesubChildren_cons_of d679_ok d670_l2_ok
private def d680 : DesubTree := (DL 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2475 (A0.setS 0 0) d680 = true := rfl
private def d670_l0 : List DesubTree := d680 :: d670_l1
private theorem d670_l0_ok : checkDesubChildren certSigmaS1Tbl st_2475 A0 0 T 0 d670_l0 = true := checkDesubChildren_cons_of d680_ok d670_l1_ok
private def d670 : DesubTree := BS 0 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2475 A0 d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private theorem st_2475_ok : ∃ st mv, certSigmaS1Tbl.get 2475 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2475) (mv := MD d670) rfl (checkSigmaMove_desub_of rfl d670_ok)

private def st_2476 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F])] 7)
private def d681_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 A0 0 F 1 d681_tl = true := rfl
private def d682_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 6 d682_tl = true := rfl
private def d683_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d683_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 5) 1 F 1 d683_tl = true := rfl
private def d684_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d684_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d684_tl = true := rfl
private def d685 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d685 = true := rfl
private def d684_l3 : List DesubTree := d685 :: d684_tl
private theorem d684_l3_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d684_l3 = true := checkDesubChildren_cons_of d685_ok d684_tl_ok
private def d686 : DesubTree := (DL 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d686 = true := rfl
private def d684_l2 : List DesubTree := d686 :: d684_l3
private theorem d684_l2_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d684_l2 = true := checkDesubChildren_cons_of d686_ok d684_l3_ok
private def d687 : DesubTree := (DL 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d687 = true := rfl
private def d684_l1 : List DesubTree := d687 :: d684_l2
private theorem d684_l1_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d684_l1 = true := checkDesubChildren_cons_of d687_ok d684_l2_ok
private def d688 : DesubTree := (DL 0)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d688 = true := rfl
private def d684_l0 : List DesubTree := d688 :: d684_l1
private theorem d684_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d684_l0 = true := checkDesubChildren_cons_of d688_ok d684_l1_ok
private def d684 : DesubTree := BS 0 d684_l0
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 5).setP 1 0) d684 = true := checkDesubTree_branchS_of rfl d684_l0_ok
private def d683_l0 : List DesubTree := d684 :: d683_tl
private theorem d683_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 5) 1 F 0 d683_l0 = true := checkDesubChildren_cons_of d684_ok d683_tl_ok
private def d683 : DesubTree := BP 1 d683_l0
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 5) d683 = true := checkDesubTree_branchP_of rfl d683_l0_ok
private def d682_l5 : List DesubTree := d683 :: d682_tl
private theorem d682_l5_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 5 d682_l5 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d689 : DesubTree := (DG 2 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 4) d689 = true := rfl
private def d682_l4 : List DesubTree := d689 :: d682_l5
private theorem d682_l4_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 4 d682_l4 = true := checkDesubChildren_cons_of d689_ok d682_l5_ok
private def d690_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 3) 1 F 1 d690_tl = true := rfl
private def d691_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d691_tl = true := rfl
private def d692 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d692 = true := rfl
private def d691_l3 : List DesubTree := d692 :: d691_tl
private theorem d691_l3_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d691_l3 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DL 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d693 = true := rfl
private def d691_l2 : List DesubTree := d693 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d691_l2 = true := checkDesubChildren_cons_of d693_ok d691_l3_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d694 = true := rfl
private def d691_l1 : List DesubTree := d694 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d691_l1 = true := checkDesubChildren_cons_of d694_ok d691_l2_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2476 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d695 = true := rfl
private def d691_l0 : List DesubTree := d695 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d691_l0 = true := checkDesubChildren_cons_of d695_ok d691_l1_ok
private def d691 : DesubTree := BS 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2476 (((A0.setP 0 0).setS 1 3).setP 1 0) d691 = true := checkDesubTree_branchS_of rfl d691_l0_ok
private def d690_l0 : List DesubTree := d691 :: d690_tl
private theorem d690_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 3) 1 F 0 d690_l0 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d690 : DesubTree := BP 1 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 3) d690 = true := checkDesubTree_branchP_of rfl d690_l0_ok
private def d682_l3 : List DesubTree := d690 :: d682_l4
private theorem d682_l3_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 3 d682_l3 = true := checkDesubChildren_cons_of d690_ok d682_l4_ok
private def d696 : DesubTree := (DG 2 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 2) d696 = true := rfl
private def d682_l2 : List DesubTree := d696 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 2 d682_l2 = true := checkDesubChildren_cons_of d696_ok d682_l3_ok
private def d697 : DesubTree := (DG 2 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 1) d697 = true := rfl
private def d682_l1 : List DesubTree := d697 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 1 d682_l1 = true := checkDesubChildren_cons_of d697_ok d682_l2_ok
private def d698 : DesubTree := (DG 2 0)
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2476 ((A0.setP 0 0).setS 1 0) d698 = true := rfl
private def d682_l0 : List DesubTree := d698 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 (A0.setP 0 0) 1 T 0 d682_l0 = true := checkDesubChildren_cons_of d698_ok d682_l1_ok
private def d682 : DesubTree := BS 1 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2476 (A0.setP 0 0) d682 = true := checkDesubTree_branchS_of rfl d682_l0_ok
private def d681_l0 : List DesubTree := d682 :: d681_tl
private theorem d681_l0_ok : checkDesubChildren certSigmaS1Tbl st_2476 A0 0 F 0 d681_l0 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d681 : DesubTree := BP 0 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2476 A0 d681 = true := checkDesubTree_branchP_of rfl d681_l0_ok
private theorem st_2476_ok : ∃ st mv, certSigmaS1Tbl.get 2476 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2476) (mv := MD d681) rfl (checkSigmaMove_desub_of rfl d681_ok)

private def st_2477 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d699_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d699_tl_ok : checkDesubChildren certSigmaS1Tbl st_2477 A0 0 F 1 d699_tl = true := rfl
private def d700_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d700_tl_ok : checkDesubChildren certSigmaS1Tbl st_2477 (A0.setP 0 0) 0 T 4 d700_tl = true := rfl
private def d701 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2477 ((A0.setP 0 0).setS 0 3) d701 = true := rfl
private def d700_l3 : List DesubTree := d701 :: d700_tl
private theorem d700_l3_ok : checkDesubChildren certSigmaS1Tbl st_2477 (A0.setP 0 0) 0 T 3 d700_l3 = true := checkDesubChildren_cons_of d701_ok d700_tl_ok
private def d702 : DesubTree := (DL 0)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2477 ((A0.setP 0 0).setS 0 2) d702 = true := rfl
private def d700_l2 : List DesubTree := d702 :: d700_l3
private theorem d700_l2_ok : checkDesubChildren certSigmaS1Tbl st_2477 (A0.setP 0 0) 0 T 2 d700_l2 = true := checkDesubChildren_cons_of d702_ok d700_l3_ok
private def d703 : DesubTree := (DL 0)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2477 ((A0.setP 0 0).setS 0 1) d703 = true := rfl
private def d700_l1 : List DesubTree := d703 :: d700_l2
private theorem d700_l1_ok : checkDesubChildren certSigmaS1Tbl st_2477 (A0.setP 0 0) 0 T 1 d700_l1 = true := checkDesubChildren_cons_of d703_ok d700_l2_ok
private def d704 : DesubTree := (DL 0)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2477 ((A0.setP 0 0).setS 0 0) d704 = true := rfl
private def d700_l0 : List DesubTree := d704 :: d700_l1
private theorem d700_l0_ok : checkDesubChildren certSigmaS1Tbl st_2477 (A0.setP 0 0) 0 T 0 d700_l0 = true := checkDesubChildren_cons_of d704_ok d700_l1_ok
private def d700 : DesubTree := BS 0 d700_l0
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2477 (A0.setP 0 0) d700 = true := checkDesubTree_branchS_of rfl d700_l0_ok
private def d699_l0 : List DesubTree := d700 :: d699_tl
private theorem d699_l0_ok : checkDesubChildren certSigmaS1Tbl st_2477 A0 0 F 0 d699_l0 = true := checkDesubChildren_cons_of d700_ok d699_tl_ok
private def d699 : DesubTree := BP 0 d699_l0
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2477 A0 d699 = true := checkDesubTree_branchP_of rfl d699_l0_ok
private theorem st_2477_ok : ∃ st mv, certSigmaS1Tbl.get 2477 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2477) (mv := MD d699) rfl (checkSigmaMove_desub_of rfl d699_ok)

private def st_2478 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d705_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS1Tbl st_2478 A0 0 F 1 d705_tl = true := rfl
private def d706_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS1Tbl st_2478 (A0.setP 0 0) 0 T 4 d706_tl = true := rfl
private def d707 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2478 ((A0.setP 0 0).setS 0 3) d707 = true := rfl
private def d706_l3 : List DesubTree := d707 :: d706_tl
private theorem d706_l3_ok : checkDesubChildren certSigmaS1Tbl st_2478 (A0.setP 0 0) 0 T 3 d706_l3 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2478 ((A0.setP 0 0).setS 0 2) d708 = true := rfl
private def d706_l2 : List DesubTree := d708 :: d706_l3
private theorem d706_l2_ok : checkDesubChildren certSigmaS1Tbl st_2478 (A0.setP 0 0) 0 T 2 d706_l2 = true := checkDesubChildren_cons_of d708_ok d706_l3_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2478 ((A0.setP 0 0).setS 0 1) d709 = true := rfl
private def d706_l1 : List DesubTree := d709 :: d706_l2
private theorem d706_l1_ok : checkDesubChildren certSigmaS1Tbl st_2478 (A0.setP 0 0) 0 T 1 d706_l1 = true := checkDesubChildren_cons_of d709_ok d706_l2_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2478 ((A0.setP 0 0).setS 0 0) d710 = true := rfl
private def d706_l0 : List DesubTree := d710 :: d706_l1
private theorem d706_l0_ok : checkDesubChildren certSigmaS1Tbl st_2478 (A0.setP 0 0) 0 T 0 d706_l0 = true := checkDesubChildren_cons_of d710_ok d706_l1_ok
private def d706 : DesubTree := BS 0 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2478 (A0.setP 0 0) d706 = true := checkDesubTree_branchS_of rfl d706_l0_ok
private def d705_l0 : List DesubTree := d706 :: d705_tl
private theorem d705_l0_ok : checkDesubChildren certSigmaS1Tbl st_2478 A0 0 F 0 d705_l0 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d705 : DesubTree := BP 0 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2478 A0 d705 = true := checkDesubTree_branchP_of rfl d705_l0_ok
private theorem st_2478_ok : ∃ st mv, certSigmaS1Tbl.get 2478 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2478) (mv := MD d705) rfl (checkSigmaMove_desub_of rfl d705_ok)

private def st_2479 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d711_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS1Tbl st_2479 A0 0 F 1 d711_tl = true := rfl
private def d712_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d712_tl_ok : checkDesubChildren certSigmaS1Tbl st_2479 (A0.setP 0 0) 0 T 4 d712_tl = true := rfl
private def d713 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2479 ((A0.setP 0 0).setS 0 3) d713 = true := rfl
private def d712_l3 : List DesubTree := d713 :: d712_tl
private theorem d712_l3_ok : checkDesubChildren certSigmaS1Tbl st_2479 (A0.setP 0 0) 0 T 3 d712_l3 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2479 ((A0.setP 0 0).setS 0 2) d714 = true := rfl
private def d712_l2 : List DesubTree := d714 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS1Tbl st_2479 (A0.setP 0 0) 0 T 2 d712_l2 = true := checkDesubChildren_cons_of d714_ok d712_l3_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2479 ((A0.setP 0 0).setS 0 1) d715 = true := rfl
private def d712_l1 : List DesubTree := d715 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS1Tbl st_2479 (A0.setP 0 0) 0 T 1 d712_l1 = true := checkDesubChildren_cons_of d715_ok d712_l2_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2479 ((A0.setP 0 0).setS 0 0) d716 = true := rfl
private def d712_l0 : List DesubTree := d716 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS1Tbl st_2479 (A0.setP 0 0) 0 T 0 d712_l0 = true := checkDesubChildren_cons_of d716_ok d712_l1_ok
private def d712 : DesubTree := BS 0 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2479 (A0.setP 0 0) d712 = true := checkDesubTree_branchS_of rfl d712_l0_ok
private def d711_l0 : List DesubTree := d712 :: d711_tl
private theorem d711_l0_ok : checkDesubChildren certSigmaS1Tbl st_2479 A0 0 F 0 d711_l0 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d711 : DesubTree := BP 0 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2479 A0 d711 = true := checkDesubTree_branchP_of rfl d711_l0_ok
private theorem st_2479_ok : ∃ st mv, certSigmaS1Tbl.get 2479 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2479) (mv := MD d711) rfl (checkSigmaMove_desub_of rfl d711_ok)

private def st_2480 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def d717_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS1Tbl st_2480 A0 0 F 1 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS1Tbl st_2480 (A0.setP 0 0) 0 T 4 d718_tl = true := rfl
private def d719 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2480 ((A0.setP 0 0).setS 0 3) d719 = true := rfl
private def d718_l3 : List DesubTree := d719 :: d718_tl
private theorem d718_l3_ok : checkDesubChildren certSigmaS1Tbl st_2480 (A0.setP 0 0) 0 T 3 d718_l3 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DL 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2480 ((A0.setP 0 0).setS 0 2) d720 = true := rfl
private def d718_l2 : List DesubTree := d720 :: d718_l3
private theorem d718_l2_ok : checkDesubChildren certSigmaS1Tbl st_2480 (A0.setP 0 0) 0 T 2 d718_l2 = true := checkDesubChildren_cons_of d720_ok d718_l3_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2480 ((A0.setP 0 0).setS 0 1) d721 = true := rfl
private def d718_l1 : List DesubTree := d721 :: d718_l2
private theorem d718_l1_ok : checkDesubChildren certSigmaS1Tbl st_2480 (A0.setP 0 0) 0 T 1 d718_l1 = true := checkDesubChildren_cons_of d721_ok d718_l2_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2480 ((A0.setP 0 0).setS 0 0) d722 = true := rfl
private def d718_l0 : List DesubTree := d722 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS1Tbl st_2480 (A0.setP 0 0) 0 T 0 d718_l0 = true := checkDesubChildren_cons_of d722_ok d718_l1_ok
private def d718 : DesubTree := BS 0 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2480 (A0.setP 0 0) d718 = true := checkDesubTree_branchS_of rfl d718_l0_ok
private def d717_l0 : List DesubTree := d718 :: d717_tl
private theorem d717_l0_ok : checkDesubChildren certSigmaS1Tbl st_2480 A0 0 F 0 d717_l0 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d717 : DesubTree := BP 0 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2480 A0 d717 = true := checkDesubTree_branchP_of rfl d717_l0_ok
private theorem st_2480_ok : ∃ st mv, certSigmaS1Tbl.get 2480 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2480) (mv := MD d717) rfl (checkSigmaMove_desub_of rfl d717_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2481 sl7 = true := rfl

private def st_2483 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 7)
private def d723_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d723_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 A0 0 F 1 d723_tl = true := rfl
private def d724_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d724_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 6 d724_tl = true := rfl
private def d725_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 5) 1 F 1 d725_tl = true := rfl
private def d726_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 4 d726_tl = true := rfl
private def d727 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 3) d727 = true := rfl
private def d726_l3 : List DesubTree := d727 :: d726_tl
private theorem d726_l3_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 3 d726_l3 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d728 : DesubTree := (DL 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 2) d728 = true := rfl
private def d726_l2 : List DesubTree := d728 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 2 d726_l2 = true := checkDesubChildren_cons_of d728_ok d726_l3_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 1) d729 = true := rfl
private def d726_l1 : List DesubTree := d729 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 1 d726_l1 = true := checkDesubChildren_cons_of d729_ok d726_l2_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 5).setP 1 0).setS 0 0) d730 = true := rfl
private def d726_l0 : List DesubTree := d730 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) 0 T 0 d726_l0 = true := checkDesubChildren_cons_of d730_ok d726_l1_ok
private def d726 : DesubTree := BS 0 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 5).setP 1 0) d726 = true := checkDesubTree_branchS_of rfl d726_l0_ok
private def d725_l0 : List DesubTree := d726 :: d725_tl
private theorem d725_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 5) 1 F 0 d725_l0 = true := checkDesubChildren_cons_of d726_ok d725_tl_ok
private def d725 : DesubTree := BP 1 d725_l0
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 5) d725 = true := checkDesubTree_branchP_of rfl d725_l0_ok
private def d724_l5 : List DesubTree := d725 :: d724_tl
private theorem d724_l5_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 5 d724_l5 = true := checkDesubChildren_cons_of d725_ok d724_tl_ok
private def d731 : DesubTree := (DG 2 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 4) d731 = true := rfl
private def d724_l4 : List DesubTree := d731 :: d724_l5
private theorem d724_l4_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 4 d724_l4 = true := checkDesubChildren_cons_of d731_ok d724_l5_ok
private def d732_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d732_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 3) 1 F 1 d732_tl = true := rfl
private def d733_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d733_tl_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 4 d733_tl = true := rfl
private def d734 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 3) d734 = true := rfl
private def d733_l3 : List DesubTree := d734 :: d733_tl
private theorem d733_l3_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 3 d733_l3 = true := checkDesubChildren_cons_of d734_ok d733_tl_ok
private def d735 : DesubTree := (DL 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 2) d735 = true := rfl
private def d733_l2 : List DesubTree := d735 :: d733_l3
private theorem d733_l2_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 2 d733_l2 = true := checkDesubChildren_cons_of d735_ok d733_l3_ok
private def d736 : DesubTree := (DL 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 1) d736 = true := rfl
private def d733_l1 : List DesubTree := d736 :: d733_l2
private theorem d733_l1_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 1 d733_l1 = true := checkDesubChildren_cons_of d736_ok d733_l2_ok
private def d737 : DesubTree := (DL 0)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2483 ((((A0.setP 0 0).setS 1 3).setP 1 0).setS 0 0) d737 = true := rfl
private def d733_l0 : List DesubTree := d737 :: d733_l1
private theorem d733_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) 0 T 0 d733_l0 = true := checkDesubChildren_cons_of d737_ok d733_l1_ok
private def d733 : DesubTree := BS 0 d733_l0
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2483 (((A0.setP 0 0).setS 1 3).setP 1 0) d733 = true := checkDesubTree_branchS_of rfl d733_l0_ok
private def d732_l0 : List DesubTree := d733 :: d732_tl
private theorem d732_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 3) 1 F 0 d732_l0 = true := checkDesubChildren_cons_of d733_ok d732_tl_ok
private def d732 : DesubTree := BP 1 d732_l0
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 3) d732 = true := checkDesubTree_branchP_of rfl d732_l0_ok
private def d724_l3 : List DesubTree := d732 :: d724_l4
private theorem d724_l3_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 3 d724_l3 = true := checkDesubChildren_cons_of d732_ok d724_l4_ok
private def d738 : DesubTree := (DG 2 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 2) d738 = true := rfl
private def d724_l2 : List DesubTree := d738 :: d724_l3
private theorem d724_l2_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 2 d724_l2 = true := checkDesubChildren_cons_of d738_ok d724_l3_ok
private def d739 : DesubTree := (DG 2 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 1) d739 = true := rfl
private def d724_l1 : List DesubTree := d739 :: d724_l2
private theorem d724_l1_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 1 d724_l1 = true := checkDesubChildren_cons_of d739_ok d724_l2_ok
private def d740 : DesubTree := (DG 2 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2483 ((A0.setP 0 0).setS 1 0) d740 = true := rfl
private def d724_l0 : List DesubTree := d740 :: d724_l1
private theorem d724_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 (A0.setP 0 0) 1 T 0 d724_l0 = true := checkDesubChildren_cons_of d740_ok d724_l1_ok
private def d724 : DesubTree := BS 1 d724_l0
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2483 (A0.setP 0 0) d724 = true := checkDesubTree_branchS_of rfl d724_l0_ok
private def d723_l0 : List DesubTree := d724 :: d723_tl
private theorem d723_l0_ok : checkDesubChildren certSigmaS1Tbl st_2483 A0 0 F 0 d723_l0 = true := checkDesubChildren_cons_of d724_ok d723_tl_ok
private def d723 : DesubTree := BP 0 d723_l0
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2483 A0 d723 = true := checkDesubTree_branchP_of rfl d723_l0_ok
private theorem st_2483_ok : ∃ st mv, certSigmaS1Tbl.get 2483 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2483) (mv := MD d723) rfl (checkSigmaMove_desub_of rfl d723_ok)

private def st_2484 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d741_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS1Tbl st_2484 A0 0 F 1 d741_tl = true := rfl
private def d742_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d742_tl_ok : checkDesubChildren certSigmaS1Tbl st_2484 (A0.setP 0 0) 0 T 4 d742_tl = true := rfl
private def d743 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2484 ((A0.setP 0 0).setS 0 3) d743 = true := rfl
private def d742_l3 : List DesubTree := d743 :: d742_tl
private theorem d742_l3_ok : checkDesubChildren certSigmaS1Tbl st_2484 (A0.setP 0 0) 0 T 3 d742_l3 = true := checkDesubChildren_cons_of d743_ok d742_tl_ok
private def d744 : DesubTree := (DL 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2484 ((A0.setP 0 0).setS 0 2) d744 = true := rfl
private def d742_l2 : List DesubTree := d744 :: d742_l3
private theorem d742_l2_ok : checkDesubChildren certSigmaS1Tbl st_2484 (A0.setP 0 0) 0 T 2 d742_l2 = true := checkDesubChildren_cons_of d744_ok d742_l3_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2484 ((A0.setP 0 0).setS 0 1) d745 = true := rfl
private def d742_l1 : List DesubTree := d745 :: d742_l2
private theorem d742_l1_ok : checkDesubChildren certSigmaS1Tbl st_2484 (A0.setP 0 0) 0 T 1 d742_l1 = true := checkDesubChildren_cons_of d745_ok d742_l2_ok
private def d746 : DesubTree := (DL 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2484 ((A0.setP 0 0).setS 0 0) d746 = true := rfl
private def d742_l0 : List DesubTree := d746 :: d742_l1
private theorem d742_l0_ok : checkDesubChildren certSigmaS1Tbl st_2484 (A0.setP 0 0) 0 T 0 d742_l0 = true := checkDesubChildren_cons_of d746_ok d742_l1_ok
private def d742 : DesubTree := BS 0 d742_l0
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2484 (A0.setP 0 0) d742 = true := checkDesubTree_branchS_of rfl d742_l0_ok
private def d741_l0 : List DesubTree := d742 :: d741_tl
private theorem d741_l0_ok : checkDesubChildren certSigmaS1Tbl st_2484 A0 0 F 0 d741_l0 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d741 : DesubTree := BP 0 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2484 A0 d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private theorem st_2484_ok : ∃ st mv, certSigmaS1Tbl.get 2484 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2484) (mv := MD d741) rfl (checkSigmaMove_desub_of rfl d741_ok)

private def st_2485 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d747_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS1Tbl st_2485 A0 0 F 1 d747_tl = true := rfl
private def d748_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS1Tbl st_2485 (A0.setP 0 0) 0 T 4 d748_tl = true := rfl
private def d749 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2485 ((A0.setP 0 0).setS 0 3) d749 = true := rfl
private def d748_l3 : List DesubTree := d749 :: d748_tl
private theorem d748_l3_ok : checkDesubChildren certSigmaS1Tbl st_2485 (A0.setP 0 0) 0 T 3 d748_l3 = true := checkDesubChildren_cons_of d749_ok d748_tl_ok
private def d750 : DesubTree := (DL 0)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2485 ((A0.setP 0 0).setS 0 2) d750 = true := rfl
private def d748_l2 : List DesubTree := d750 :: d748_l3
private theorem d748_l2_ok : checkDesubChildren certSigmaS1Tbl st_2485 (A0.setP 0 0) 0 T 2 d748_l2 = true := checkDesubChildren_cons_of d750_ok d748_l3_ok
private def d751 : DesubTree := (DL 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2485 ((A0.setP 0 0).setS 0 1) d751 = true := rfl
private def d748_l1 : List DesubTree := d751 :: d748_l2
private theorem d748_l1_ok : checkDesubChildren certSigmaS1Tbl st_2485 (A0.setP 0 0) 0 T 1 d748_l1 = true := checkDesubChildren_cons_of d751_ok d748_l2_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2485 ((A0.setP 0 0).setS 0 0) d752 = true := rfl
private def d748_l0 : List DesubTree := d752 :: d748_l1
private theorem d748_l0_ok : checkDesubChildren certSigmaS1Tbl st_2485 (A0.setP 0 0) 0 T 0 d748_l0 = true := checkDesubChildren_cons_of d752_ok d748_l1_ok
private def d748 : DesubTree := BS 0 d748_l0
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2485 (A0.setP 0 0) d748 = true := checkDesubTree_branchS_of rfl d748_l0_ok
private def d747_l0 : List DesubTree := d748 :: d747_tl
private theorem d747_l0_ok : checkDesubChildren certSigmaS1Tbl st_2485 A0 0 F 0 d747_l0 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d747 : DesubTree := BP 0 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2485 A0 d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private theorem st_2485_ok : ∃ st mv, certSigmaS1Tbl.get 2485 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2485) (mv := MD d747) rfl (checkSigmaMove_desub_of rfl d747_ok)

private def st_2486 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d753_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d753_tl_ok : checkDesubChildren certSigmaS1Tbl st_2486 A0 0 F 1 d753_tl = true := rfl
private def d754_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS1Tbl st_2486 (A0.setP 0 0) 0 T 4 d754_tl = true := rfl
private def d755 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2486 ((A0.setP 0 0).setS 0 3) d755 = true := rfl
private def d754_l3 : List DesubTree := d755 :: d754_tl
private theorem d754_l3_ok : checkDesubChildren certSigmaS1Tbl st_2486 (A0.setP 0 0) 0 T 3 d754_l3 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d756 : DesubTree := (DL 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2486 ((A0.setP 0 0).setS 0 2) d756 = true := rfl
private def d754_l2 : List DesubTree := d756 :: d754_l3
private theorem d754_l2_ok : checkDesubChildren certSigmaS1Tbl st_2486 (A0.setP 0 0) 0 T 2 d754_l2 = true := checkDesubChildren_cons_of d756_ok d754_l3_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2486 ((A0.setP 0 0).setS 0 1) d757 = true := rfl
private def d754_l1 : List DesubTree := d757 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS1Tbl st_2486 (A0.setP 0 0) 0 T 1 d754_l1 = true := checkDesubChildren_cons_of d757_ok d754_l2_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2486 ((A0.setP 0 0).setS 0 0) d758 = true := rfl
private def d754_l0 : List DesubTree := d758 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS1Tbl st_2486 (A0.setP 0 0) 0 T 0 d754_l0 = true := checkDesubChildren_cons_of d758_ok d754_l1_ok
private def d754 : DesubTree := BS 0 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2486 (A0.setP 0 0) d754 = true := checkDesubTree_branchS_of rfl d754_l0_ok
private def d753_l0 : List DesubTree := d754 :: d753_tl
private theorem d753_l0_ok : checkDesubChildren certSigmaS1Tbl st_2486 A0 0 F 0 d753_l0 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d753 : DesubTree := BP 0 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2486 A0 d753 = true := checkDesubTree_branchP_of rfl d753_l0_ok
private theorem st_2486_ok : ∃ st mv, certSigmaS1Tbl.get 2486 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2486) (mv := MD d753) rfl (checkSigmaMove_desub_of rfl d753_ok)

private def st_2487 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 7)
private def d759_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 6 d759_tl = true := rfl
private def d760_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d760_tl_ok : checkDesubChildren certSigmaS1Tbl st_2487 (A0.setS 0 5) 1 F 1 d760_tl = true := rfl
private def d761_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS1Tbl st_2487 ((A0.setS 0 5).setP 1 0) 1 T 0 d761_tl = true := rfl
private def d761 : DesubTree := BS 1 d761_tl
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2487 ((A0.setS 0 5).setP 1 0) d761 = true := checkDesubTree_branchS_of rfl d761_tl_ok
private def d760_l0 : List DesubTree := d761 :: d760_tl
private theorem d760_l0_ok : checkDesubChildren certSigmaS1Tbl st_2487 (A0.setS 0 5) 1 F 0 d760_l0 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d760 : DesubTree := BP 1 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 5) d760 = true := checkDesubTree_branchP_of rfl d760_l0_ok
private def d759_l5 : List DesubTree := d760 :: d759_tl
private theorem d759_l5_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 5 d759_l5 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 4) d762 = true := rfl
private def d759_l4 : List DesubTree := d762 :: d759_l5
private theorem d759_l4_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 4 d759_l4 = true := checkDesubChildren_cons_of d762_ok d759_l5_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 3) d763 = true := rfl
private def d759_l3 : List DesubTree := d763 :: d759_l4
private theorem d759_l3_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 3 d759_l3 = true := checkDesubChildren_cons_of d763_ok d759_l4_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 2) d764 = true := rfl
private def d759_l2 : List DesubTree := d764 :: d759_l3
private theorem d759_l2_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 2 d759_l2 = true := checkDesubChildren_cons_of d764_ok d759_l3_ok
private def d765 : DesubTree := (DL 0)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 1) d765 = true := rfl
private def d759_l1 : List DesubTree := d765 :: d759_l2
private theorem d759_l1_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 1 d759_l1 = true := checkDesubChildren_cons_of d765_ok d759_l2_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2487 (A0.setS 0 0) d766 = true := rfl
private def d759_l0 : List DesubTree := d766 :: d759_l1
private theorem d759_l0_ok : checkDesubChildren certSigmaS1Tbl st_2487 A0 0 T 0 d759_l0 = true := checkDesubChildren_cons_of d766_ok d759_l1_ok
private def d759 : DesubTree := BS 0 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2487 A0 d759 = true := checkDesubTree_branchS_of rfl d759_l0_ok
private theorem st_2487_ok : ∃ st mv, certSigmaS1Tbl.get 2487 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2487) (mv := MD d759) rfl (checkSigmaMove_desub_of rfl d759_ok)

private def st_2488 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d767_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d767_tl_ok : checkDesubChildren certSigmaS1Tbl st_2488 A0 0 T 0 d767_tl = true := rfl
private def d767 : DesubTree := BS 0 d767_tl
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2488 A0 d767 = true := checkDesubTree_branchS_of rfl d767_tl_ok
private theorem st_2488_ok : ∃ st mv, certSigmaS1Tbl.get 2488 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2488) (mv := MD d767) rfl (checkSigmaMove_desub_of rfl d767_ok)

private def st_2489 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 15)
private def d768_tl : List DesubTree := [(DR 0)]
private theorem d768_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 8 d768_tl = true := rfl
private def d769_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d769_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 7 d769_tl = true := rfl
private def d770_tl : List DesubTree := [(DG 4 1)]
private theorem d770_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 8 d770_tl = true := rfl
private def d771_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d771_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 7 d771_tl = true := rfl
private def d772_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 614 0 3 1 2 [2,0,1,3,5,4,6,8,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]
private theorem d772_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 6) 1 F 0 d772_tl = true := rfl
private def d772 : DesubTree := BP 1 d772_tl
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 6) d772 = true := checkDesubTree_branchP_of rfl d772_tl_ok
private def d771_l6 : List DesubTree := d772 :: d771_tl
private theorem d771_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 6 d771_l6 = true := checkDesubChildren_cons_of d772_ok d771_tl_ok
private def d773 : DesubTree := (DG 1 1)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 5) d773 = true := rfl
private def d771_l5 : List DesubTree := d773 :: d771_l6
private theorem d771_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 5 d771_l5 = true := checkDesubChildren_cons_of d773_ok d771_l6_ok
private def d774 : DesubTree := (DG 1 1)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 4) d774 = true := rfl
private def d771_l4 : List DesubTree := d774 :: d771_l5
private theorem d771_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 4 d771_l4 = true := checkDesubChildren_cons_of d774_ok d771_l5_ok
private def d775 : DesubTree := (DG 1 1)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 3) d775 = true := rfl
private def d771_l3 : List DesubTree := d775 :: d771_l4
private theorem d771_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 3 d771_l3 = true := checkDesubChildren_cons_of d775_ok d771_l4_ok
private def d776 : DesubTree := (DG 1 1)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 2) d776 = true := rfl
private def d771_l2 : List DesubTree := d776 :: d771_l3
private theorem d771_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 2 d771_l2 = true := checkDesubChildren_cons_of d776_ok d771_l3_ok
private def d777 : DesubTree := (DG 1 1)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 1) d777 = true := rfl
private def d771_l1 : List DesubTree := d777 :: d771_l2
private theorem d771_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 1 d771_l1 = true := checkDesubChildren_cons_of d777_ok d771_l2_ok
private def d778 : DesubTree := (DG 1 1)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 0 0) d778 = true := rfl
private def d771_l0 : List DesubTree := d778 :: d771_l1
private theorem d771_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) 0 T 0 d771_l0 = true := checkDesubChildren_cons_of d778_ok d771_l1_ok
private def d771 : DesubTree := BS 0 d771_l0
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 7) d771 = true := checkDesubTree_branchS_of rfl d771_l0_ok
private def d770_l7 : List DesubTree := d771 :: d770_tl
private theorem d770_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 7 d770_l7 = true := checkDesubChildren_cons_of d771_ok d770_tl_ok
private def d779 : DesubTree := (DG 4 1)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 6) d779 = true := rfl
private def d770_l6 : List DesubTree := d779 :: d770_l7
private theorem d770_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 6 d770_l6 = true := checkDesubChildren_cons_of d779_ok d770_l7_ok
private def d780 : DesubTree := (DG 4 1)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 5) d780 = true := rfl
private def d770_l5 : List DesubTree := d780 :: d770_l6
private theorem d770_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 5 d770_l5 = true := checkDesubChildren_cons_of d780_ok d770_l6_ok
private def d781 : DesubTree := (DG 4 1)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 4) d781 = true := rfl
private def d770_l4 : List DesubTree := d781 :: d770_l5
private theorem d770_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 4 d770_l4 = true := checkDesubChildren_cons_of d781_ok d770_l5_ok
private def d782 : DesubTree := (DG 4 1)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 3) d782 = true := rfl
private def d770_l3 : List DesubTree := d782 :: d770_l4
private theorem d770_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 3 d770_l3 = true := checkDesubChildren_cons_of d782_ok d770_l4_ok
private def d783 : DesubTree := (DG 4 1)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 2) d783 = true := rfl
private def d770_l2 : List DesubTree := d783 :: d770_l3
private theorem d770_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 2 d770_l2 = true := checkDesubChildren_cons_of d783_ok d770_l3_ok
private def d784 : DesubTree := (DG 4 1)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 1) d784 = true := rfl
private def d770_l1 : List DesubTree := d784 :: d770_l2
private theorem d770_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 1 d770_l1 = true := checkDesubChildren_cons_of d784_ok d770_l2_ok
private def d785 : DesubTree := (DG 4 1)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 7).setS 1 6).setP 2 0) d785 = true := rfl
private def d770_l0 : List DesubTree := d785 :: d770_l1
private theorem d770_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) 2 F 0 d770_l0 = true := checkDesubChildren_cons_of d785_ok d770_l1_ok
private def d770 : DesubTree := BP 2 d770_l0
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 6) d770 = true := checkDesubTree_branchP_of rfl d770_l0_ok
private def d769_l6 : List DesubTree := d770 :: d769_tl
private theorem d769_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 6 d769_l6 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d786 : DesubTree := (DG 0 0)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 5) d786 = true := rfl
private def d769_l5 : List DesubTree := d786 :: d769_l6
private theorem d769_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 5 d769_l5 = true := checkDesubChildren_cons_of d786_ok d769_l6_ok
private def d787 : DesubTree := (DG 0 0)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 4) d787 = true := rfl
private def d769_l4 : List DesubTree := d787 :: d769_l5
private theorem d769_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 4 d769_l4 = true := checkDesubChildren_cons_of d787_ok d769_l5_ok
private def d788 : DesubTree := (DG 0 0)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 3) d788 = true := rfl
private def d769_l3 : List DesubTree := d788 :: d769_l4
private theorem d769_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 3 d769_l3 = true := checkDesubChildren_cons_of d788_ok d769_l4_ok
private def d789 : DesubTree := (DG 0 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 2) d789 = true := rfl
private def d769_l2 : List DesubTree := d789 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 2 d769_l2 = true := checkDesubChildren_cons_of d789_ok d769_l3_ok
private def d790 : DesubTree := (DG 0 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 1) d790 = true := rfl
private def d769_l1 : List DesubTree := d790 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 1 d769_l1 = true := checkDesubChildren_cons_of d790_ok d769_l2_ok
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 7).setS 1 0) d791 = true := rfl
private def d769_l0 : List DesubTree := d791 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 7) 1 T 0 d769_l0 = true := checkDesubChildren_cons_of d791_ok d769_l1_ok
private def d769 : DesubTree := BS 1 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 7) d769 = true := checkDesubTree_branchS_of rfl d769_l0_ok
private def d768_l7 : List DesubTree := d769 :: d768_tl
private theorem d768_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 7 d768_l7 = true := checkDesubChildren_cons_of d769_ok d768_tl_ok
private def d792_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 6) 1 T 3 d792_tl = true := rfl
private def d793_tl : List DesubTree := [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]
private theorem d793_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) 2 F 4 d793_tl = true := rfl
private def d794 : DesubTree := (DG 4 1)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 6).setS 1 2).setP 2 3) d794 = true := rfl
private def d793_l3 : List DesubTree := d794 :: d793_tl
private theorem d793_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) 2 F 3 d793_l3 = true := checkDesubChildren_cons_of d794_ok d793_tl_ok
private def d795 : DesubTree := (DG 4 1)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 6).setS 1 2).setP 2 2) d795 = true := rfl
private def d793_l2 : List DesubTree := d795 :: d793_l3
private theorem d793_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) 2 F 2 d793_l2 = true := checkDesubChildren_cons_of d795_ok d793_l3_ok
private def d796 : DesubTree := (DG 4 1)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 6).setS 1 2).setP 2 1) d796 = true := rfl
private def d793_l1 : List DesubTree := d796 :: d793_l2
private theorem d793_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) 2 F 1 d793_l1 = true := checkDesubChildren_cons_of d796_ok d793_l2_ok
private def d797 : DesubTree := (DG 4 1)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 6).setS 1 2).setP 2 0) d797 = true := rfl
private def d793_l0 : List DesubTree := d797 :: d793_l1
private theorem d793_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) 2 F 0 d793_l0 = true := checkDesubChildren_cons_of d797_ok d793_l1_ok
private def d793 : DesubTree := BP 2 d793_l0
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 2) d793 = true := checkDesubTree_branchP_of rfl d793_l0_ok
private def d792_l2 : List DesubTree := d793 :: d792_tl
private theorem d792_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 6) 1 T 2 d792_l2 = true := checkDesubChildren_cons_of d793_ok d792_tl_ok
private def d798 : DesubTree := (DG 0 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 1) d798 = true := rfl
private def d792_l1 : List DesubTree := d798 :: d792_l2
private theorem d792_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 6) 1 T 1 d792_l1 = true := checkDesubChildren_cons_of d798_ok d792_l2_ok
private def d799 : DesubTree := (DG 0 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 6).setS 1 0) d799 = true := rfl
private def d792_l0 : List DesubTree := d799 :: d792_l1
private theorem d792_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 6) 1 T 0 d792_l0 = true := checkDesubChildren_cons_of d799_ok d792_l1_ok
private def d792 : DesubTree := BS 1 d792_l0
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 6) d792 = true := checkDesubTree_branchS_of rfl d792_l0_ok
private def d768_l6 : List DesubTree := d792 :: d768_l7
private theorem d768_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 6 d768_l6 = true := checkDesubChildren_cons_of d792_ok d768_l7_ok
private def d800 : DesubTree := (DR 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 5) d800 = true := rfl
private def d768_l5 : List DesubTree := d800 :: d768_l6
private theorem d768_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 5 d768_l5 = true := checkDesubChildren_cons_of d800_ok d768_l6_ok
private def d801 : DesubTree := (DR 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 4) d801 = true := rfl
private def d768_l4 : List DesubTree := d801 :: d768_l5
private theorem d768_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 4 d768_l4 = true := checkDesubChildren_cons_of d801_ok d768_l5_ok
private def d802_tl : List DesubTree := [(DG 0 0)]
private theorem d802_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 10 d802_tl = true := rfl
private def d803_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d803_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) 2 F 4 d803_tl = true := rfl
private def d804 : DesubTree := (BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 1)])
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 3).setS 1 9).setP 2 3) d804 = true := rfl
private def d803_l3 : List DesubTree := d804 :: d803_tl
private theorem d803_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) 2 F 3 d803_l3 = true := checkDesubChildren_cons_of d804_ok d803_tl_ok
private def d805 : DesubTree := (DG 4 1)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 3).setS 1 9).setP 2 2) d805 = true := rfl
private def d803_l2 : List DesubTree := d805 :: d803_l3
private theorem d803_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) 2 F 2 d803_l2 = true := checkDesubChildren_cons_of d805_ok d803_l3_ok
private def d806 : DesubTree := (DG 4 1)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 3).setS 1 9).setP 2 1) d806 = true := rfl
private def d803_l1 : List DesubTree := d806 :: d803_l2
private theorem d803_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) 2 F 1 d803_l1 = true := checkDesubChildren_cons_of d806_ok d803_l2_ok
private def d807 : DesubTree := (DG 4 1)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 3).setS 1 9).setP 2 0) d807 = true := rfl
private def d803_l0 : List DesubTree := d807 :: d803_l1
private theorem d803_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) 2 F 0 d803_l0 = true := checkDesubChildren_cons_of d807_ok d803_l1_ok
private def d803 : DesubTree := BP 2 d803_l0
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 9) d803 = true := checkDesubTree_branchP_of rfl d803_l0_ok
private def d802_l9 : List DesubTree := d803 :: d802_tl
private theorem d802_l9_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 9 d802_l9 = true := checkDesubChildren_cons_of d803_ok d802_tl_ok
private def d808 : DesubTree := (DG 0 0)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 8) d808 = true := rfl
private def d802_l8 : List DesubTree := d808 :: d802_l9
private theorem d802_l8_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 8 d802_l8 = true := checkDesubChildren_cons_of d808_ok d802_l9_ok
private def d809 : DesubTree := (DG 0 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 7) d809 = true := rfl
private def d802_l7 : List DesubTree := d809 :: d802_l8
private theorem d802_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 7 d802_l7 = true := checkDesubChildren_cons_of d809_ok d802_l8_ok
private def d810 : DesubTree := (DG 0 0)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 6) d810 = true := rfl
private def d802_l6 : List DesubTree := d810 :: d802_l7
private theorem d802_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 6 d802_l6 = true := checkDesubChildren_cons_of d810_ok d802_l7_ok
private def d811 : DesubTree := (DG 0 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 5) d811 = true := rfl
private def d802_l5 : List DesubTree := d811 :: d802_l6
private theorem d802_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 5 d802_l5 = true := checkDesubChildren_cons_of d811_ok d802_l6_ok
private def d812 : DesubTree := (DG 0 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 4) d812 = true := rfl
private def d802_l4 : List DesubTree := d812 :: d802_l5
private theorem d802_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 4 d802_l4 = true := checkDesubChildren_cons_of d812_ok d802_l5_ok
private def d813 : DesubTree := (DG 0 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 3) d813 = true := rfl
private def d802_l3 : List DesubTree := d813 :: d802_l4
private theorem d802_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 3 d802_l3 = true := checkDesubChildren_cons_of d813_ok d802_l4_ok
private def d814 : DesubTree := (DG 0 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 2) d814 = true := rfl
private def d802_l2 : List DesubTree := d814 :: d802_l3
private theorem d802_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 2 d802_l2 = true := checkDesubChildren_cons_of d814_ok d802_l3_ok
private def d815 : DesubTree := (DG 0 0)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 1) d815 = true := rfl
private def d802_l1 : List DesubTree := d815 :: d802_l2
private theorem d802_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 1 d802_l1 = true := checkDesubChildren_cons_of d815_ok d802_l2_ok
private def d816 : DesubTree := (DG 0 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 3).setS 1 0) d816 = true := rfl
private def d802_l0 : List DesubTree := d816 :: d802_l1
private theorem d802_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 3) 1 T 0 d802_l0 = true := checkDesubChildren_cons_of d816_ok d802_l1_ok
private def d802 : DesubTree := BS 1 d802_l0
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 3) d802 = true := checkDesubTree_branchS_of rfl d802_l0_ok
private def d768_l3 : List DesubTree := d802 :: d768_l4
private theorem d768_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 3 d768_l3 = true := checkDesubChildren_cons_of d802_ok d768_l4_ok
private def d817 : DesubTree := (DR 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 2) d817 = true := rfl
private def d768_l2 : List DesubTree := d817 :: d768_l3
private theorem d768_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 2 d768_l2 = true := checkDesubChildren_cons_of d817_ok d768_l3_ok
private def d818_tl : List DesubTree := []
private theorem d818_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 11 d818_tl = true := rfl
private def d819_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 10) 2 F 2 d819_tl = true := rfl
private def d820_tl : List DesubTree := [(DG 1 1),(BP 1 [(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d820_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d820_tl = true := rfl
private def d821 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d821 = true := rfl
private def d820_l8 : List DesubTree := d821 :: d820_tl
private theorem d820_l8_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d820_l8 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DG 1 1)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d822 = true := rfl
private def d820_l7 : List DesubTree := d822 :: d820_l8
private theorem d820_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d820_l7 = true := checkDesubChildren_cons_of d822_ok d820_l8_ok
private def d823 : DesubTree := (DG 1 1)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d823 = true := rfl
private def d820_l6 : List DesubTree := d823 :: d820_l7
private theorem d820_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d820_l6 = true := checkDesubChildren_cons_of d823_ok d820_l7_ok
private def d824 : DesubTree := (DG 1 1)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d824 = true := rfl
private def d820_l5 : List DesubTree := d824 :: d820_l6
private theorem d820_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d820_l5 = true := checkDesubChildren_cons_of d824_ok d820_l6_ok
private def d825 : DesubTree := (DG 1 1)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d825 = true := rfl
private def d820_l4 : List DesubTree := d825 :: d820_l5
private theorem d820_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d820_l4 = true := checkDesubChildren_cons_of d825_ok d820_l5_ok
private def d826 : DesubTree := (DG 1 1)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d826 = true := rfl
private def d820_l3 : List DesubTree := d826 :: d820_l4
private theorem d820_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d820_l3 = true := checkDesubChildren_cons_of d826_ok d820_l4_ok
private def d827 : DesubTree := (DG 1 1)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d827 = true := rfl
private def d820_l2 : List DesubTree := d827 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d820_l2 = true := checkDesubChildren_cons_of d827_ok d820_l3_ok
private def d828 : DesubTree := (DG 1 1)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d828 = true := rfl
private def d820_l1 : List DesubTree := d828 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d820_l1 = true := checkDesubChildren_cons_of d828_ok d820_l2_ok
private def d829 : DesubTree := (DG 1 1)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d829 = true := rfl
private def d820_l0 : List DesubTree := d829 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d820_l0 = true := checkDesubChildren_cons_of d829_ok d820_l1_ok
private def d820 : DesubTree := BS 0 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 1) d820 = true := checkDesubTree_branchS_of rfl d820_l0_ok
private def d819_l1 : List DesubTree := d820 :: d819_tl
private theorem d819_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 10) 2 F 1 d819_l1 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d830 : DesubTree := (DG 4 1)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 10).setP 2 0) d830 = true := rfl
private def d819_l0 : List DesubTree := d830 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 10) 2 F 0 d819_l0 = true := checkDesubChildren_cons_of d830_ok d819_l1_ok
private def d819 : DesubTree := BP 2 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 10) d819 = true := checkDesubTree_branchP_of rfl d819_l0_ok
private def d818_l10 : List DesubTree := d819 :: d818_tl
private theorem d818_l10_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 10 d818_l10 = true := checkDesubChildren_cons_of d819_ok d818_tl_ok
private def d831 : DesubTree := (DG 0 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 9) d831 = true := rfl
private def d818_l9 : List DesubTree := d831 :: d818_l10
private theorem d818_l9_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 9 d818_l9 = true := checkDesubChildren_cons_of d831_ok d818_l10_ok
private def d832_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d832_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 8) 2 F 2 d832_tl = true := rfl
private def d833_tl : List DesubTree := [(DG 1 1),(BP 1 [(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d833_tl = true := rfl
private def d834 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d834 = true := rfl
private def d833_l8 : List DesubTree := d834 :: d833_tl
private theorem d833_l8_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d833_l8 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DG 1 1)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d835 = true := rfl
private def d833_l7 : List DesubTree := d835 :: d833_l8
private theorem d833_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d833_l7 = true := checkDesubChildren_cons_of d835_ok d833_l8_ok
private def d836 : DesubTree := (DG 1 1)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d836 = true := rfl
private def d833_l6 : List DesubTree := d836 :: d833_l7
private theorem d833_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d833_l6 = true := checkDesubChildren_cons_of d836_ok d833_l7_ok
private def d837 : DesubTree := (DG 1 1)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d837 = true := rfl
private def d833_l5 : List DesubTree := d837 :: d833_l6
private theorem d833_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d833_l5 = true := checkDesubChildren_cons_of d837_ok d833_l6_ok
private def d838 : DesubTree := (DG 1 1)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d838 = true := rfl
private def d833_l4 : List DesubTree := d838 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d833_l4 = true := checkDesubChildren_cons_of d838_ok d833_l5_ok
private def d839 : DesubTree := (DG 1 1)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d839 = true := rfl
private def d833_l3 : List DesubTree := d839 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d833_l3 = true := checkDesubChildren_cons_of d839_ok d833_l4_ok
private def d840 : DesubTree := (DG 1 1)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d840 = true := rfl
private def d833_l2 : List DesubTree := d840 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d833_l2 = true := checkDesubChildren_cons_of d840_ok d833_l3_ok
private def d841 : DesubTree := (DG 1 1)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d841 = true := rfl
private def d833_l1 : List DesubTree := d841 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d833_l1 = true := checkDesubChildren_cons_of d841_ok d833_l2_ok
private def d842 : DesubTree := (DG 1 1)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d842 = true := rfl
private def d833_l0 : List DesubTree := d842 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d833_l0 = true := checkDesubChildren_cons_of d842_ok d833_l1_ok
private def d833 : DesubTree := BS 0 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 1) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d832_l1 : List DesubTree := d833 :: d832_tl
private theorem d832_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 8) 2 F 1 d832_l1 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d843 : DesubTree := (DG 4 1)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 1).setS 1 8).setP 2 0) d843 = true := rfl
private def d832_l0 : List DesubTree := d843 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 8) 2 F 0 d832_l0 = true := checkDesubChildren_cons_of d843_ok d832_l1_ok
private def d832 : DesubTree := BP 2 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 8) d832 = true := checkDesubTree_branchP_of rfl d832_l0_ok
private def d818_l8 : List DesubTree := d832 :: d818_l9
private theorem d818_l8_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 8 d818_l8 = true := checkDesubChildren_cons_of d832_ok d818_l9_ok
private def d844 : DesubTree := (DG 0 0)
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 7) d844 = true := rfl
private def d818_l7 : List DesubTree := d844 :: d818_l8
private theorem d818_l7_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 7 d818_l7 = true := checkDesubChildren_cons_of d844_ok d818_l8_ok
private def d845 : DesubTree := (DG 0 0)
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 6) d845 = true := rfl
private def d818_l6 : List DesubTree := d845 :: d818_l7
private theorem d818_l6_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 6 d818_l6 = true := checkDesubChildren_cons_of d845_ok d818_l7_ok
private def d846 : DesubTree := (DG 0 0)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 5) d846 = true := rfl
private def d818_l5 : List DesubTree := d846 :: d818_l6
private theorem d818_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 5 d818_l5 = true := checkDesubChildren_cons_of d846_ok d818_l6_ok
private def d847 : DesubTree := (DG 0 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 4) d847 = true := rfl
private def d818_l4 : List DesubTree := d847 :: d818_l5
private theorem d818_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 4 d818_l4 = true := checkDesubChildren_cons_of d847_ok d818_l5_ok
private def d848 : DesubTree := (DG 0 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 3) d848 = true := rfl
private def d818_l3 : List DesubTree := d848 :: d818_l4
private theorem d818_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 3 d818_l3 = true := checkDesubChildren_cons_of d848_ok d818_l4_ok
private def d849 : DesubTree := (DG 0 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 2) d849 = true := rfl
private def d818_l2 : List DesubTree := d849 :: d818_l3
private theorem d818_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 2 d818_l2 = true := checkDesubChildren_cons_of d849_ok d818_l3_ok
private def d850 : DesubTree := (DG 0 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 1) d850 = true := rfl
private def d818_l1 : List DesubTree := d850 :: d818_l2
private theorem d818_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 1 d818_l1 = true := checkDesubChildren_cons_of d850_ok d818_l2_ok
private def d851 : DesubTree := (DG 0 0)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 1).setS 1 0) d851 = true := rfl
private def d818_l0 : List DesubTree := d851 :: d818_l1
private theorem d818_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 1) 1 T 0 d818_l0 = true := checkDesubChildren_cons_of d851_ok d818_l1_ok
private def d818 : DesubTree := BS 1 d818_l0
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 1) d818 = true := checkDesubTree_branchS_of rfl d818_l0_ok
private def d768_l1 : List DesubTree := d818 :: d768_l2
private theorem d768_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 1 d768_l1 = true := checkDesubChildren_cons_of d818_ok d768_l2_ok
private def d852_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d852_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 6 d852_tl = true := rfl
private def d853_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d853_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 5) 2 F 1 d853_tl = true := rfl
private def d854_tl : List DesubTree := [(DG 1 1),(BP 1 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d854_tl = true := rfl
private def d855 : DesubTree := (BP 1 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d855 = true := rfl
private def d854_l3 : List DesubTree := d855 :: d854_tl
private theorem d854_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d854_l3 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d856 : DesubTree := (DG 1 1)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d856 = true := rfl
private def d854_l2 : List DesubTree := d856 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d854_l2 = true := checkDesubChildren_cons_of d856_ok d854_l3_ok
private def d857 : DesubTree := (DG 1 1)
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d857 = true := rfl
private def d854_l1 : List DesubTree := d857 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d854_l1 = true := checkDesubChildren_cons_of d857_ok d854_l2_ok
private def d858 : DesubTree := (DG 1 1)
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d858 = true := rfl
private def d854_l0 : List DesubTree := d858 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d854_l0 = true := checkDesubChildren_cons_of d858_ok d854_l1_ok
private def d854 : DesubTree := BS 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 5).setP 2 0) d854 = true := checkDesubTree_branchS_of rfl d854_l0_ok
private def d853_l0 : List DesubTree := d854 :: d853_tl
private theorem d853_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 5) 2 F 0 d853_l0 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d853 : DesubTree := BP 2 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 5) d853 = true := checkDesubTree_branchP_of rfl d853_l0_ok
private def d852_l5 : List DesubTree := d853 :: d852_tl
private theorem d852_l5_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 5 d852_l5 = true := checkDesubChildren_cons_of d853_ok d852_tl_ok
private def d859 : DesubTree := (DG 0 0)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 4) d859 = true := rfl
private def d852_l4 : List DesubTree := d859 :: d852_l5
private theorem d852_l4_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 4 d852_l4 = true := checkDesubChildren_cons_of d859_ok d852_l5_ok
private def d860_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d860_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 3) 2 F 1 d860_tl = true := rfl
private def d861_tl : List DesubTree := [(DG 1 1),(BP 1 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d861_tl = true := rfl
private def d862 : DesubTree := (BP 1 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d862 = true := rfl
private def d861_l3 : List DesubTree := d862 :: d861_tl
private theorem d861_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d861_l3 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d863 : DesubTree := (DG 1 1)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d863 = true := rfl
private def d861_l2 : List DesubTree := d863 :: d861_l3
private theorem d861_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d861_l2 = true := checkDesubChildren_cons_of d863_ok d861_l3_ok
private def d864 : DesubTree := (DG 1 1)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d864 = true := rfl
private def d861_l1 : List DesubTree := d864 :: d861_l2
private theorem d861_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d861_l1 = true := checkDesubChildren_cons_of d864_ok d861_l2_ok
private def d865 : DesubTree := (DG 1 1)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_2489 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d865 = true := rfl
private def d861_l0 : List DesubTree := d865 :: d861_l1
private theorem d861_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d861_l0 = true := checkDesubChildren_cons_of d865_ok d861_l1_ok
private def d861 : DesubTree := BS 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_2489 (((A0.setP 0 0).setS 1 3).setP 2 0) d861 = true := checkDesubTree_branchS_of rfl d861_l0_ok
private def d860_l0 : List DesubTree := d861 :: d860_tl
private theorem d860_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 3) 2 F 0 d860_l0 = true := checkDesubChildren_cons_of d861_ok d860_tl_ok
private def d860 : DesubTree := BP 2 d860_l0
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 3) d860 = true := checkDesubTree_branchP_of rfl d860_l0_ok
private def d852_l3 : List DesubTree := d860 :: d852_l4
private theorem d852_l3_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 3 d852_l3 = true := checkDesubChildren_cons_of d860_ok d852_l4_ok
private def d866 : DesubTree := (DG 0 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 2) d866 = true := rfl
private def d852_l2 : List DesubTree := d866 :: d852_l3
private theorem d852_l2_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 2 d852_l2 = true := checkDesubChildren_cons_of d866_ok d852_l3_ok
private def d867 : DesubTree := (DG 0 0)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 1) d867 = true := rfl
private def d852_l1 : List DesubTree := d867 :: d852_l2
private theorem d852_l1_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 1 d852_l1 = true := checkDesubChildren_cons_of d867_ok d852_l2_ok
private def d868 : DesubTree := (DG 0 0)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_2489 ((A0.setP 0 0).setS 1 0) d868 = true := rfl
private def d852_l0 : List DesubTree := d868 :: d852_l1
private theorem d852_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 (A0.setP 0 0) 1 T 0 d852_l0 = true := checkDesubChildren_cons_of d868_ok d852_l1_ok
private def d852 : DesubTree := BS 1 d852_l0
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_2489 (A0.setP 0 0) d852 = true := checkDesubTree_branchS_of rfl d852_l0_ok
private def d768_l0 : List DesubTree := d852 :: d768_l1
private theorem d768_l0_ok : checkDesubChildren certSigmaS1Tbl st_2489 A0 0 F 0 d768_l0 = true := checkDesubChildren_cons_of d852_ok d768_l1_ok
private def d768 : DesubTree := BP 0 d768_l0
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2489 A0 d768 = true := checkDesubTree_branchP_of rfl d768_l0_ok
private theorem st_2489_ok : ∃ st mv, certSigmaS1Tbl.get 2489 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2489) (mv := MD d768) rfl (checkSigmaMove_desub_of rfl d768_ok)

private def st_2490 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 7)
private def d869_tl : List DesubTree := [(DR 0)]
private theorem d869_tl_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 8 d869_tl = true := rfl
private def d870_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 7 d870_tl = true := rfl
private def d871_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 632 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d871_tl_ok : checkDesubChildren certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 6) 2 F 0 d871_tl = true := rfl
private def d871 : DesubTree := BP 2 d871_tl
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 6) d871 = true := checkDesubTree_branchP_of rfl d871_tl_ok
private def d870_l6 : List DesubTree := d871 :: d870_tl
private theorem d870_l6_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 6 d870_l6 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d872 : DesubTree := (DG 1 0)
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 5) d872 = true := rfl
private def d870_l5 : List DesubTree := d872 :: d870_l6
private theorem d870_l5_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 5 d870_l5 = true := checkDesubChildren_cons_of d872_ok d870_l6_ok
private def d873 : DesubTree := (DG 1 0)
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 4) d873 = true := rfl
private def d870_l4 : List DesubTree := d873 :: d870_l5
private theorem d870_l4_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 4 d870_l4 = true := checkDesubChildren_cons_of d873_ok d870_l5_ok
private def d874 : DesubTree := (DG 1 0)
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 3) d874 = true := rfl
private def d870_l3 : List DesubTree := d874 :: d870_l4
private theorem d870_l3_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 3 d870_l3 = true := checkDesubChildren_cons_of d874_ok d870_l4_ok
private def d875 : DesubTree := (DG 1 0)
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 2) d875 = true := rfl
private def d870_l2 : List DesubTree := d875 :: d870_l3
private theorem d870_l2_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 2 d870_l2 = true := checkDesubChildren_cons_of d875_ok d870_l3_ok
private def d876 : DesubTree := (DG 1 0)
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 1) d876 = true := rfl
private def d870_l1 : List DesubTree := d876 :: d870_l2
private theorem d870_l1_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 1 d870_l1 = true := checkDesubChildren_cons_of d876_ok d870_l2_ok
private def d877 : DesubTree := (DG 1 0)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 7).setS 1 0) d877 = true := rfl
private def d870_l0 : List DesubTree := d877 :: d870_l1
private theorem d870_l0_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 7) 1 T 0 d870_l0 = true := checkDesubChildren_cons_of d877_ok d870_l1_ok
private def d870 : DesubTree := BS 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 7) d870 = true := checkDesubTree_branchS_of rfl d870_l0_ok
private def d869_l7 : List DesubTree := d870 :: d869_tl
private theorem d869_l7_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 7 d869_l7 = true := checkDesubChildren_cons_of d870_ok d869_tl_ok
private def d878 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 6) d878 = true := rfl
private def d869_l6 : List DesubTree := d878 :: d869_l7
private theorem d869_l6_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 6 d869_l6 = true := checkDesubChildren_cons_of d878_ok d869_l7_ok
private def d879 : DesubTree := (DR 0)
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 5) d879 = true := rfl
private def d869_l5 : List DesubTree := d879 :: d869_l6
private theorem d869_l5_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 5 d869_l5 = true := checkDesubChildren_cons_of d879_ok d869_l6_ok
private def d880 : DesubTree := (DR 0)
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 4) d880 = true := rfl
private def d869_l4 : List DesubTree := d880 :: d869_l5
private theorem d869_l4_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 4 d869_l4 = true := checkDesubChildren_cons_of d880_ok d869_l5_ok
private def d881 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 3) d881 = true := rfl
private def d869_l3 : List DesubTree := d881 :: d869_l4
private theorem d869_l3_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 3 d869_l3 = true := checkDesubChildren_cons_of d881_ok d869_l4_ok
private def d882 : DesubTree := (DR 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 2) d882 = true := rfl
private def d869_l2 : List DesubTree := d882 :: d869_l3
private theorem d869_l2_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 2 d869_l2 = true := checkDesubChildren_cons_of d882_ok d869_l3_ok
private def d883_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d883_tl_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 6 d883_tl = true := rfl
private def d884 : DesubTree := (DG 1 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 5) d884 = true := rfl
private def d883_l5 : List DesubTree := d884 :: d883_tl
private theorem d883_l5_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 5 d883_l5 = true := checkDesubChildren_cons_of d884_ok d883_tl_ok
private def d885 : DesubTree := (DG 1 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 4) d885 = true := rfl
private def d883_l4 : List DesubTree := d885 :: d883_l5
private theorem d883_l4_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 4 d883_l4 = true := checkDesubChildren_cons_of d885_ok d883_l5_ok
private def d886 : DesubTree := (DG 1 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 3) d886 = true := rfl
private def d883_l3 : List DesubTree := d886 :: d883_l4
private theorem d883_l3_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 3 d883_l3 = true := checkDesubChildren_cons_of d886_ok d883_l4_ok
private def d887 : DesubTree := (DG 1 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 2) d887 = true := rfl
private def d883_l2 : List DesubTree := d887 :: d883_l3
private theorem d883_l2_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 2 d883_l2 = true := checkDesubChildren_cons_of d887_ok d883_l3_ok
private def d888 : DesubTree := (DG 1 0)
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 1) d888 = true := rfl
private def d883_l1 : List DesubTree := d888 :: d883_l2
private theorem d883_l1_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 1 d883_l1 = true := checkDesubChildren_cons_of d888_ok d883_l2_ok
private def d889 : DesubTree := (DG 1 0)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 1).setS 1 0) d889 = true := rfl
private def d883_l0 : List DesubTree := d889 :: d883_l1
private theorem d883_l0_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 1) 1 T 0 d883_l0 = true := checkDesubChildren_cons_of d889_ok d883_l1_ok
private def d883 : DesubTree := BS 1 d883_l0
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 1) d883 = true := checkDesubTree_branchS_of rfl d883_l0_ok
private def d869_l1 : List DesubTree := d883 :: d869_l2
private theorem d869_l1_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 1 d869_l1 = true := checkDesubChildren_cons_of d883_ok d869_l2_ok
private def d890_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d890_tl_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 0) 1 T 4 d890_tl = true := rfl
private def d891 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 0).setS 1 3) d891 = true := rfl
private def d890_l3 : List DesubTree := d891 :: d890_tl
private theorem d890_l3_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 0) 1 T 3 d890_l3 = true := checkDesubChildren_cons_of d891_ok d890_tl_ok
private def d892 : DesubTree := (DG 1 0)
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 0).setS 1 2) d892 = true := rfl
private def d890_l2 : List DesubTree := d892 :: d890_l3
private theorem d890_l2_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 0) 1 T 2 d890_l2 = true := checkDesubChildren_cons_of d892_ok d890_l3_ok
private def d893 : DesubTree := (DG 1 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 0).setS 1 1) d893 = true := rfl
private def d890_l1 : List DesubTree := d893 :: d890_l2
private theorem d890_l1_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 0) 1 T 1 d890_l1 = true := checkDesubChildren_cons_of d893_ok d890_l2_ok
private def d894 : DesubTree := (DG 1 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_2490 ((A0.setP 0 0).setS 1 0) d894 = true := rfl
private def d890_l0 : List DesubTree := d894 :: d890_l1
private theorem d890_l0_ok : checkDesubChildren certSigmaS1Tbl st_2490 (A0.setP 0 0) 1 T 0 d890_l0 = true := checkDesubChildren_cons_of d894_ok d890_l1_ok
private def d890 : DesubTree := BS 1 d890_l0
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_2490 (A0.setP 0 0) d890 = true := checkDesubTree_branchS_of rfl d890_l0_ok
private def d869_l0 : List DesubTree := d890 :: d869_l1
private theorem d869_l0_ok : checkDesubChildren certSigmaS1Tbl st_2490 A0 0 F 0 d869_l0 = true := checkDesubChildren_cons_of d890_ok d869_l1_ok
private def d869 : DesubTree := BP 0 d869_l0
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_2490 A0 d869 = true := checkDesubTree_branchP_of rfl d869_l0_ok
private theorem st_2490_ok : ∃ st mv, certSigmaS1Tbl.get 2490 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2490) (mv := MD d869) rfl (checkSigmaMove_desub_of rfl d869_ok)

private def st_2491 : SState := (SS [(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d895_tl : List DesubTree := [(DR 0)]
private theorem d895_tl_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 8 d895_tl = true := rfl
private def d896_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d896_tl_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 7 d896_tl = true := rfl
private def d897_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2719 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 6) 2 F 0 d897_tl = true := rfl
private def d897 : DesubTree := BP 2 d897_tl
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 6) d897 = true := checkDesubTree_branchP_of rfl d897_tl_ok
private def d896_l6 : List DesubTree := d897 :: d896_tl
private theorem d896_l6_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 6 d896_l6 = true := checkDesubChildren_cons_of d897_ok d896_tl_ok
private def d898 : DesubTree := (DG 1 0)
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 5) d898 = true := rfl
private def d896_l5 : List DesubTree := d898 :: d896_l6
private theorem d896_l5_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 5 d896_l5 = true := checkDesubChildren_cons_of d898_ok d896_l6_ok
private def d899 : DesubTree := (DG 1 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 4) d899 = true := rfl
private def d896_l4 : List DesubTree := d899 :: d896_l5
private theorem d896_l4_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 4 d896_l4 = true := checkDesubChildren_cons_of d899_ok d896_l5_ok
private def d900 : DesubTree := (DG 1 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 3) d900 = true := rfl
private def d896_l3 : List DesubTree := d900 :: d896_l4
private theorem d896_l3_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 3 d896_l3 = true := checkDesubChildren_cons_of d900_ok d896_l4_ok
private def d901 : DesubTree := (DG 1 0)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 2) d901 = true := rfl
private def d896_l2 : List DesubTree := d901 :: d896_l3
private theorem d896_l2_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 2 d896_l2 = true := checkDesubChildren_cons_of d901_ok d896_l3_ok
private def d902 : DesubTree := (DG 1 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 1) d902 = true := rfl
private def d896_l1 : List DesubTree := d902 :: d896_l2
private theorem d896_l1_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 1 d896_l1 = true := checkDesubChildren_cons_of d902_ok d896_l2_ok
private def d903 : DesubTree := (DG 1 0)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 7).setS 1 0) d903 = true := rfl
private def d896_l0 : List DesubTree := d903 :: d896_l1
private theorem d896_l0_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 7) 1 T 0 d896_l0 = true := checkDesubChildren_cons_of d903_ok d896_l1_ok
private def d896 : DesubTree := BS 1 d896_l0
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 7) d896 = true := checkDesubTree_branchS_of rfl d896_l0_ok
private def d895_l7 : List DesubTree := d896 :: d895_tl
private theorem d895_l7_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 7 d895_l7 = true := checkDesubChildren_cons_of d896_ok d895_tl_ok
private def d904 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 6) d904 = true := rfl
private def d895_l6 : List DesubTree := d904 :: d895_l7
private theorem d895_l6_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 6 d895_l6 = true := checkDesubChildren_cons_of d904_ok d895_l7_ok
private def d905 : DesubTree := (DR 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 5) d905 = true := rfl
private def d895_l5 : List DesubTree := d905 :: d895_l6
private theorem d895_l5_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 5 d895_l5 = true := checkDesubChildren_cons_of d905_ok d895_l6_ok
private def d906 : DesubTree := (DR 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 4) d906 = true := rfl
private def d895_l4 : List DesubTree := d906 :: d895_l5
private theorem d895_l4_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 4 d895_l4 = true := checkDesubChildren_cons_of d906_ok d895_l5_ok
private def d907 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 3) d907 = true := rfl
private def d895_l3 : List DesubTree := d907 :: d895_l4
private theorem d895_l3_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 3 d895_l3 = true := checkDesubChildren_cons_of d907_ok d895_l4_ok
private def d908 : DesubTree := (DR 0)
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 2) d908 = true := rfl
private def d895_l2 : List DesubTree := d908 :: d895_l3
private theorem d895_l2_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 2 d895_l2 = true := checkDesubChildren_cons_of d908_ok d895_l3_ok
private def d909_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d909_tl_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 6 d909_tl = true := rfl
private def d910 : DesubTree := (DG 1 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 5) d910 = true := rfl
private def d909_l5 : List DesubTree := d910 :: d909_tl
private theorem d909_l5_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 5 d909_l5 = true := checkDesubChildren_cons_of d910_ok d909_tl_ok
private def d911 : DesubTree := (DG 1 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 4) d911 = true := rfl
private def d909_l4 : List DesubTree := d911 :: d909_l5
private theorem d909_l4_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 4 d909_l4 = true := checkDesubChildren_cons_of d911_ok d909_l5_ok
private def d912 : DesubTree := (DG 1 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 3) d912 = true := rfl
private def d909_l3 : List DesubTree := d912 :: d909_l4
private theorem d909_l3_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 3 d909_l3 = true := checkDesubChildren_cons_of d912_ok d909_l4_ok
private def d913 : DesubTree := (DG 1 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 2) d913 = true := rfl
private def d909_l2 : List DesubTree := d913 :: d909_l3
private theorem d909_l2_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 2 d909_l2 = true := checkDesubChildren_cons_of d913_ok d909_l3_ok
private def d914 : DesubTree := (DG 1 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 1) d914 = true := rfl
private def d909_l1 : List DesubTree := d914 :: d909_l2
private theorem d909_l1_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 1 d909_l1 = true := checkDesubChildren_cons_of d914_ok d909_l2_ok
private def d915 : DesubTree := (DG 1 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 1).setS 1 0) d915 = true := rfl
private def d909_l0 : List DesubTree := d915 :: d909_l1
private theorem d909_l0_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 1) 1 T 0 d909_l0 = true := checkDesubChildren_cons_of d915_ok d909_l1_ok
private def d909 : DesubTree := BS 1 d909_l0
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 1) d909 = true := checkDesubTree_branchS_of rfl d909_l0_ok
private def d895_l1 : List DesubTree := d909 :: d895_l2
private theorem d895_l1_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 1 d895_l1 = true := checkDesubChildren_cons_of d909_ok d895_l2_ok
private def d916_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d916_tl_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 0) 1 T 4 d916_tl = true := rfl
private def d917 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 0).setS 1 3) d917 = true := rfl
private def d916_l3 : List DesubTree := d917 :: d916_tl
private theorem d916_l3_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 0) 1 T 3 d916_l3 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d918 : DesubTree := (DG 1 0)
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 0).setS 1 2) d918 = true := rfl
private def d916_l2 : List DesubTree := d918 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 0) 1 T 2 d916_l2 = true := checkDesubChildren_cons_of d918_ok d916_l3_ok
private def d919 : DesubTree := (DG 1 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 0).setS 1 1) d919 = true := rfl
private def d916_l1 : List DesubTree := d919 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 0) 1 T 1 d916_l1 = true := checkDesubChildren_cons_of d919_ok d916_l2_ok
private def d920 : DesubTree := (DG 1 0)
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_2491 ((A0.setP 0 0).setS 1 0) d920 = true := rfl
private def d916_l0 : List DesubTree := d920 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS1Tbl st_2491 (A0.setP 0 0) 1 T 0 d916_l0 = true := checkDesubChildren_cons_of d920_ok d916_l1_ok
private def d916 : DesubTree := BS 1 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_2491 (A0.setP 0 0) d916 = true := checkDesubTree_branchS_of rfl d916_l0_ok
private def d895_l0 : List DesubTree := d916 :: d895_l1
private theorem d895_l0_ok : checkDesubChildren certSigmaS1Tbl st_2491 A0 0 F 0 d895_l0 = true := checkDesubChildren_cons_of d916_ok d895_l1_ok
private def d895 : DesubTree := BP 0 d895_l0
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_2491 A0 d895 = true := checkDesubTree_branchP_of rfl d895_l0_ok
private theorem st_2491_ok : ∃ st mv, certSigmaS1Tbl.get 2491 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2491) (mv := MD d895) rfl (checkSigmaMove_desub_of rfl d895_ok)

private def st_2492 : SState := (SS [(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d921_tl : List DesubTree := [(DR 0)]
private theorem d921_tl_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 8 d921_tl = true := rfl
private def d922_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d922_tl_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 7 d922_tl = true := rfl
private def d923_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 633 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]
private theorem d923_tl_ok : checkDesubChildren certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 6) 2 F 0 d923_tl = true := rfl
private def d923 : DesubTree := BP 2 d923_tl
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 6) d923 = true := checkDesubTree_branchP_of rfl d923_tl_ok
private def d922_l6 : List DesubTree := d923 :: d922_tl
private theorem d922_l6_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 6 d922_l6 = true := checkDesubChildren_cons_of d923_ok d922_tl_ok
private def d924 : DesubTree := (DG 1 0)
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 5) d924 = true := rfl
private def d922_l5 : List DesubTree := d924 :: d922_l6
private theorem d922_l5_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 5 d922_l5 = true := checkDesubChildren_cons_of d924_ok d922_l6_ok
private def d925 : DesubTree := (DG 1 0)
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 4) d925 = true := rfl
private def d922_l4 : List DesubTree := d925 :: d922_l5
private theorem d922_l4_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 4 d922_l4 = true := checkDesubChildren_cons_of d925_ok d922_l5_ok
private def d926 : DesubTree := (DG 1 0)
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 3) d926 = true := rfl
private def d922_l3 : List DesubTree := d926 :: d922_l4
private theorem d922_l3_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 3 d922_l3 = true := checkDesubChildren_cons_of d926_ok d922_l4_ok
private def d927 : DesubTree := (DG 1 0)
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 2) d927 = true := rfl
private def d922_l2 : List DesubTree := d927 :: d922_l3
private theorem d922_l2_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 2 d922_l2 = true := checkDesubChildren_cons_of d927_ok d922_l3_ok
private def d928 : DesubTree := (DG 1 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 1) d928 = true := rfl
private def d922_l1 : List DesubTree := d928 :: d922_l2
private theorem d922_l1_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 1 d922_l1 = true := checkDesubChildren_cons_of d928_ok d922_l2_ok
private def d929 : DesubTree := (DG 1 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 7).setS 1 0) d929 = true := rfl
private def d922_l0 : List DesubTree := d929 :: d922_l1
private theorem d922_l0_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 7) 1 T 0 d922_l0 = true := checkDesubChildren_cons_of d929_ok d922_l1_ok
private def d922 : DesubTree := BS 1 d922_l0
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 7) d922 = true := checkDesubTree_branchS_of rfl d922_l0_ok
private def d921_l7 : List DesubTree := d922 :: d921_tl
private theorem d921_l7_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 7 d921_l7 = true := checkDesubChildren_cons_of d922_ok d921_tl_ok
private def d930 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 6) d930 = true := rfl
private def d921_l6 : List DesubTree := d930 :: d921_l7
private theorem d921_l6_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 6 d921_l6 = true := checkDesubChildren_cons_of d930_ok d921_l7_ok
private def d931 : DesubTree := (DR 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 5) d931 = true := rfl
private def d921_l5 : List DesubTree := d931 :: d921_l6
private theorem d921_l5_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 5 d921_l5 = true := checkDesubChildren_cons_of d931_ok d921_l6_ok
private def d932 : DesubTree := (DR 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 4) d932 = true := rfl
private def d921_l4 : List DesubTree := d932 :: d921_l5
private theorem d921_l4_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 4 d921_l4 = true := checkDesubChildren_cons_of d932_ok d921_l5_ok
private def d933 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 3) d933 = true := rfl
private def d921_l3 : List DesubTree := d933 :: d921_l4
private theorem d921_l3_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 3 d921_l3 = true := checkDesubChildren_cons_of d933_ok d921_l4_ok
private def d934 : DesubTree := (DR 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 2) d934 = true := rfl
private def d921_l2 : List DesubTree := d934 :: d921_l3
private theorem d921_l2_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 2 d921_l2 = true := checkDesubChildren_cons_of d934_ok d921_l3_ok
private def d935_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d935_tl_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 6 d935_tl = true := rfl
private def d936 : DesubTree := (DG 1 0)
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 5) d936 = true := rfl
private def d935_l5 : List DesubTree := d936 :: d935_tl
private theorem d935_l5_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 5 d935_l5 = true := checkDesubChildren_cons_of d936_ok d935_tl_ok
private def d937 : DesubTree := (DG 1 0)
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 4) d937 = true := rfl
private def d935_l4 : List DesubTree := d937 :: d935_l5
private theorem d935_l4_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 4 d935_l4 = true := checkDesubChildren_cons_of d937_ok d935_l5_ok
private def d938 : DesubTree := (DG 1 0)
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 3) d938 = true := rfl
private def d935_l3 : List DesubTree := d938 :: d935_l4
private theorem d935_l3_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 3 d935_l3 = true := checkDesubChildren_cons_of d938_ok d935_l4_ok
private def d939 : DesubTree := (DG 1 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 2) d939 = true := rfl
private def d935_l2 : List DesubTree := d939 :: d935_l3
private theorem d935_l2_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 2 d935_l2 = true := checkDesubChildren_cons_of d939_ok d935_l3_ok
private def d940 : DesubTree := (DG 1 0)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 1) d940 = true := rfl
private def d935_l1 : List DesubTree := d940 :: d935_l2
private theorem d935_l1_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 1 d935_l1 = true := checkDesubChildren_cons_of d940_ok d935_l2_ok
private def d941 : DesubTree := (DG 1 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 1).setS 1 0) d941 = true := rfl
private def d935_l0 : List DesubTree := d941 :: d935_l1
private theorem d935_l0_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 1) 1 T 0 d935_l0 = true := checkDesubChildren_cons_of d941_ok d935_l1_ok
private def d935 : DesubTree := BS 1 d935_l0
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 1) d935 = true := checkDesubTree_branchS_of rfl d935_l0_ok
private def d921_l1 : List DesubTree := d935 :: d921_l2
private theorem d921_l1_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 1 d921_l1 = true := checkDesubChildren_cons_of d935_ok d921_l2_ok
private def d942_tl : List DesubTree := [(DG 1 0),(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d942_tl_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 0) 1 T 4 d942_tl = true := rfl
private def d943 : DesubTree := (BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d943_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 0).setS 1 3) d943 = true := rfl
private def d942_l3 : List DesubTree := d943 :: d942_tl
private theorem d942_l3_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 0) 1 T 3 d942_l3 = true := checkDesubChildren_cons_of d943_ok d942_tl_ok
private def d944 : DesubTree := (DG 1 0)
private theorem d944_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 0).setS 1 2) d944 = true := rfl
private def d942_l2 : List DesubTree := d944 :: d942_l3
private theorem d942_l2_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 0) 1 T 2 d942_l2 = true := checkDesubChildren_cons_of d944_ok d942_l3_ok
private def d945 : DesubTree := (DG 1 0)
private theorem d945_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 0).setS 1 1) d945 = true := rfl
private def d942_l1 : List DesubTree := d945 :: d942_l2
private theorem d942_l1_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 0) 1 T 1 d942_l1 = true := checkDesubChildren_cons_of d945_ok d942_l2_ok
private def d946 : DesubTree := (DG 1 0)
private theorem d946_ok : checkDesubTree certSigmaS1Tbl st_2492 ((A0.setP 0 0).setS 1 0) d946 = true := rfl
private def d942_l0 : List DesubTree := d946 :: d942_l1
private theorem d942_l0_ok : checkDesubChildren certSigmaS1Tbl st_2492 (A0.setP 0 0) 1 T 0 d942_l0 = true := checkDesubChildren_cons_of d946_ok d942_l1_ok
private def d942 : DesubTree := BS 1 d942_l0
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_2492 (A0.setP 0 0) d942 = true := checkDesubTree_branchS_of rfl d942_l0_ok
private def d921_l0 : List DesubTree := d942 :: d921_l1
private theorem d921_l0_ok : checkDesubChildren certSigmaS1Tbl st_2492 A0 0 F 0 d921_l0 = true := checkDesubChildren_cons_of d942_ok d921_l1_ok
private def d921 : DesubTree := BP 0 d921_l0
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_2492 A0 d921 = true := checkDesubTree_branchP_of rfl d921_l0_ok
private theorem st_2492_ok : ∃ st mv, certSigmaS1Tbl.get 2492 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2492) (mv := MD d921) rfl (checkSigmaMove_desub_of rfl d921_ok)

private def st_2493 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d947_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d947_tl_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 7 d947_tl = true := rfl
private def d948_tl : List DesubTree := [(DG 2 1)]
private theorem d948_tl_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 8 d948_tl = true := rfl
private def d949_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1038 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d949_tl_ok : checkDesubChildren certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 7) 1 T 0 d949_tl = true := rfl
private def d949 : DesubTree := BS 1 d949_tl
private theorem d949_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 7) d949 = true := checkDesubTree_branchS_of rfl d949_tl_ok
private def d948_l7 : List DesubTree := d949 :: d948_tl
private theorem d948_l7_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 7 d948_l7 = true := checkDesubChildren_cons_of d949_ok d948_tl_ok
private def d950 : DesubTree := (DG 2 1)
private theorem d950_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 6) d950 = true := rfl
private def d948_l6 : List DesubTree := d950 :: d948_l7
private theorem d948_l6_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 6 d948_l6 = true := checkDesubChildren_cons_of d950_ok d948_l7_ok
private def d951 : DesubTree := (DG 2 1)
private theorem d951_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 5) d951 = true := rfl
private def d948_l5 : List DesubTree := d951 :: d948_l6
private theorem d948_l5_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 5 d948_l5 = true := checkDesubChildren_cons_of d951_ok d948_l6_ok
private def d952 : DesubTree := (DG 2 1)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 4) d952 = true := rfl
private def d948_l4 : List DesubTree := d952 :: d948_l5
private theorem d948_l4_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 4 d948_l4 = true := checkDesubChildren_cons_of d952_ok d948_l5_ok
private def d953 : DesubTree := (DG 2 1)
private theorem d953_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 3) d953 = true := rfl
private def d948_l3 : List DesubTree := d953 :: d948_l4
private theorem d948_l3_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 3 d948_l3 = true := checkDesubChildren_cons_of d953_ok d948_l4_ok
private def d954 : DesubTree := (DG 2 1)
private theorem d954_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 2) d954 = true := rfl
private def d948_l2 : List DesubTree := d954 :: d948_l3
private theorem d948_l2_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 2 d948_l2 = true := checkDesubChildren_cons_of d954_ok d948_l3_ok
private def d955 : DesubTree := (DG 2 1)
private theorem d955_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 1) d955 = true := rfl
private def d948_l1 : List DesubTree := d955 :: d948_l2
private theorem d948_l1_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 1 d948_l1 = true := checkDesubChildren_cons_of d955_ok d948_l2_ok
private def d956 : DesubTree := (DG 2 1)
private theorem d956_ok : checkDesubTree certSigmaS1Tbl st_2493 ((A0.setS 0 6).setP 1 0) d956 = true := rfl
private def d948_l0 : List DesubTree := d956 :: d948_l1
private theorem d948_l0_ok : checkDesubChildren certSigmaS1Tbl st_2493 (A0.setS 0 6) 1 F 0 d948_l0 = true := checkDesubChildren_cons_of d956_ok d948_l1_ok
private def d948 : DesubTree := BP 1 d948_l0
private theorem d948_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 6) d948 = true := checkDesubTree_branchP_of rfl d948_l0_ok
private def d947_l6 : List DesubTree := d948 :: d947_tl
private theorem d947_l6_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 6 d947_l6 = true := checkDesubChildren_cons_of d948_ok d947_tl_ok
private def d957 : DesubTree := (DL 0)
private theorem d957_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 5) d957 = true := rfl
private def d947_l5 : List DesubTree := d957 :: d947_l6
private theorem d947_l5_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 5 d947_l5 = true := checkDesubChildren_cons_of d957_ok d947_l6_ok
private def d958 : DesubTree := (DL 0)
private theorem d958_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 4) d958 = true := rfl
private def d947_l4 : List DesubTree := d958 :: d947_l5
private theorem d947_l4_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 4 d947_l4 = true := checkDesubChildren_cons_of d958_ok d947_l5_ok
private def d959 : DesubTree := (DL 0)
private theorem d959_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 3) d959 = true := rfl
private def d947_l3 : List DesubTree := d959 :: d947_l4
private theorem d947_l3_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 3 d947_l3 = true := checkDesubChildren_cons_of d959_ok d947_l4_ok
private def d960 : DesubTree := (DL 0)
private theorem d960_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 2) d960 = true := rfl
private def d947_l2 : List DesubTree := d960 :: d947_l3
private theorem d947_l2_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 2 d947_l2 = true := checkDesubChildren_cons_of d960_ok d947_l3_ok
private def d961 : DesubTree := (DL 0)
private theorem d961_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 1) d961 = true := rfl
private def d947_l1 : List DesubTree := d961 :: d947_l2
private theorem d947_l1_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 1 d947_l1 = true := checkDesubChildren_cons_of d961_ok d947_l2_ok
private def d962 : DesubTree := (DL 0)
private theorem d962_ok : checkDesubTree certSigmaS1Tbl st_2493 (A0.setS 0 0) d962 = true := rfl
private def d947_l0 : List DesubTree := d962 :: d947_l1
private theorem d947_l0_ok : checkDesubChildren certSigmaS1Tbl st_2493 A0 0 T 0 d947_l0 = true := checkDesubChildren_cons_of d962_ok d947_l1_ok
private def d947 : DesubTree := BS 0 d947_l0
private theorem d947_ok : checkDesubTree certSigmaS1Tbl st_2493 A0 d947 = true := checkDesubTree_branchS_of rfl d947_l0_ok
private theorem st_2493_ok : ∃ st mv, certSigmaS1Tbl.get 2493 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2493) (mv := MD d947) rfl (checkSigmaMove_desub_of rfl d947_ok)

private def st_2494 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d963_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1187 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d963_tl_ok : checkDesubChildren certSigmaS1Tbl st_2494 A0 0 T 0 d963_tl = true := rfl
private def d963 : DesubTree := BS 0 d963_tl
private theorem d963_ok : checkDesubTree certSigmaS1Tbl st_2494 A0 d963 = true := checkDesubTree_branchS_of rfl d963_tl_ok
private theorem st_2494_ok : ∃ st mv, certSigmaS1Tbl.get 2494 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2494) (mv := MD d963) rfl (checkSigmaMove_desub_of rfl d963_ok)

private def st_2495 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d964_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2740 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d964_tl_ok : checkDesubChildren certSigmaS1Tbl st_2495 A0 0 T 0 d964_tl = true := rfl
private def d964 : DesubTree := BS 0 d964_tl
private theorem d964_ok : checkDesubTree certSigmaS1Tbl st_2495 A0 d964 = true := checkDesubTree_branchS_of rfl d964_tl_ok
private theorem st_2495_ok : ∃ st mv, certSigmaS1Tbl.get 2495 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2495) (mv := MD d964) rfl (checkSigmaMove_desub_of rfl d964_ok)

private def st_2496 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F])] 7)
private def d965_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d965_tl_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 7 d965_tl = true := rfl
private def d966_tl : List DesubTree := [(DG 2 1)]
private theorem d966_tl_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 8 d966_tl = true := rfl
private def d967_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 689 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d967_tl_ok : checkDesubChildren certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 7) 1 T 0 d967_tl = true := rfl
private def d967 : DesubTree := BS 1 d967_tl
private theorem d967_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 7) d967 = true := checkDesubTree_branchS_of rfl d967_tl_ok
private def d966_l7 : List DesubTree := d967 :: d966_tl
private theorem d966_l7_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 7 d966_l7 = true := checkDesubChildren_cons_of d967_ok d966_tl_ok
private def d968 : DesubTree := (DG 2 1)
private theorem d968_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 6) d968 = true := rfl
private def d966_l6 : List DesubTree := d968 :: d966_l7
private theorem d966_l6_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 6 d966_l6 = true := checkDesubChildren_cons_of d968_ok d966_l7_ok
private def d969 : DesubTree := (DG 2 1)
private theorem d969_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 5) d969 = true := rfl
private def d966_l5 : List DesubTree := d969 :: d966_l6
private theorem d966_l5_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 5 d966_l5 = true := checkDesubChildren_cons_of d969_ok d966_l6_ok
private def d970 : DesubTree := (DG 2 1)
private theorem d970_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 4) d970 = true := rfl
private def d966_l4 : List DesubTree := d970 :: d966_l5
private theorem d966_l4_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 4 d966_l4 = true := checkDesubChildren_cons_of d970_ok d966_l5_ok
private def d971 : DesubTree := (DG 2 1)
private theorem d971_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 3) d971 = true := rfl
private def d966_l3 : List DesubTree := d971 :: d966_l4
private theorem d966_l3_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 3 d966_l3 = true := checkDesubChildren_cons_of d971_ok d966_l4_ok
private def d972 : DesubTree := (DG 2 1)
private theorem d972_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 2) d972 = true := rfl
private def d966_l2 : List DesubTree := d972 :: d966_l3
private theorem d966_l2_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 2 d966_l2 = true := checkDesubChildren_cons_of d972_ok d966_l3_ok
private def d973 : DesubTree := (DG 2 1)
private theorem d973_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 1) d973 = true := rfl
private def d966_l1 : List DesubTree := d973 :: d966_l2
private theorem d966_l1_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 1 d966_l1 = true := checkDesubChildren_cons_of d973_ok d966_l2_ok
private def d974 : DesubTree := (DG 2 1)
private theorem d974_ok : checkDesubTree certSigmaS1Tbl st_2496 ((A0.setS 0 6).setP 1 0) d974 = true := rfl
private def d966_l0 : List DesubTree := d974 :: d966_l1
private theorem d966_l0_ok : checkDesubChildren certSigmaS1Tbl st_2496 (A0.setS 0 6) 1 F 0 d966_l0 = true := checkDesubChildren_cons_of d974_ok d966_l1_ok
private def d966 : DesubTree := BP 1 d966_l0
private theorem d966_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 6) d966 = true := checkDesubTree_branchP_of rfl d966_l0_ok
private def d965_l6 : List DesubTree := d966 :: d965_tl
private theorem d965_l6_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 6 d965_l6 = true := checkDesubChildren_cons_of d966_ok d965_tl_ok
private def d975 : DesubTree := (DL 0)
private theorem d975_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 5) d975 = true := rfl
private def d965_l5 : List DesubTree := d975 :: d965_l6
private theorem d965_l5_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 5 d965_l5 = true := checkDesubChildren_cons_of d975_ok d965_l6_ok
private def d976 : DesubTree := (DL 0)
private theorem d976_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 4) d976 = true := rfl
private def d965_l4 : List DesubTree := d976 :: d965_l5
private theorem d965_l4_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 4 d965_l4 = true := checkDesubChildren_cons_of d976_ok d965_l5_ok
private def d977 : DesubTree := (DL 0)
private theorem d977_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 3) d977 = true := rfl
private def d965_l3 : List DesubTree := d977 :: d965_l4
private theorem d965_l3_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 3 d965_l3 = true := checkDesubChildren_cons_of d977_ok d965_l4_ok
private def d978 : DesubTree := (DL 0)
private theorem d978_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 2) d978 = true := rfl
private def d965_l2 : List DesubTree := d978 :: d965_l3
private theorem d965_l2_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 2 d965_l2 = true := checkDesubChildren_cons_of d978_ok d965_l3_ok
private def d979 : DesubTree := (DL 0)
private theorem d979_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 1) d979 = true := rfl
private def d965_l1 : List DesubTree := d979 :: d965_l2
private theorem d965_l1_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 1 d965_l1 = true := checkDesubChildren_cons_of d979_ok d965_l2_ok
private def d980 : DesubTree := (DL 0)
private theorem d980_ok : checkDesubTree certSigmaS1Tbl st_2496 (A0.setS 0 0) d980 = true := rfl
private def d965_l0 : List DesubTree := d980 :: d965_l1
private theorem d965_l0_ok : checkDesubChildren certSigmaS1Tbl st_2496 A0 0 T 0 d965_l0 = true := checkDesubChildren_cons_of d980_ok d965_l1_ok
private def d965 : DesubTree := BS 0 d965_l0
private theorem d965_ok : checkDesubTree certSigmaS1Tbl st_2496 A0 d965 = true := checkDesubTree_branchS_of rfl d965_l0_ok
private theorem st_2496_ok : ∃ st mv, certSigmaS1Tbl.get 2496 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2496) (mv := MD d965) rfl (checkSigmaMove_desub_of rfl d965_ok)

private def st_2497 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d981_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d981_tl_ok : checkDesubChildren certSigmaS1Tbl st_2497 A0 0 T 0 d981_tl = true := rfl
private def d981 : DesubTree := BS 0 d981_tl
private theorem d981_ok : checkDesubTree certSigmaS1Tbl st_2497 A0 d981 = true := checkDesubTree_branchS_of rfl d981_tl_ok
private theorem st_2497_ok : ∃ st mv, certSigmaS1Tbl.get 2497 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2497) (mv := MD d981) rfl (checkSigmaMove_desub_of rfl d981_ok)

private def st_2498 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d982_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d982_tl_ok : checkDesubChildren certSigmaS1Tbl st_2498 A0 0 T 0 d982_tl = true := rfl
private def d982 : DesubTree := BS 0 d982_tl
private theorem d982_ok : checkDesubTree certSigmaS1Tbl st_2498 A0 d982 = true := checkDesubTree_branchS_of rfl d982_tl_ok
private theorem st_2498_ok : ∃ st mv, certSigmaS1Tbl.get 2498 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2498) (mv := MD d982) rfl (checkSigmaMove_desub_of rfl d982_ok)

private def st_2499 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 15)
private def d983_tl : List DesubTree := [(DR 0)]
private theorem d983_tl_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 8 d983_tl = true := rfl
private def d984_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d984_tl_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 7 d984_tl = true := rfl
private def d985_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d985_tl_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 5 d985_tl = true := rfl
private def d986_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d986_tl_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 7 d986_tl = true := rfl
private def d987_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DN (SW 613 3 0 1 2 [6,7,8,2,0,1,5,3,4])),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 1 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 0 1)]
private theorem d987_tl_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 6) 1 F 0 d987_tl = true := rfl
private def d987 : DesubTree := BP 1 d987_tl
private theorem d987_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 6) d987 = true := checkDesubTree_branchP_of rfl d987_tl_ok
private def d986_l6 : List DesubTree := d987 :: d986_tl
private theorem d986_l6_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 6 d986_l6 = true := checkDesubChildren_cons_of d987_ok d986_tl_ok
private def d988 : DesubTree := (DG 2 1)
private theorem d988_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 5) d988 = true := rfl
private def d986_l5 : List DesubTree := d988 :: d986_l6
private theorem d986_l5_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 5 d986_l5 = true := checkDesubChildren_cons_of d988_ok d986_l6_ok
private def d989 : DesubTree := (DG 2 1)
private theorem d989_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 4) d989 = true := rfl
private def d986_l4 : List DesubTree := d989 :: d986_l5
private theorem d986_l4_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 4 d986_l4 = true := checkDesubChildren_cons_of d989_ok d986_l5_ok
private def d990 : DesubTree := (DG 2 1)
private theorem d990_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 3) d990 = true := rfl
private def d986_l3 : List DesubTree := d990 :: d986_l4
private theorem d986_l3_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 3 d986_l3 = true := checkDesubChildren_cons_of d990_ok d986_l4_ok
private def d991 : DesubTree := (DG 2 1)
private theorem d991_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 2) d991 = true := rfl
private def d986_l2 : List DesubTree := d991 :: d986_l3
private theorem d986_l2_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 2 d986_l2 = true := checkDesubChildren_cons_of d991_ok d986_l3_ok
private def d992 : DesubTree := (DG 2 1)
private theorem d992_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 1) d992 = true := rfl
private def d986_l1 : List DesubTree := d992 :: d986_l2
private theorem d986_l1_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 1 d986_l1 = true := checkDesubChildren_cons_of d992_ok d986_l2_ok
private def d993 : DesubTree := (DG 2 1)
private theorem d993_ok : checkDesubTree certSigmaS1Tbl st_2499 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 0 0) d993 = true := rfl
private def d986_l0 : List DesubTree := d993 :: d986_l1
private theorem d986_l0_ok : checkDesubChildren certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) 0 T 0 d986_l0 = true := checkDesubChildren_cons_of d993_ok d986_l1_ok
private def d986 : DesubTree := BS 0 d986_l0
private theorem d986_ok : checkDesubTree certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 4) d986 = true := checkDesubTree_branchS_of rfl d986_l0_ok
private def d985_l4 : List DesubTree := d986 :: d985_tl
private theorem d985_l4_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 4 d985_l4 = true := checkDesubChildren_cons_of d986_ok d985_tl_ok
private def d994 : DesubTree := (DG 5 1)
private theorem d994_ok : checkDesubTree certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 3) d994 = true := rfl
private def d985_l3 : List DesubTree := d994 :: d985_l4
private theorem d985_l3_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 3 d985_l3 = true := checkDesubChildren_cons_of d994_ok d985_l4_ok
private def d995 : DesubTree := (DG 5 1)
private theorem d995_ok : checkDesubTree certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 2) d995 = true := rfl
private def d985_l2 : List DesubTree := d995 :: d985_l3
private theorem d985_l2_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 2 d985_l2 = true := checkDesubChildren_cons_of d995_ok d985_l3_ok
private def d996 : DesubTree := (DG 5 1)
private theorem d996_ok : checkDesubTree certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 1) d996 = true := rfl
private def d985_l1 : List DesubTree := d996 :: d985_l2
private theorem d985_l1_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 1 d985_l1 = true := checkDesubChildren_cons_of d996_ok d985_l2_ok
private def d997 : DesubTree := (DG 5 1)
private theorem d997_ok : checkDesubTree certSigmaS1Tbl st_2499 (((A0.setP 0 7).setS 1 6).setP 3 0) d997 = true := rfl
private def d985_l0 : List DesubTree := d997 :: d985_l1
private theorem d985_l0_ok : checkDesubChildren certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) 3 F 0 d985_l0 = true := checkDesubChildren_cons_of d997_ok d985_l1_ok
private def d985 : DesubTree := BP 3 d985_l0
private theorem d985_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 6) d985 = true := checkDesubTree_branchP_of rfl d985_l0_ok
private def d984_l6 : List DesubTree := d985 :: d984_tl
private theorem d984_l6_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 6 d984_l6 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d998 : DesubTree := (DG 0 0)
private theorem d998_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 5) d998 = true := rfl
private def d984_l5 : List DesubTree := d998 :: d984_l6
private theorem d984_l5_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 5 d984_l5 = true := checkDesubChildren_cons_of d998_ok d984_l6_ok
private def d999 : DesubTree := (DG 0 0)
private theorem d999_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 4) d999 = true := rfl
private def d984_l4 : List DesubTree := d999 :: d984_l5
private theorem d984_l4_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 4 d984_l4 = true := checkDesubChildren_cons_of d999_ok d984_l5_ok
private def d1000 : DesubTree := (DG 0 0)
private theorem d1000_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 3) d1000 = true := rfl
private def d984_l3 : List DesubTree := d1000 :: d984_l4
private theorem d984_l3_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 3 d984_l3 = true := checkDesubChildren_cons_of d1000_ok d984_l4_ok
private def d1001 : DesubTree := (DG 0 0)
private theorem d1001_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 2) d1001 = true := rfl
private def d984_l2 : List DesubTree := d1001 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 2 d984_l2 = true := checkDesubChildren_cons_of d1001_ok d984_l3_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 1) d1002 = true := rfl
private def d984_l1 : List DesubTree := d1002 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 1 d984_l1 = true := checkDesubChildren_cons_of d1002_ok d984_l2_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS1Tbl st_2499 ((A0.setP 0 7).setS 1 0) d1003 = true := rfl
private def d984_l0 : List DesubTree := d1003 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS1Tbl st_2499 (A0.setP 0 7) 1 T 0 d984_l0 = true := checkDesubChildren_cons_of d1003_ok d984_l1_ok
private def d984 : DesubTree := BS 1 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 7) d984 = true := checkDesubTree_branchS_of rfl d984_l0_ok
private def d983_l7 : List DesubTree := d984 :: d983_tl
private theorem d983_l7_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 7 d983_l7 = true := checkDesubChildren_cons_of d984_ok d983_tl_ok
private def d1004 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1004_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 6) d1004 = true := rfl
private def d983_l6 : List DesubTree := d1004 :: d983_l7
private theorem d983_l6_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 6 d983_l6 = true := checkDesubChildren_cons_of d1004_ok d983_l7_ok
private def d1005 : DesubTree := (DR 0)
private theorem d1005_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 5) d1005 = true := rfl
private def d983_l5 : List DesubTree := d1005 :: d983_l6
private theorem d983_l5_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 5 d983_l5 = true := checkDesubChildren_cons_of d1005_ok d983_l6_ok
private def d1006 : DesubTree := (DR 0)
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 4) d1006 = true := rfl
private def d983_l4 : List DesubTree := d1006 :: d983_l5
private theorem d983_l4_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 4 d983_l4 = true := checkDesubChildren_cons_of d1006_ok d983_l5_ok
private def d1007 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0)])
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 3) d1007 = true := rfl
private def d983_l3 : List DesubTree := d1007 :: d983_l4
private theorem d983_l3_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 3 d983_l3 = true := checkDesubChildren_cons_of d1007_ok d983_l4_ok
private def d1008 : DesubTree := (DR 0)
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 2) d1008 = true := rfl
private def d983_l2 : List DesubTree := d1008 :: d983_l3
private theorem d983_l2_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 2 d983_l2 = true := checkDesubChildren_cons_of d1008_ok d983_l3_ok
private def d1009 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 1) d1009 = true := rfl
private def d983_l1 : List DesubTree := d1009 :: d983_l2
private theorem d983_l1_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 1 d983_l1 = true := checkDesubChildren_cons_of d1009_ok d983_l2_ok
private def d1010 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1010_ok : checkDesubTree certSigmaS1Tbl st_2499 (A0.setP 0 0) d1010 = true := rfl
private def d983_l0 : List DesubTree := d1010 :: d983_l1
private theorem d983_l0_ok : checkDesubChildren certSigmaS1Tbl st_2499 A0 0 F 0 d983_l0 = true := checkDesubChildren_cons_of d1010_ok d983_l1_ok
private def d983 : DesubTree := BP 0 d983_l0
private theorem d983_ok : checkDesubTree certSigmaS1Tbl st_2499 A0 d983 = true := checkDesubTree_branchP_of rfl d983_l0_ok
private theorem st_2499_ok : ∃ st mv, certSigmaS1Tbl.get 2499 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2499) (mv := MD d983) rfl (checkSigmaMove_desub_of rfl d983_ok)

theorem sigmaS1P35_ok :
    ∀ i, 2416 ≤ i → i < 2500 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2458
  · 
    by_cases h1 : i < 2437
    · 
      by_cases h2 : i < 2426
      · 
        by_cases h3 : i < 2421
        · 
          by_cases h4 : i < 2418
          · 
            by_cases h5 : i < 2417
            · exact (by omega : 2416 = i) ▸ st_2416_ok
            · exact (by omega : 2417 = i) ▸ st_2417_ok
          · 
            by_cases h6 : i < 2419
            · exact (by omega : 2418 = i) ▸ st_2418_ok
            · 
              by_cases h7 : i < 2420
              · exact (by omega : 2419 = i) ▸ st_2419_ok
              · exact (by omega : 2420 = i) ▸ st_2420_ok
        · 
          by_cases h8 : i < 2423
          · 
            by_cases h9 : i < 2422
            · exact (by omega : 2421 = i) ▸ st_2421_ok
            · exact (by omega : 2422 = i) ▸ st_2422_ok
          · 
            by_cases h10 : i < 2424
            · exact (by omega : 2423 = i) ▸ st_2423_ok
            · 
              by_cases h11 : i < 2425
              · exact (by omega : 2424 = i) ▸ st_2424_ok
              · exact (by omega : 2425 = i) ▸ st_2425_ok
      · 
        by_cases h12 : i < 2431
        · 
          by_cases h13 : i < 2428
          · 
            by_cases h14 : i < 2427
            · exact (by omega : 2426 = i) ▸ st_2426_ok
            · exact (by omega : 2427 = i) ▸ st_2427_ok
          · 
            by_cases h15 : i < 2429
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2429; omega)
            · 
              by_cases h16 : i < 2430
              · exact (by omega : 2429 = i) ▸ st_2429_ok
              · exact (by omega : 2430 = i) ▸ st_2430_ok
        · 
          by_cases h17 : i < 2433
          · 
            by_cases h18 : i < 2432
            · exact (by omega : 2431 = i) ▸ st_2431_ok
            · exact (by omega : 2432 = i) ▸ st_2432_ok
          · 
            by_cases h19 : i < 2434
            · exact (by omega : 2433 = i) ▸ st_2433_ok
            · 
              by_cases h20 : i < 2436
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2436; omega)
              · exact (by omega : 2436 = i) ▸ st_2436_ok
    · 
      by_cases h21 : i < 2448
      · 
        by_cases h22 : i < 2442
        · 
          by_cases h23 : i < 2439
          · 
            by_cases h24 : i < 2438
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2438; omega)
            · exact (by omega : 2438 = i) ▸ st_2438_ok
          · 
            by_cases h25 : i < 2440
            · exact (by omega : 2439 = i) ▸ st_2439_ok
            · 
              by_cases h26 : i < 2441
              · exact (by omega : 2440 = i) ▸ st_2440_ok
              · exact (by omega : 2441 = i) ▸ st_2441_ok
        · 
          by_cases h27 : i < 2444
          · 
            by_cases h28 : i < 2443
            · exact (by omega : 2442 = i) ▸ st_2442_ok
            · exact (by omega : 2443 = i) ▸ st_2443_ok
          · 
            by_cases h29 : i < 2445
            · exact (by omega : 2444 = i) ▸ st_2444_ok
            · 
              by_cases h30 : i < 2446
              · exact (by omega : 2445 = i) ▸ st_2445_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2448; omega)
      · 
        by_cases h31 : i < 2453
        · 
          by_cases h32 : i < 2450
          · 
            by_cases h33 : i < 2449
            · exact (by omega : 2448 = i) ▸ st_2448_ok
            · exact (by omega : 2449 = i) ▸ st_2449_ok
          · 
            by_cases h34 : i < 2451
            · exact (by omega : 2450 = i) ▸ st_2450_ok
            · 
              by_cases h35 : i < 2452
              · exact (by omega : 2451 = i) ▸ st_2451_ok
              · exact (by omega : 2452 = i) ▸ st_2452_ok
        · 
          by_cases h36 : i < 2455
          · 
            by_cases h37 : i < 2454
            · exact (by omega : 2453 = i) ▸ st_2453_ok
            · exact (by omega : 2454 = i) ▸ st_2454_ok
          · 
            by_cases h38 : i < 2456
            · exact (by omega : 2455 = i) ▸ st_2455_ok
            · 
              by_cases h39 : i < 2457
              · exact (by omega : 2456 = i) ▸ st_2456_ok
              · exact (by omega : 2457 = i) ▸ st_2457_ok
  · 
    by_cases h40 : i < 2479
    · 
      by_cases h41 : i < 2468
      · 
        by_cases h42 : i < 2463
        · 
          by_cases h43 : i < 2460
          · 
            by_cases h44 : i < 2459
            · exact (by omega : 2458 = i) ▸ st_2458_ok
            · exact (by omega : 2459 = i) ▸ st_2459_ok
          · 
            by_cases h45 : i < 2461
            · exact (by omega : 2460 = i) ▸ st_2460_ok
            · 
              by_cases h46 : i < 2462
              · exact (by omega : 2461 = i) ▸ st_2461_ok
              · exact (by omega : 2462 = i) ▸ st_2462_ok
        · 
          by_cases h47 : i < 2465
          · 
            by_cases h48 : i < 2464
            · exact (by omega : 2463 = i) ▸ st_2463_ok
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2465; omega)
          · 
            by_cases h49 : i < 2466
            · exact (by omega : 2465 = i) ▸ st_2465_ok
            · 
              by_cases h50 : i < 2467
              · exact (by omega : 2466 = i) ▸ st_2466_ok
              · exact (by omega : 2467 = i) ▸ st_2467_ok
      · 
        by_cases h51 : i < 2474
        · 
          by_cases h52 : i < 2470
          · 
            by_cases h53 : i < 2469
            · exact (by omega : 2468 = i) ▸ st_2468_ok
            · exact (by omega : 2469 = i) ▸ st_2469_ok
          · 
            by_cases h54 : i < 2472
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2472; omega)
            · 
              by_cases h55 : i < 2473
              · exact (by omega : 2472 = i) ▸ st_2472_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2474; omega)
        · 
          by_cases h56 : i < 2476
          · 
            by_cases h57 : i < 2475
            · exact (by omega : 2474 = i) ▸ st_2474_ok
            · exact (by omega : 2475 = i) ▸ st_2475_ok
          · 
            by_cases h58 : i < 2477
            · exact (by omega : 2476 = i) ▸ st_2476_ok
            · 
              by_cases h59 : i < 2478
              · exact (by omega : 2477 = i) ▸ st_2477_ok
              · exact (by omega : 2478 = i) ▸ st_2478_ok
    · 
      by_cases h60 : i < 2490
      · 
        by_cases h61 : i < 2485
        · 
          by_cases h62 : i < 2481
          · 
            by_cases h63 : i < 2480
            · exact (by omega : 2479 = i) ▸ st_2479_ok
            · exact (by omega : 2480 = i) ▸ st_2480_ok
          · 
            by_cases h64 : i < 2483
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2483; omega)
            · 
              by_cases h65 : i < 2484
              · exact (by omega : 2483 = i) ▸ st_2483_ok
              · exact (by omega : 2484 = i) ▸ st_2484_ok
        · 
          by_cases h66 : i < 2487
          · 
            by_cases h67 : i < 2486
            · exact (by omega : 2485 = i) ▸ st_2485_ok
            · exact (by omega : 2486 = i) ▸ st_2486_ok
          · 
            by_cases h68 : i < 2488
            · exact (by omega : 2487 = i) ▸ st_2487_ok
            · 
              by_cases h69 : i < 2489
              · exact (by omega : 2488 = i) ▸ st_2488_ok
              · exact (by omega : 2489 = i) ▸ st_2489_ok
      · 
        by_cases h70 : i < 2495
        · 
          by_cases h71 : i < 2492
          · 
            by_cases h72 : i < 2491
            · exact (by omega : 2490 = i) ▸ st_2490_ok
            · exact (by omega : 2491 = i) ▸ st_2491_ok
          · 
            by_cases h73 : i < 2493
            · exact (by omega : 2492 = i) ▸ st_2492_ok
            · 
              by_cases h74 : i < 2494
              · exact (by omega : 2493 = i) ▸ st_2493_ok
              · exact (by omega : 2494 = i) ▸ st_2494_ok
        · 
          by_cases h75 : i < 2497
          · 
            by_cases h76 : i < 2496
            · exact (by omega : 2495 = i) ▸ st_2495_ok
            · exact (by omega : 2496 = i) ▸ st_2496_ok
          · 
            by_cases h77 : i < 2498
            · exact (by omega : 2497 = i) ▸ st_2497_ok
            · 
              by_cases h78 : i < 2499
              · exact (by omega : 2498 = i) ▸ st_2498_ok
              · exact (by omega : 2499 = i) ▸ st_2499_ok

end SigmaS1P35

end XYXAvoid
