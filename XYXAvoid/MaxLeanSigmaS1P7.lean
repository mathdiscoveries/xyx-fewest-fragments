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
# Pure-Kernel `W_sigma` Verification Part 7 for `S1` (states 544..605)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P7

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

private def st_544 : SState := (SS [(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 7)
private def d0_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 8 d0_tl = true := rfl
private def d1 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 7) d1 = true := rfl
private def d0_l7 : List DesubTree := d1 :: d0_tl
private theorem d0_l7_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 7 d0_l7 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 6) d2 = true := rfl
private def d0_l6 : List DesubTree := d2 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d2_ok d0_l7_ok
private def d3 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 5) d3 = true := rfl
private def d0_l5 : List DesubTree := d3 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d3_ok d0_l6_ok
private def d4 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 4) d4 = true := rfl
private def d0_l4 : List DesubTree := d4 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d4_ok d0_l5_ok
private def d5_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d5_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 8 d5_tl = true := rfl
private def d6_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d6_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) 2 F 4 d6_tl = true := rfl
private def d7_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d7_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 5 d7_tl = true := rfl
private def d8 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) d8 = true := rfl
private def d7_l4 : List DesubTree := d8 :: d7_tl
private theorem d7_l4_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 4 d7_l4 = true := checkDesubChildren_cons_of d8_ok d7_tl_ok
private def d9 : DesubTree := (DG 0 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 3) d9 = true := rfl
private def d7_l3 : List DesubTree := d9 :: d7_l4
private theorem d7_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 3 d7_l3 = true := checkDesubChildren_cons_of d9_ok d7_l4_ok
private def d10 : DesubTree := (DG 0 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 2) d10 = true := rfl
private def d7_l2 : List DesubTree := d10 :: d7_l3
private theorem d7_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 2 d7_l2 = true := checkDesubChildren_cons_of d10_ok d7_l3_ok
private def d11 : DesubTree := (DG 0 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 1) d11 = true := rfl
private def d7_l1 : List DesubTree := d11 :: d7_l2
private theorem d7_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 1 d7_l1 = true := checkDesubChildren_cons_of d11_ok d7_l2_ok
private def d12 : DesubTree := (DG 0 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 0) d12 = true := rfl
private def d7_l0 : List DesubTree := d12 :: d7_l1
private theorem d7_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 0 d7_l0 = true := checkDesubChildren_cons_of d12_ok d7_l1_ok
private def d7 : DesubTree := BS 0 d7_l0
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 3) d7 = true := checkDesubTree_branchS_of rfl d7_l0_ok
private def d6_l3 : List DesubTree := d7 :: d6_tl
private theorem d6_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) 2 F 3 d6_l3 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d13 : DesubTree := (DG 5 1)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 2) d13 = true := rfl
private def d6_l2 : List DesubTree := d13 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) 2 F 2 d6_l2 = true := checkDesubChildren_cons_of d13_ok d6_l3_ok
private def d14 : DesubTree := (DG 5 1)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 1) d14 = true := rfl
private def d6_l1 : List DesubTree := d14 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) 2 F 1 d6_l1 = true := checkDesubChildren_cons_of d14_ok d6_l2_ok
private def d15 : DesubTree := (DG 5 1)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 7).setP 2 0) d15 = true := rfl
private def d6_l0 : List DesubTree := d15 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) 2 F 0 d6_l0 = true := checkDesubChildren_cons_of d15_ok d6_l1_ok
private def d6 : DesubTree := BP 2 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 7) d6 = true := checkDesubTree_branchP_of rfl d6_l0_ok
private def d5_l7 : List DesubTree := d6 :: d5_tl
private theorem d5_l7_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 7 d5_l7 = true := checkDesubChildren_cons_of d6_ok d5_tl_ok
private def d16 : DesubTree := (DG 1 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 6) d16 = true := rfl
private def d5_l6 : List DesubTree := d16 :: d5_l7
private theorem d5_l6_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 6 d5_l6 = true := checkDesubChildren_cons_of d16_ok d5_l7_ok
private def d17 : DesubTree := (DG 1 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 5) d17 = true := rfl
private def d5_l5 : List DesubTree := d17 :: d5_l6
private theorem d5_l5_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 5 d5_l5 = true := checkDesubChildren_cons_of d17_ok d5_l6_ok
private def d18_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) 2 F 4 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 5 d19_tl = true := rfl
private def d20 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) d20 = true := rfl
private def d19_l4 : List DesubTree := d20 :: d19_tl
private theorem d19_l4_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 4 d19_l4 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 0 0)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 3) d21 = true := rfl
private def d19_l3 : List DesubTree := d21 :: d19_l4
private theorem d19_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 3 d19_l3 = true := checkDesubChildren_cons_of d21_ok d19_l4_ok
private def d22 : DesubTree := (DG 0 0)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 2) d22 = true := rfl
private def d19_l2 : List DesubTree := d22 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 2 d19_l2 = true := checkDesubChildren_cons_of d22_ok d19_l3_ok
private def d23 : DesubTree := (DG 0 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 1) d23 = true := rfl
private def d19_l1 : List DesubTree := d23 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 1 d19_l1 = true := checkDesubChildren_cons_of d23_ok d19_l2_ok
private def d24 : DesubTree := (DG 0 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_544 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 0) d24 = true := rfl
private def d19_l0 : List DesubTree := d24 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 0 d19_l0 = true := checkDesubChildren_cons_of d24_ok d19_l1_ok
private def d19 : DesubTree := BS 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 3) d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def d18_l3 : List DesubTree := d19 :: d18_tl
private theorem d18_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) 2 F 3 d18_l3 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d25 : DesubTree := (DG 5 1)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 2) d25 = true := rfl
private def d18_l2 : List DesubTree := d25 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) 2 F 2 d18_l2 = true := checkDesubChildren_cons_of d25_ok d18_l3_ok
private def d26 : DesubTree := (DG 5 1)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 1) d26 = true := rfl
private def d18_l1 : List DesubTree := d26 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) 2 F 1 d18_l1 = true := checkDesubChildren_cons_of d26_ok d18_l2_ok
private def d27 : DesubTree := (DG 5 1)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_544 (((A0.setP 0 3).setS 1 4).setP 2 0) d27 = true := rfl
private def d18_l0 : List DesubTree := d27 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) 2 F 0 d18_l0 = true := checkDesubChildren_cons_of d27_ok d18_l1_ok
private def d18 : DesubTree := BP 2 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 4) d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def d5_l4 : List DesubTree := d18 :: d5_l5
private theorem d5_l4_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 4 d5_l4 = true := checkDesubChildren_cons_of d18_ok d5_l5_ok
private def d28 : DesubTree := (DG 1 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 3) d28 = true := rfl
private def d5_l3 : List DesubTree := d28 :: d5_l4
private theorem d5_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 3 d5_l3 = true := checkDesubChildren_cons_of d28_ok d5_l4_ok
private def d29 : DesubTree := (DG 1 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 2) d29 = true := rfl
private def d5_l2 : List DesubTree := d29 :: d5_l3
private theorem d5_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 2 d5_l2 = true := checkDesubChildren_cons_of d29_ok d5_l3_ok
private def d30 : DesubTree := (DG 1 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 1) d30 = true := rfl
private def d5_l1 : List DesubTree := d30 :: d5_l2
private theorem d5_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 1 d5_l1 = true := checkDesubChildren_cons_of d30_ok d5_l2_ok
private def d31 : DesubTree := (DG 1 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 3).setS 1 0) d31 = true := rfl
private def d5_l0 : List DesubTree := d31 :: d5_l1
private theorem d5_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 3) 1 T 0 d5_l0 = true := checkDesubChildren_cons_of d31_ok d5_l1_ok
private def d5 : DesubTree := BS 1 d5_l0
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 3) d5 = true := checkDesubTree_branchS_of rfl d5_l0_ok
private def d0_l3 : List DesubTree := d5 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d5_ok d0_l4_ok
private def d32_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d32_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 6 d32_tl = true := rfl
private def d33 : DesubTree := (DG 1 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 5) d33 = true := rfl
private def d32_l5 : List DesubTree := d33 :: d32_tl
private theorem d32_l5_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 5 d32_l5 = true := checkDesubChildren_cons_of d33_ok d32_tl_ok
private def d34 : DesubTree := (DG 1 0)
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 4) d34 = true := rfl
private def d32_l4 : List DesubTree := d34 :: d32_l5
private theorem d32_l4_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 4 d32_l4 = true := checkDesubChildren_cons_of d34_ok d32_l5_ok
private def d35 : DesubTree := (DG 1 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 3) d35 = true := rfl
private def d32_l3 : List DesubTree := d35 :: d32_l4
private theorem d32_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 3 d32_l3 = true := checkDesubChildren_cons_of d35_ok d32_l4_ok
private def d36 : DesubTree := (DG 1 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 2) d36 = true := rfl
private def d32_l2 : List DesubTree := d36 :: d32_l3
private theorem d32_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 2 d32_l2 = true := checkDesubChildren_cons_of d36_ok d32_l3_ok
private def d37 : DesubTree := (DG 1 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 1) d37 = true := rfl
private def d32_l1 : List DesubTree := d37 :: d32_l2
private theorem d32_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 1 d32_l1 = true := checkDesubChildren_cons_of d37_ok d32_l2_ok
private def d38 : DesubTree := (DG 1 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 2).setS 1 0) d38 = true := rfl
private def d32_l0 : List DesubTree := d38 :: d32_l1
private theorem d32_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 2) 1 T 0 d32_l0 = true := checkDesubChildren_cons_of d38_ok d32_l1_ok
private def d32 : DesubTree := BS 1 d32_l0
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 2) d32 = true := checkDesubTree_branchS_of rfl d32_l0_ok
private def d0_l2 : List DesubTree := d32 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d32_ok d0_l3_ok
private def d39_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d39_tl_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 1) 1 T 4 d39_tl = true := rfl
private def d40 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 1).setS 1 3) d40 = true := rfl
private def d39_l3 : List DesubTree := d40 :: d39_tl
private theorem d39_l3_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 1) 1 T 3 d39_l3 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d41 : DesubTree := (DG 1 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 1).setS 1 2) d41 = true := rfl
private def d39_l2 : List DesubTree := d41 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 1) 1 T 2 d39_l2 = true := checkDesubChildren_cons_of d41_ok d39_l3_ok
private def d42 : DesubTree := (DG 1 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 1).setS 1 1) d42 = true := rfl
private def d39_l1 : List DesubTree := d42 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 1) 1 T 1 d39_l1 = true := checkDesubChildren_cons_of d42_ok d39_l2_ok
private def d43 : DesubTree := (DG 1 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_544 ((A0.setP 0 1).setS 1 0) d43 = true := rfl
private def d39_l0 : List DesubTree := d43 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 (A0.setP 0 1) 1 T 0 d39_l0 = true := checkDesubChildren_cons_of d43_ok d39_l1_ok
private def d39 : DesubTree := BS 1 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 1) d39 = true := checkDesubTree_branchS_of rfl d39_l0_ok
private def d0_l1 : List DesubTree := d39 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d39_ok d0_l2_ok
private def d44 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_544 (A0.setP 0 0) d44 = true := rfl
private def d0_l0 : List DesubTree := d44 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_544 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d44_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_544 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_544_ok : ∃ st mv, certSigmaS1Tbl.get 544 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_544) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_545 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 7)
private def d45_tl : List DesubTree := []
private theorem d45_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 9 d45_tl = true := rfl
private def d46_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d46_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 7 d46_tl = true := rfl
private def d47_tl : List DesubTree := []
private theorem d47_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 9 d47_tl = true := rfl
private def d48_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 7 d48_tl = true := rfl
private def d49 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 631 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 632 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) d49 = true := rfl
private def d48_l6 : List DesubTree := d49 :: d48_tl
private theorem d48_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 6 d48_l6 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d50 : DesubTree := (DG 0 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 5) d50 = true := rfl
private def d48_l5 : List DesubTree := d50 :: d48_l6
private theorem d48_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 5 d48_l5 = true := checkDesubChildren_cons_of d50_ok d48_l6_ok
private def d51 : DesubTree := (DG 0 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 4) d51 = true := rfl
private def d48_l4 : List DesubTree := d51 :: d48_l5
private theorem d48_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 4 d48_l4 = true := checkDesubChildren_cons_of d51_ok d48_l5_ok
private def d52 : DesubTree := (DG 0 0)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 3) d52 = true := rfl
private def d48_l3 : List DesubTree := d52 :: d48_l4
private theorem d48_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 3 d48_l3 = true := checkDesubChildren_cons_of d52_ok d48_l4_ok
private def d53 : DesubTree := (DG 0 0)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 2) d53 = true := rfl
private def d48_l2 : List DesubTree := d53 :: d48_l3
private theorem d48_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 2 d48_l2 = true := checkDesubChildren_cons_of d53_ok d48_l3_ok
private def d54 : DesubTree := (DG 0 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 1) d54 = true := rfl
private def d48_l1 : List DesubTree := d54 :: d48_l2
private theorem d48_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 1 d48_l1 = true := checkDesubChildren_cons_of d54_ok d48_l2_ok
private def d55 : DesubTree := (DG 0 0)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 0) d55 = true := rfl
private def d48_l0 : List DesubTree := d55 :: d48_l1
private theorem d48_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 0 d48_l0 = true := checkDesubChildren_cons_of d55_ok d48_l1_ok
private def d48 : DesubTree := BS 0 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 8) d48 = true := checkDesubTree_branchS_of rfl d48_l0_ok
private def d47_l8 : List DesubTree := d48 :: d47_tl
private theorem d47_l8_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 8 d47_l8 = true := checkDesubChildren_cons_of d48_ok d47_tl_ok
private def d56 : DesubTree := (DG 5 1)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 7) d56 = true := rfl
private def d47_l7 : List DesubTree := d56 :: d47_l8
private theorem d47_l7_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 7 d47_l7 = true := checkDesubChildren_cons_of d56_ok d47_l8_ok
private def d57 : DesubTree := (DG 5 1)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 6) d57 = true := rfl
private def d47_l6 : List DesubTree := d57 :: d47_l7
private theorem d47_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 6 d47_l6 = true := checkDesubChildren_cons_of d57_ok d47_l7_ok
private def d58_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d58_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 7 d58_tl = true := rfl
private def d59 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 630 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 631 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) d59 = true := rfl
private def d58_l6 : List DesubTree := d59 :: d58_tl
private theorem d58_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 6 d58_l6 = true := checkDesubChildren_cons_of d59_ok d58_tl_ok
private def d60 : DesubTree := (DG 0 0)
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 5) d60 = true := rfl
private def d58_l5 : List DesubTree := d60 :: d58_l6
private theorem d58_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 5 d58_l5 = true := checkDesubChildren_cons_of d60_ok d58_l6_ok
private def d61 : DesubTree := (DG 0 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 4) d61 = true := rfl
private def d58_l4 : List DesubTree := d61 :: d58_l5
private theorem d58_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 4 d58_l4 = true := checkDesubChildren_cons_of d61_ok d58_l5_ok
private def d62 : DesubTree := (DG 0 0)
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 3) d62 = true := rfl
private def d58_l3 : List DesubTree := d62 :: d58_l4
private theorem d58_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 3 d58_l3 = true := checkDesubChildren_cons_of d62_ok d58_l4_ok
private def d63 : DesubTree := (DG 0 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 2) d63 = true := rfl
private def d58_l2 : List DesubTree := d63 :: d58_l3
private theorem d58_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 2 d58_l2 = true := checkDesubChildren_cons_of d63_ok d58_l3_ok
private def d64 : DesubTree := (DG 0 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 1) d64 = true := rfl
private def d58_l1 : List DesubTree := d64 :: d58_l2
private theorem d58_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 1 d58_l1 = true := checkDesubChildren_cons_of d64_ok d58_l2_ok
private def d65 : DesubTree := (DG 0 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 0) d65 = true := rfl
private def d58_l0 : List DesubTree := d65 :: d58_l1
private theorem d58_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 0 d58_l0 = true := checkDesubChildren_cons_of d65_ok d58_l1_ok
private def d58 : DesubTree := BS 0 d58_l0
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 5) d58 = true := checkDesubTree_branchS_of rfl d58_l0_ok
private def d47_l5 : List DesubTree := d58 :: d47_l6
private theorem d47_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 5 d47_l5 = true := checkDesubChildren_cons_of d58_ok d47_l6_ok
private def d66 : DesubTree := (DG 5 1)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 4) d66 = true := rfl
private def d47_l4 : List DesubTree := d66 :: d47_l5
private theorem d47_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 4 d47_l4 = true := checkDesubChildren_cons_of d66_ok d47_l5_ok
private def d67 : DesubTree := (DG 5 1)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 3) d67 = true := rfl
private def d47_l3 : List DesubTree := d67 :: d47_l4
private theorem d47_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 3 d47_l3 = true := checkDesubChildren_cons_of d67_ok d47_l4_ok
private def d68 : DesubTree := (DG 5 1)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 2) d68 = true := rfl
private def d47_l2 : List DesubTree := d68 :: d47_l3
private theorem d47_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 2 d47_l2 = true := checkDesubChildren_cons_of d68_ok d47_l3_ok
private def d69 : DesubTree := (DG 5 1)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 1) d69 = true := rfl
private def d47_l1 : List DesubTree := d69 :: d47_l2
private theorem d47_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 1 d47_l1 = true := checkDesubChildren_cons_of d69_ok d47_l2_ok
private def d70 : DesubTree := (DG 5 1)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 8).setS 1 6).setP 2 0) d70 = true := rfl
private def d47_l0 : List DesubTree := d70 :: d47_l1
private theorem d47_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) 2 F 0 d47_l0 = true := checkDesubChildren_cons_of d70_ok d47_l1_ok
private def d47 : DesubTree := BP 2 d47_l0
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 6) d47 = true := checkDesubTree_branchP_of rfl d47_l0_ok
private def d46_l6 : List DesubTree := d47 :: d46_tl
private theorem d46_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 6 d46_l6 = true := checkDesubChildren_cons_of d47_ok d46_tl_ok
private def d71 : DesubTree := (DG 1 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 5) d71 = true := rfl
private def d46_l5 : List DesubTree := d71 :: d46_l6
private theorem d46_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 5 d46_l5 = true := checkDesubChildren_cons_of d71_ok d46_l6_ok
private def d72 : DesubTree := (DG 1 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 4) d72 = true := rfl
private def d46_l4 : List DesubTree := d72 :: d46_l5
private theorem d46_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 4 d46_l4 = true := checkDesubChildren_cons_of d72_ok d46_l5_ok
private def d73 : DesubTree := (DG 1 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 3) d73 = true := rfl
private def d46_l3 : List DesubTree := d73 :: d46_l4
private theorem d46_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 3 d46_l3 = true := checkDesubChildren_cons_of d73_ok d46_l4_ok
private def d74 : DesubTree := (DG 1 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 2) d74 = true := rfl
private def d46_l2 : List DesubTree := d74 :: d46_l3
private theorem d46_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 2 d46_l2 = true := checkDesubChildren_cons_of d74_ok d46_l3_ok
private def d75 : DesubTree := (DG 1 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 1) d75 = true := rfl
private def d46_l1 : List DesubTree := d75 :: d46_l2
private theorem d46_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 1 d46_l1 = true := checkDesubChildren_cons_of d75_ok d46_l2_ok
private def d76 : DesubTree := (DG 1 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 8).setS 1 0) d76 = true := rfl
private def d46_l0 : List DesubTree := d76 :: d46_l1
private theorem d46_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 8) 1 T 0 d46_l0 = true := checkDesubChildren_cons_of d76_ok d46_l1_ok
private def d46 : DesubTree := BS 1 d46_l0
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 8) d46 = true := checkDesubTree_branchS_of rfl d46_l0_ok
private def d45_l8 : List DesubTree := d46 :: d45_tl
private theorem d45_l8_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 8 d45_l8 = true := checkDesubChildren_cons_of d46_ok d45_tl_ok
private def d77 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 7) d77 = true := rfl
private def d45_l7 : List DesubTree := d77 :: d45_l8
private theorem d45_l7_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 7 d45_l7 = true := checkDesubChildren_cons_of d77_ok d45_l8_ok
private def d78 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 6) d78 = true := rfl
private def d45_l6 : List DesubTree := d78 :: d45_l7
private theorem d45_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 6 d45_l6 = true := checkDesubChildren_cons_of d78_ok d45_l7_ok
private def d79_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d79_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 7 d79_tl = true := rfl
private def d80_tl : List DesubTree := []
private theorem d80_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 9 d80_tl = true := rfl
private def d81_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 7 d81_tl = true := rfl
private def d82 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 630 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 631 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) d82 = true := rfl
private def d81_l6 : List DesubTree := d82 :: d81_tl
private theorem d81_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 6 d81_l6 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d83 : DesubTree := (DG 0 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 5) d83 = true := rfl
private def d81_l5 : List DesubTree := d83 :: d81_l6
private theorem d81_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 5 d81_l5 = true := checkDesubChildren_cons_of d83_ok d81_l6_ok
private def d84 : DesubTree := (DG 0 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 4) d84 = true := rfl
private def d81_l4 : List DesubTree := d84 :: d81_l5
private theorem d81_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 4 d81_l4 = true := checkDesubChildren_cons_of d84_ok d81_l5_ok
private def d85 : DesubTree := (DG 0 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 3) d85 = true := rfl
private def d81_l3 : List DesubTree := d85 :: d81_l4
private theorem d81_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 3 d81_l3 = true := checkDesubChildren_cons_of d85_ok d81_l4_ok
private def d86 : DesubTree := (DG 0 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 2) d86 = true := rfl
private def d81_l2 : List DesubTree := d86 :: d81_l3
private theorem d81_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 2 d81_l2 = true := checkDesubChildren_cons_of d86_ok d81_l3_ok
private def d87 : DesubTree := (DG 0 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 1) d87 = true := rfl
private def d81_l1 : List DesubTree := d87 :: d81_l2
private theorem d81_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 1 d81_l1 = true := checkDesubChildren_cons_of d87_ok d81_l2_ok
private def d88 : DesubTree := (DG 0 0)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 0) d88 = true := rfl
private def d81_l0 : List DesubTree := d88 :: d81_l1
private theorem d81_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 0 d81_l0 = true := checkDesubChildren_cons_of d88_ok d81_l1_ok
private def d81 : DesubTree := BS 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 8) d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private def d80_l8 : List DesubTree := d81 :: d80_tl
private theorem d80_l8_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 8 d80_l8 = true := checkDesubChildren_cons_of d81_ok d80_tl_ok
private def d89 : DesubTree := (DG 5 1)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 7) d89 = true := rfl
private def d80_l7 : List DesubTree := d89 :: d80_l8
private theorem d80_l7_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 7 d80_l7 = true := checkDesubChildren_cons_of d89_ok d80_l8_ok
private def d90 : DesubTree := (DG 5 1)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 6) d90 = true := rfl
private def d80_l6 : List DesubTree := d90 :: d80_l7
private theorem d80_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 6 d80_l6 = true := checkDesubChildren_cons_of d90_ok d80_l7_ok
private def d91_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d91_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 7 d91_tl = true := rfl
private def d92 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 629 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 630 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) d92 = true := rfl
private def d91_l6 : List DesubTree := d92 :: d91_tl
private theorem d91_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 6 d91_l6 = true := checkDesubChildren_cons_of d92_ok d91_tl_ok
private def d93 : DesubTree := (DG 0 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 5) d93 = true := rfl
private def d91_l5 : List DesubTree := d93 :: d91_l6
private theorem d91_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 5 d91_l5 = true := checkDesubChildren_cons_of d93_ok d91_l6_ok
private def d94 : DesubTree := (DG 0 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 4) d94 = true := rfl
private def d91_l4 : List DesubTree := d94 :: d91_l5
private theorem d91_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 4 d91_l4 = true := checkDesubChildren_cons_of d94_ok d91_l5_ok
private def d95 : DesubTree := (DG 0 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 3) d95 = true := rfl
private def d91_l3 : List DesubTree := d95 :: d91_l4
private theorem d91_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 3 d91_l3 = true := checkDesubChildren_cons_of d95_ok d91_l4_ok
private def d96 : DesubTree := (DG 0 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 2) d96 = true := rfl
private def d91_l2 : List DesubTree := d96 :: d91_l3
private theorem d91_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 2 d91_l2 = true := checkDesubChildren_cons_of d96_ok d91_l3_ok
private def d97 : DesubTree := (DG 0 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 1) d97 = true := rfl
private def d91_l1 : List DesubTree := d97 :: d91_l2
private theorem d91_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 1 d91_l1 = true := checkDesubChildren_cons_of d97_ok d91_l2_ok
private def d98 : DesubTree := (DG 0 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_545 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 0) d98 = true := rfl
private def d91_l0 : List DesubTree := d98 :: d91_l1
private theorem d91_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 0 d91_l0 = true := checkDesubChildren_cons_of d98_ok d91_l1_ok
private def d91 : DesubTree := BS 0 d91_l0
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 5) d91 = true := checkDesubTree_branchS_of rfl d91_l0_ok
private def d80_l5 : List DesubTree := d91 :: d80_l6
private theorem d80_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 5 d80_l5 = true := checkDesubChildren_cons_of d91_ok d80_l6_ok
private def d99 : DesubTree := (DG 5 1)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 4) d99 = true := rfl
private def d80_l4 : List DesubTree := d99 :: d80_l5
private theorem d80_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 4 d80_l4 = true := checkDesubChildren_cons_of d99_ok d80_l5_ok
private def d100 : DesubTree := (DG 5 1)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 3) d100 = true := rfl
private def d80_l3 : List DesubTree := d100 :: d80_l4
private theorem d80_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 3 d80_l3 = true := checkDesubChildren_cons_of d100_ok d80_l4_ok
private def d101 : DesubTree := (DG 5 1)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 2) d101 = true := rfl
private def d80_l2 : List DesubTree := d101 :: d80_l3
private theorem d80_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 2 d80_l2 = true := checkDesubChildren_cons_of d101_ok d80_l3_ok
private def d102 : DesubTree := (DG 5 1)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 1) d102 = true := rfl
private def d80_l1 : List DesubTree := d102 :: d80_l2
private theorem d80_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 1 d80_l1 = true := checkDesubChildren_cons_of d102_ok d80_l2_ok
private def d103 : DesubTree := (DG 5 1)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_545 (((A0.setP 0 5).setS 1 6).setP 2 0) d103 = true := rfl
private def d80_l0 : List DesubTree := d103 :: d80_l1
private theorem d80_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) 2 F 0 d80_l0 = true := checkDesubChildren_cons_of d103_ok d80_l1_ok
private def d80 : DesubTree := BP 2 d80_l0
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 6) d80 = true := checkDesubTree_branchP_of rfl d80_l0_ok
private def d79_l6 : List DesubTree := d80 :: d79_tl
private theorem d79_l6_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 6 d79_l6 = true := checkDesubChildren_cons_of d80_ok d79_tl_ok
private def d104 : DesubTree := (DG 1 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 5) d104 = true := rfl
private def d79_l5 : List DesubTree := d104 :: d79_l6
private theorem d79_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 5 d79_l5 = true := checkDesubChildren_cons_of d104_ok d79_l6_ok
private def d105 : DesubTree := (DG 1 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 4) d105 = true := rfl
private def d79_l4 : List DesubTree := d105 :: d79_l5
private theorem d79_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 4 d79_l4 = true := checkDesubChildren_cons_of d105_ok d79_l5_ok
private def d106 : DesubTree := (DG 1 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 3) d106 = true := rfl
private def d79_l3 : List DesubTree := d106 :: d79_l4
private theorem d79_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 3 d79_l3 = true := checkDesubChildren_cons_of d106_ok d79_l4_ok
private def d107 : DesubTree := (DG 1 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 2) d107 = true := rfl
private def d79_l2 : List DesubTree := d107 :: d79_l3
private theorem d79_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 2 d79_l2 = true := checkDesubChildren_cons_of d107_ok d79_l3_ok
private def d108 : DesubTree := (DG 1 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 1) d108 = true := rfl
private def d79_l1 : List DesubTree := d108 :: d79_l2
private theorem d79_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 1 d79_l1 = true := checkDesubChildren_cons_of d108_ok d79_l2_ok
private def d109 : DesubTree := (DG 1 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 5).setS 1 0) d109 = true := rfl
private def d79_l0 : List DesubTree := d109 :: d79_l1
private theorem d79_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 5) 1 T 0 d79_l0 = true := checkDesubChildren_cons_of d109_ok d79_l1_ok
private def d79 : DesubTree := BS 1 d79_l0
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 5) d79 = true := checkDesubTree_branchS_of rfl d79_l0_ok
private def d45_l5 : List DesubTree := d79 :: d45_l6
private theorem d45_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 5 d45_l5 = true := checkDesubChildren_cons_of d79_ok d45_l6_ok
private def d110 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 4) d110 = true := rfl
private def d45_l4 : List DesubTree := d110 :: d45_l5
private theorem d45_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 4 d45_l4 = true := checkDesubChildren_cons_of d110_ok d45_l5_ok
private def d111_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d111_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 5 d111_tl = true := rfl
private def d112 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 3).setS 1 4) d112 = true := rfl
private def d111_l4 : List DesubTree := d112 :: d111_tl
private theorem d111_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 4 d111_l4 = true := checkDesubChildren_cons_of d112_ok d111_tl_ok
private def d113 : DesubTree := (DG 1 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 3).setS 1 3) d113 = true := rfl
private def d111_l3 : List DesubTree := d113 :: d111_l4
private theorem d111_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 3 d111_l3 = true := checkDesubChildren_cons_of d113_ok d111_l4_ok
private def d114 : DesubTree := (DG 1 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 3).setS 1 2) d114 = true := rfl
private def d111_l2 : List DesubTree := d114 :: d111_l3
private theorem d111_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 2 d111_l2 = true := checkDesubChildren_cons_of d114_ok d111_l3_ok
private def d115 : DesubTree := (DG 1 0)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 3).setS 1 1) d115 = true := rfl
private def d111_l1 : List DesubTree := d115 :: d111_l2
private theorem d111_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 1 d111_l1 = true := checkDesubChildren_cons_of d115_ok d111_l2_ok
private def d116 : DesubTree := (DG 1 0)
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 3).setS 1 0) d116 = true := rfl
private def d111_l0 : List DesubTree := d116 :: d111_l1
private theorem d111_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 3) 1 T 0 d111_l0 = true := checkDesubChildren_cons_of d116_ok d111_l1_ok
private def d111 : DesubTree := BS 1 d111_l0
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 3) d111 = true := checkDesubTree_branchS_of rfl d111_l0_ok
private def d45_l3 : List DesubTree := d111 :: d45_l4
private theorem d45_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 3 d45_l3 = true := checkDesubChildren_cons_of d111_ok d45_l4_ok
private def d117_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 6 d117_tl = true := rfl
private def d118 : DesubTree := (DG 1 0)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 5) d118 = true := rfl
private def d117_l5 : List DesubTree := d118 :: d117_tl
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 5 d117_l5 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DG 1 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 4) d119 = true := rfl
private def d117_l4 : List DesubTree := d119 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 4 d117_l4 = true := checkDesubChildren_cons_of d119_ok d117_l5_ok
private def d120 : DesubTree := (DG 1 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 3) d120 = true := rfl
private def d117_l3 : List DesubTree := d120 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 3 d117_l3 = true := checkDesubChildren_cons_of d120_ok d117_l4_ok
private def d121 : DesubTree := (DG 1 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 2) d121 = true := rfl
private def d117_l2 : List DesubTree := d121 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 2 d117_l2 = true := checkDesubChildren_cons_of d121_ok d117_l3_ok
private def d122 : DesubTree := (DG 1 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 1) d122 = true := rfl
private def d117_l1 : List DesubTree := d122 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 1 d117_l1 = true := checkDesubChildren_cons_of d122_ok d117_l2_ok
private def d123 : DesubTree := (DG 1 0)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 2).setS 1 0) d123 = true := rfl
private def d117_l0 : List DesubTree := d123 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 2) 1 T 0 d117_l0 = true := checkDesubChildren_cons_of d123_ok d117_l1_ok
private def d117 : DesubTree := BS 1 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 2) d117 = true := checkDesubTree_branchS_of rfl d117_l0_ok
private def d45_l2 : List DesubTree := d117 :: d45_l3
private theorem d45_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 2 d45_l2 = true := checkDesubChildren_cons_of d117_ok d45_l3_ok
private def d124_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 1) 1 T 4 d124_tl = true := rfl
private def d125 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 1).setS 1 3) d125 = true := rfl
private def d124_l3 : List DesubTree := d125 :: d124_tl
private theorem d124_l3_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 1) 1 T 3 d124_l3 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d126 : DesubTree := (DG 1 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 1).setS 1 2) d126 = true := rfl
private def d124_l2 : List DesubTree := d126 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 1) 1 T 2 d124_l2 = true := checkDesubChildren_cons_of d126_ok d124_l3_ok
private def d127 : DesubTree := (DG 1 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 1).setS 1 1) d127 = true := rfl
private def d124_l1 : List DesubTree := d127 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 1) 1 T 1 d124_l1 = true := checkDesubChildren_cons_of d127_ok d124_l2_ok
private def d128 : DesubTree := (DG 1 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_545 ((A0.setP 0 1).setS 1 0) d128 = true := rfl
private def d124_l0 : List DesubTree := d128 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 (A0.setP 0 1) 1 T 0 d124_l0 = true := checkDesubChildren_cons_of d128_ok d124_l1_ok
private def d124 : DesubTree := BS 1 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 1) d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def d45_l1 : List DesubTree := d124 :: d45_l2
private theorem d45_l1_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 1 d45_l1 = true := checkDesubChildren_cons_of d124_ok d45_l2_ok
private def d129 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_545 (A0.setP 0 0) d129 = true := rfl
private def d45_l0 : List DesubTree := d129 :: d45_l1
private theorem d45_l0_ok : checkDesubChildren certSigmaS1Tbl st_545 A0 0 F 0 d45_l0 = true := checkDesubChildren_cons_of d129_ok d45_l1_ok
private def d45 : DesubTree := BP 0 d45_l0
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_545 A0 d45 = true := checkDesubTree_branchP_of rfl d45_l0_ok
private theorem st_545_ok : ∃ st mv, certSigmaS1Tbl.get 545 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_545) (mv := MD d45) rfl (checkSigmaMove_desub_of rfl d45_ok)

private def st_546 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 7)
private def d130_tl : List DesubTree := []
private theorem d130_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 9 d130_tl = true := rfl
private def d131_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d131_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 7 d131_tl = true := rfl
private def d132_tl : List DesubTree := [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 633 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d132_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 6 d132_tl = true := rfl
private def d133 : DesubTree := (BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 5) d133 = true := rfl
private def d132_l5 : List DesubTree := d133 :: d132_tl
private theorem d132_l5_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 5 d132_l5 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d134 : DesubTree := (DG 5 1)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 4) d134 = true := rfl
private def d132_l4 : List DesubTree := d134 :: d132_l5
private theorem d132_l4_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 4 d132_l4 = true := checkDesubChildren_cons_of d134_ok d132_l5_ok
private def d135 : DesubTree := (DG 5 1)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 3) d135 = true := rfl
private def d132_l3 : List DesubTree := d135 :: d132_l4
private theorem d132_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 3 d132_l3 = true := checkDesubChildren_cons_of d135_ok d132_l4_ok
private def d136 : DesubTree := (DG 5 1)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 2) d136 = true := rfl
private def d132_l2 : List DesubTree := d136 :: d132_l3
private theorem d132_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 2 d132_l2 = true := checkDesubChildren_cons_of d136_ok d132_l3_ok
private def d137 : DesubTree := (DG 5 1)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 1) d137 = true := rfl
private def d132_l1 : List DesubTree := d137 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 1 d132_l1 = true := checkDesubChildren_cons_of d137_ok d132_l2_ok
private def d138 : DesubTree := (DG 5 1)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_546 (((A0.setP 0 8).setS 1 6).setP 2 0) d138 = true := rfl
private def d132_l0 : List DesubTree := d138 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) 2 F 0 d132_l0 = true := checkDesubChildren_cons_of d138_ok d132_l1_ok
private def d132 : DesubTree := BP 2 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 6) d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private def d131_l6 : List DesubTree := d132 :: d131_tl
private theorem d131_l6_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 6 d131_l6 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d139 : DesubTree := (DG 1 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 5) d139 = true := rfl
private def d131_l5 : List DesubTree := d139 :: d131_l6
private theorem d131_l5_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 5 d131_l5 = true := checkDesubChildren_cons_of d139_ok d131_l6_ok
private def d140 : DesubTree := (DG 1 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 4) d140 = true := rfl
private def d131_l4 : List DesubTree := d140 :: d131_l5
private theorem d131_l4_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 4 d131_l4 = true := checkDesubChildren_cons_of d140_ok d131_l5_ok
private def d141 : DesubTree := (DG 1 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 3) d141 = true := rfl
private def d131_l3 : List DesubTree := d141 :: d131_l4
private theorem d131_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 3 d131_l3 = true := checkDesubChildren_cons_of d141_ok d131_l4_ok
private def d142 : DesubTree := (DG 1 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 2) d142 = true := rfl
private def d131_l2 : List DesubTree := d142 :: d131_l3
private theorem d131_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 2 d131_l2 = true := checkDesubChildren_cons_of d142_ok d131_l3_ok
private def d143 : DesubTree := (DG 1 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 1) d143 = true := rfl
private def d131_l1 : List DesubTree := d143 :: d131_l2
private theorem d131_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 1 d131_l1 = true := checkDesubChildren_cons_of d143_ok d131_l2_ok
private def d144 : DesubTree := (DG 1 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 8).setS 1 0) d144 = true := rfl
private def d131_l0 : List DesubTree := d144 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 8) 1 T 0 d131_l0 = true := checkDesubChildren_cons_of d144_ok d131_l1_ok
private def d131 : DesubTree := BS 1 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 8) d131 = true := checkDesubTree_branchS_of rfl d131_l0_ok
private def d130_l8 : List DesubTree := d131 :: d130_tl
private theorem d130_l8_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 8 d130_l8 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d145 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 7) d145 = true := rfl
private def d130_l7 : List DesubTree := d145 :: d130_l8
private theorem d130_l7_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 7 d130_l7 = true := checkDesubChildren_cons_of d145_ok d130_l8_ok
private def d146 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 6) d146 = true := rfl
private def d130_l6 : List DesubTree := d146 :: d130_l7
private theorem d130_l6_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 6 d130_l6 = true := checkDesubChildren_cons_of d146_ok d130_l7_ok
private def d147 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 5) d147 = true := rfl
private def d130_l5 : List DesubTree := d147 :: d130_l6
private theorem d130_l5_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 5 d130_l5 = true := checkDesubChildren_cons_of d147_ok d130_l6_ok
private def d148 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 4) d148 = true := rfl
private def d130_l4 : List DesubTree := d148 :: d130_l5
private theorem d130_l4_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 4 d130_l4 = true := checkDesubChildren_cons_of d148_ok d130_l5_ok
private def d149_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d149_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 5 d149_tl = true := rfl
private def d150 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 3).setS 1 4) d150 = true := rfl
private def d149_l4 : List DesubTree := d150 :: d149_tl
private theorem d149_l4_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 4 d149_l4 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d151 : DesubTree := (DG 1 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 3).setS 1 3) d151 = true := rfl
private def d149_l3 : List DesubTree := d151 :: d149_l4
private theorem d149_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 3 d149_l3 = true := checkDesubChildren_cons_of d151_ok d149_l4_ok
private def d152 : DesubTree := (DG 1 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 3).setS 1 2) d152 = true := rfl
private def d149_l2 : List DesubTree := d152 :: d149_l3
private theorem d149_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 2 d149_l2 = true := checkDesubChildren_cons_of d152_ok d149_l3_ok
private def d153 : DesubTree := (DG 1 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 3).setS 1 1) d153 = true := rfl
private def d149_l1 : List DesubTree := d153 :: d149_l2
private theorem d149_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 1 d149_l1 = true := checkDesubChildren_cons_of d153_ok d149_l2_ok
private def d154 : DesubTree := (DG 1 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 3).setS 1 0) d154 = true := rfl
private def d149_l0 : List DesubTree := d154 :: d149_l1
private theorem d149_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 3) 1 T 0 d149_l0 = true := checkDesubChildren_cons_of d154_ok d149_l1_ok
private def d149 : DesubTree := BS 1 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 3) d149 = true := checkDesubTree_branchS_of rfl d149_l0_ok
private def d130_l3 : List DesubTree := d149 :: d130_l4
private theorem d130_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 3 d130_l3 = true := checkDesubChildren_cons_of d149_ok d130_l4_ok
private def d155_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d155_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 6 d155_tl = true := rfl
private def d156 : DesubTree := (DG 1 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 5) d156 = true := rfl
private def d155_l5 : List DesubTree := d156 :: d155_tl
private theorem d155_l5_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 5 d155_l5 = true := checkDesubChildren_cons_of d156_ok d155_tl_ok
private def d157 : DesubTree := (DG 1 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 4) d157 = true := rfl
private def d155_l4 : List DesubTree := d157 :: d155_l5
private theorem d155_l4_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 4 d155_l4 = true := checkDesubChildren_cons_of d157_ok d155_l5_ok
private def d158 : DesubTree := (DG 1 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 3) d158 = true := rfl
private def d155_l3 : List DesubTree := d158 :: d155_l4
private theorem d155_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 3 d155_l3 = true := checkDesubChildren_cons_of d158_ok d155_l4_ok
private def d159 : DesubTree := (DG 1 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 2) d159 = true := rfl
private def d155_l2 : List DesubTree := d159 :: d155_l3
private theorem d155_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 2 d155_l2 = true := checkDesubChildren_cons_of d159_ok d155_l3_ok
private def d160 : DesubTree := (DG 1 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 1) d160 = true := rfl
private def d155_l1 : List DesubTree := d160 :: d155_l2
private theorem d155_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 1 d155_l1 = true := checkDesubChildren_cons_of d160_ok d155_l2_ok
private def d161 : DesubTree := (DG 1 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 2).setS 1 0) d161 = true := rfl
private def d155_l0 : List DesubTree := d161 :: d155_l1
private theorem d155_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 2) 1 T 0 d155_l0 = true := checkDesubChildren_cons_of d161_ok d155_l1_ok
private def d155 : DesubTree := BS 1 d155_l0
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 2) d155 = true := checkDesubTree_branchS_of rfl d155_l0_ok
private def d130_l2 : List DesubTree := d155 :: d130_l3
private theorem d130_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 2 d130_l2 = true := checkDesubChildren_cons_of d155_ok d130_l3_ok
private def d162_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d162_tl_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 1) 1 T 4 d162_tl = true := rfl
private def d163 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 1).setS 1 3) d163 = true := rfl
private def d162_l3 : List DesubTree := d163 :: d162_tl
private theorem d162_l3_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 1) 1 T 3 d162_l3 = true := checkDesubChildren_cons_of d163_ok d162_tl_ok
private def d164 : DesubTree := (DG 1 0)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 1).setS 1 2) d164 = true := rfl
private def d162_l2 : List DesubTree := d164 :: d162_l3
private theorem d162_l2_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 1) 1 T 2 d162_l2 = true := checkDesubChildren_cons_of d164_ok d162_l3_ok
private def d165 : DesubTree := (DG 1 0)
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 1).setS 1 1) d165 = true := rfl
private def d162_l1 : List DesubTree := d165 :: d162_l2
private theorem d162_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 1) 1 T 1 d162_l1 = true := checkDesubChildren_cons_of d165_ok d162_l2_ok
private def d166 : DesubTree := (DG 1 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_546 ((A0.setP 0 1).setS 1 0) d166 = true := rfl
private def d162_l0 : List DesubTree := d166 :: d162_l1
private theorem d162_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 (A0.setP 0 1) 1 T 0 d162_l0 = true := checkDesubChildren_cons_of d166_ok d162_l1_ok
private def d162 : DesubTree := BS 1 d162_l0
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 1) d162 = true := checkDesubTree_branchS_of rfl d162_l0_ok
private def d130_l1 : List DesubTree := d162 :: d130_l2
private theorem d130_l1_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 1 d130_l1 = true := checkDesubChildren_cons_of d162_ok d130_l2_ok
private def d167 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_546 (A0.setP 0 0) d167 = true := rfl
private def d130_l0 : List DesubTree := d167 :: d130_l1
private theorem d130_l0_ok : checkDesubChildren certSigmaS1Tbl st_546 A0 0 F 0 d130_l0 = true := checkDesubChildren_cons_of d167_ok d130_l1_ok
private def d130 : DesubTree := BP 0 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_546 A0 d130 = true := checkDesubTree_branchP_of rfl d130_l0_ok
private theorem st_546_ok : ∃ st mv, certSigmaS1Tbl.get 546 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_546) (mv := MD d130) rfl (checkSigmaMove_desub_of rfl d130_ok)

private def st_547 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 7)
private def d168_tl : List DesubTree := []
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 9 d168_tl = true := rfl
private def d169_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 7 d169_tl = true := rfl
private def d170_tl : List DesubTree := []
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 9 d170_tl = true := rfl
private def d171_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 7 d171_tl = true := rfl
private def d172 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 636 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 637 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 6) d172 = true := rfl
private def d171_l6 : List DesubTree := d172 :: d171_tl
private theorem d171_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 6 d171_l6 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d173 : DesubTree := (DG 0 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 5) d173 = true := rfl
private def d171_l5 : List DesubTree := d173 :: d171_l6
private theorem d171_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 5 d171_l5 = true := checkDesubChildren_cons_of d173_ok d171_l6_ok
private def d174 : DesubTree := (DG 0 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 4) d174 = true := rfl
private def d171_l4 : List DesubTree := d174 :: d171_l5
private theorem d171_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 4 d171_l4 = true := checkDesubChildren_cons_of d174_ok d171_l5_ok
private def d175 : DesubTree := (DG 0 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 3) d175 = true := rfl
private def d171_l3 : List DesubTree := d175 :: d171_l4
private theorem d171_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 3 d171_l3 = true := checkDesubChildren_cons_of d175_ok d171_l4_ok
private def d176 : DesubTree := (DG 0 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 2) d176 = true := rfl
private def d171_l2 : List DesubTree := d176 :: d171_l3
private theorem d171_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 2 d171_l2 = true := checkDesubChildren_cons_of d176_ok d171_l3_ok
private def d177 : DesubTree := (DG 0 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 1) d177 = true := rfl
private def d171_l1 : List DesubTree := d177 :: d171_l2
private theorem d171_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 1 d171_l1 = true := checkDesubChildren_cons_of d177_ok d171_l2_ok
private def d178 : DesubTree := (DG 0 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 8).setS 0 0) d178 = true := rfl
private def d171_l0 : List DesubTree := d178 :: d171_l1
private theorem d171_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) 0 T 0 d171_l0 = true := checkDesubChildren_cons_of d178_ok d171_l1_ok
private def d171 : DesubTree := BS 0 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 8) d171 = true := checkDesubTree_branchS_of rfl d171_l0_ok
private def d170_l8 : List DesubTree := d171 :: d170_tl
private theorem d170_l8_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 8 d170_l8 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d179 : DesubTree := (DG 5 1)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 7) d179 = true := rfl
private def d170_l7 : List DesubTree := d179 :: d170_l8
private theorem d170_l7_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 7 d170_l7 = true := checkDesubChildren_cons_of d179_ok d170_l8_ok
private def d180 : DesubTree := (DG 5 1)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 6) d180 = true := rfl
private def d170_l6 : List DesubTree := d180 :: d170_l7
private theorem d170_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 6 d170_l6 = true := checkDesubChildren_cons_of d180_ok d170_l7_ok
private def d181_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 7 d181_tl = true := rfl
private def d182 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 635 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 636 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 6) d182 = true := rfl
private def d181_l6 : List DesubTree := d182 :: d181_tl
private theorem d181_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 6 d181_l6 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d183 : DesubTree := (DG 0 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 5) d183 = true := rfl
private def d181_l5 : List DesubTree := d183 :: d181_l6
private theorem d181_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 5 d181_l5 = true := checkDesubChildren_cons_of d183_ok d181_l6_ok
private def d184 : DesubTree := (DG 0 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 4) d184 = true := rfl
private def d181_l4 : List DesubTree := d184 :: d181_l5
private theorem d181_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 4 d181_l4 = true := checkDesubChildren_cons_of d184_ok d181_l5_ok
private def d185 : DesubTree := (DG 0 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 3) d185 = true := rfl
private def d181_l3 : List DesubTree := d185 :: d181_l4
private theorem d181_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 3 d181_l3 = true := checkDesubChildren_cons_of d185_ok d181_l4_ok
private def d186 : DesubTree := (DG 0 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 2) d186 = true := rfl
private def d181_l2 : List DesubTree := d186 :: d181_l3
private theorem d181_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 2 d181_l2 = true := checkDesubChildren_cons_of d186_ok d181_l3_ok
private def d187 : DesubTree := (DG 0 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 1) d187 = true := rfl
private def d181_l1 : List DesubTree := d187 :: d181_l2
private theorem d181_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 1 d181_l1 = true := checkDesubChildren_cons_of d187_ok d181_l2_ok
private def d188 : DesubTree := (DG 0 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 8).setS 1 6).setP 2 5).setS 0 0) d188 = true := rfl
private def d181_l0 : List DesubTree := d188 :: d181_l1
private theorem d181_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) 0 T 0 d181_l0 = true := checkDesubChildren_cons_of d188_ok d181_l1_ok
private def d181 : DesubTree := BS 0 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 5) d181 = true := checkDesubTree_branchS_of rfl d181_l0_ok
private def d170_l5 : List DesubTree := d181 :: d170_l6
private theorem d170_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 5 d170_l5 = true := checkDesubChildren_cons_of d181_ok d170_l6_ok
private def d189 : DesubTree := (DG 5 1)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 4) d189 = true := rfl
private def d170_l4 : List DesubTree := d189 :: d170_l5
private theorem d170_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 4 d170_l4 = true := checkDesubChildren_cons_of d189_ok d170_l5_ok
private def d190 : DesubTree := (DG 5 1)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 3) d190 = true := rfl
private def d170_l3 : List DesubTree := d190 :: d170_l4
private theorem d170_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 3 d170_l3 = true := checkDesubChildren_cons_of d190_ok d170_l4_ok
private def d191 : DesubTree := (DG 5 1)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 2) d191 = true := rfl
private def d170_l2 : List DesubTree := d191 :: d170_l3
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 2 d170_l2 = true := checkDesubChildren_cons_of d191_ok d170_l3_ok
private def d192 : DesubTree := (DG 5 1)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 1) d192 = true := rfl
private def d170_l1 : List DesubTree := d192 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 1 d170_l1 = true := checkDesubChildren_cons_of d192_ok d170_l2_ok
private def d193 : DesubTree := (DG 5 1)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 8).setS 1 6).setP 2 0) d193 = true := rfl
private def d170_l0 : List DesubTree := d193 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) 2 F 0 d170_l0 = true := checkDesubChildren_cons_of d193_ok d170_l1_ok
private def d170 : DesubTree := BP 2 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 6) d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private def d169_l6 : List DesubTree := d170 :: d169_tl
private theorem d169_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 6 d169_l6 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d194 : DesubTree := (DG 1 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 5) d194 = true := rfl
private def d169_l5 : List DesubTree := d194 :: d169_l6
private theorem d169_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 5 d169_l5 = true := checkDesubChildren_cons_of d194_ok d169_l6_ok
private def d195 : DesubTree := (DG 1 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 4) d195 = true := rfl
private def d169_l4 : List DesubTree := d195 :: d169_l5
private theorem d169_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 4 d169_l4 = true := checkDesubChildren_cons_of d195_ok d169_l5_ok
private def d196 : DesubTree := (DG 1 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 3) d196 = true := rfl
private def d169_l3 : List DesubTree := d196 :: d169_l4
private theorem d169_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 3 d169_l3 = true := checkDesubChildren_cons_of d196_ok d169_l4_ok
private def d197 : DesubTree := (DG 1 0)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 2) d197 = true := rfl
private def d169_l2 : List DesubTree := d197 :: d169_l3
private theorem d169_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 2 d169_l2 = true := checkDesubChildren_cons_of d197_ok d169_l3_ok
private def d198 : DesubTree := (DG 1 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 1) d198 = true := rfl
private def d169_l1 : List DesubTree := d198 :: d169_l2
private theorem d169_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 1 d169_l1 = true := checkDesubChildren_cons_of d198_ok d169_l2_ok
private def d199 : DesubTree := (DG 1 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 8).setS 1 0) d199 = true := rfl
private def d169_l0 : List DesubTree := d199 :: d169_l1
private theorem d169_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 8) 1 T 0 d169_l0 = true := checkDesubChildren_cons_of d199_ok d169_l1_ok
private def d169 : DesubTree := BS 1 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 8) d169 = true := checkDesubTree_branchS_of rfl d169_l0_ok
private def d168_l8 : List DesubTree := d169 :: d168_tl
private theorem d168_l8_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 8 d168_l8 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d200 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 7) d200 = true := rfl
private def d168_l7 : List DesubTree := d200 :: d168_l8
private theorem d168_l7_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 7 d168_l7 = true := checkDesubChildren_cons_of d200_ok d168_l8_ok
private def d201 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 6) d201 = true := rfl
private def d168_l6 : List DesubTree := d201 :: d168_l7
private theorem d168_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 6 d168_l6 = true := checkDesubChildren_cons_of d201_ok d168_l7_ok
private def d202_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 7 d202_tl = true := rfl
private def d203_tl : List DesubTree := []
private theorem d203_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 9 d203_tl = true := rfl
private def d204_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d204_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 7 d204_tl = true := rfl
private def d205 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 635 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 636 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 6) d205 = true := rfl
private def d204_l6 : List DesubTree := d205 :: d204_tl
private theorem d204_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 6 d204_l6 = true := checkDesubChildren_cons_of d205_ok d204_tl_ok
private def d206 : DesubTree := (DG 0 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 5) d206 = true := rfl
private def d204_l5 : List DesubTree := d206 :: d204_l6
private theorem d204_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 5 d204_l5 = true := checkDesubChildren_cons_of d206_ok d204_l6_ok
private def d207 : DesubTree := (DG 0 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 4) d207 = true := rfl
private def d204_l4 : List DesubTree := d207 :: d204_l5
private theorem d204_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 4 d204_l4 = true := checkDesubChildren_cons_of d207_ok d204_l5_ok
private def d208 : DesubTree := (DG 0 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 3) d208 = true := rfl
private def d204_l3 : List DesubTree := d208 :: d204_l4
private theorem d204_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 3 d204_l3 = true := checkDesubChildren_cons_of d208_ok d204_l4_ok
private def d209 : DesubTree := (DG 0 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 2) d209 = true := rfl
private def d204_l2 : List DesubTree := d209 :: d204_l3
private theorem d204_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 2 d204_l2 = true := checkDesubChildren_cons_of d209_ok d204_l3_ok
private def d210 : DesubTree := (DG 0 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 1) d210 = true := rfl
private def d204_l1 : List DesubTree := d210 :: d204_l2
private theorem d204_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 1 d204_l1 = true := checkDesubChildren_cons_of d210_ok d204_l2_ok
private def d211 : DesubTree := (DG 0 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 8).setS 0 0) d211 = true := rfl
private def d204_l0 : List DesubTree := d211 :: d204_l1
private theorem d204_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) 0 T 0 d204_l0 = true := checkDesubChildren_cons_of d211_ok d204_l1_ok
private def d204 : DesubTree := BS 0 d204_l0
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 8) d204 = true := checkDesubTree_branchS_of rfl d204_l0_ok
private def d203_l8 : List DesubTree := d204 :: d203_tl
private theorem d203_l8_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 8 d203_l8 = true := checkDesubChildren_cons_of d204_ok d203_tl_ok
private def d212 : DesubTree := (DG 5 1)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 7) d212 = true := rfl
private def d203_l7 : List DesubTree := d212 :: d203_l8
private theorem d203_l7_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 7 d203_l7 = true := checkDesubChildren_cons_of d212_ok d203_l8_ok
private def d213 : DesubTree := (DG 5 1)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 6) d213 = true := rfl
private def d203_l6 : List DesubTree := d213 :: d203_l7
private theorem d203_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 6 d203_l6 = true := checkDesubChildren_cons_of d213_ok d203_l7_ok
private def d214_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d214_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 7 d214_tl = true := rfl
private def d215 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 634 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 635 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 6) d215 = true := rfl
private def d214_l6 : List DesubTree := d215 :: d214_tl
private theorem d214_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 6 d214_l6 = true := checkDesubChildren_cons_of d215_ok d214_tl_ok
private def d216 : DesubTree := (DG 0 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 5) d216 = true := rfl
private def d214_l5 : List DesubTree := d216 :: d214_l6
private theorem d214_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 5 d214_l5 = true := checkDesubChildren_cons_of d216_ok d214_l6_ok
private def d217 : DesubTree := (DG 0 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 4) d217 = true := rfl
private def d214_l4 : List DesubTree := d217 :: d214_l5
private theorem d214_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 4 d214_l4 = true := checkDesubChildren_cons_of d217_ok d214_l5_ok
private def d218 : DesubTree := (DG 0 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 3) d218 = true := rfl
private def d214_l3 : List DesubTree := d218 :: d214_l4
private theorem d214_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 3 d214_l3 = true := checkDesubChildren_cons_of d218_ok d214_l4_ok
private def d219 : DesubTree := (DG 0 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 2) d219 = true := rfl
private def d214_l2 : List DesubTree := d219 :: d214_l3
private theorem d214_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 2 d214_l2 = true := checkDesubChildren_cons_of d219_ok d214_l3_ok
private def d220 : DesubTree := (DG 0 0)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 1) d220 = true := rfl
private def d214_l1 : List DesubTree := d220 :: d214_l2
private theorem d214_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 1 d214_l1 = true := checkDesubChildren_cons_of d220_ok d214_l2_ok
private def d221 : DesubTree := (DG 0 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_547 ((((A0.setP 0 5).setS 1 6).setP 2 5).setS 0 0) d221 = true := rfl
private def d214_l0 : List DesubTree := d221 :: d214_l1
private theorem d214_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) 0 T 0 d214_l0 = true := checkDesubChildren_cons_of d221_ok d214_l1_ok
private def d214 : DesubTree := BS 0 d214_l0
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 5) d214 = true := checkDesubTree_branchS_of rfl d214_l0_ok
private def d203_l5 : List DesubTree := d214 :: d203_l6
private theorem d203_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 5 d203_l5 = true := checkDesubChildren_cons_of d214_ok d203_l6_ok
private def d222 : DesubTree := (DG 5 1)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 4) d222 = true := rfl
private def d203_l4 : List DesubTree := d222 :: d203_l5
private theorem d203_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 4 d203_l4 = true := checkDesubChildren_cons_of d222_ok d203_l5_ok
private def d223 : DesubTree := (DG 5 1)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 3) d223 = true := rfl
private def d203_l3 : List DesubTree := d223 :: d203_l4
private theorem d203_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 3 d203_l3 = true := checkDesubChildren_cons_of d223_ok d203_l4_ok
private def d224 : DesubTree := (DG 5 1)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 2) d224 = true := rfl
private def d203_l2 : List DesubTree := d224 :: d203_l3
private theorem d203_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 2 d203_l2 = true := checkDesubChildren_cons_of d224_ok d203_l3_ok
private def d225 : DesubTree := (DG 5 1)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 1) d225 = true := rfl
private def d203_l1 : List DesubTree := d225 :: d203_l2
private theorem d203_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 1 d203_l1 = true := checkDesubChildren_cons_of d225_ok d203_l2_ok
private def d226 : DesubTree := (DG 5 1)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_547 (((A0.setP 0 5).setS 1 6).setP 2 0) d226 = true := rfl
private def d203_l0 : List DesubTree := d226 :: d203_l1
private theorem d203_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) 2 F 0 d203_l0 = true := checkDesubChildren_cons_of d226_ok d203_l1_ok
private def d203 : DesubTree := BP 2 d203_l0
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 6) d203 = true := checkDesubTree_branchP_of rfl d203_l0_ok
private def d202_l6 : List DesubTree := d203 :: d202_tl
private theorem d202_l6_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 6 d202_l6 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d227 : DesubTree := (DG 1 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 5) d227 = true := rfl
private def d202_l5 : List DesubTree := d227 :: d202_l6
private theorem d202_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 5 d202_l5 = true := checkDesubChildren_cons_of d227_ok d202_l6_ok
private def d228 : DesubTree := (DG 1 0)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 4) d228 = true := rfl
private def d202_l4 : List DesubTree := d228 :: d202_l5
private theorem d202_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 4 d202_l4 = true := checkDesubChildren_cons_of d228_ok d202_l5_ok
private def d229 : DesubTree := (DG 1 0)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 3) d229 = true := rfl
private def d202_l3 : List DesubTree := d229 :: d202_l4
private theorem d202_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 3 d202_l3 = true := checkDesubChildren_cons_of d229_ok d202_l4_ok
private def d230 : DesubTree := (DG 1 0)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 2) d230 = true := rfl
private def d202_l2 : List DesubTree := d230 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 2 d202_l2 = true := checkDesubChildren_cons_of d230_ok d202_l3_ok
private def d231 : DesubTree := (DG 1 0)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 1) d231 = true := rfl
private def d202_l1 : List DesubTree := d231 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 1 d202_l1 = true := checkDesubChildren_cons_of d231_ok d202_l2_ok
private def d232 : DesubTree := (DG 1 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 5).setS 1 0) d232 = true := rfl
private def d202_l0 : List DesubTree := d232 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 5) 1 T 0 d202_l0 = true := checkDesubChildren_cons_of d232_ok d202_l1_ok
private def d202 : DesubTree := BS 1 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 5) d202 = true := checkDesubTree_branchS_of rfl d202_l0_ok
private def d168_l5 : List DesubTree := d202 :: d168_l6
private theorem d168_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 5 d168_l5 = true := checkDesubChildren_cons_of d202_ok d168_l6_ok
private def d233 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 4) d233 = true := rfl
private def d168_l4 : List DesubTree := d233 :: d168_l5
private theorem d168_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 4 d168_l4 = true := checkDesubChildren_cons_of d233_ok d168_l5_ok
private def d234_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d234_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 5 d234_tl = true := rfl
private def d235 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 3).setS 1 4) d235 = true := rfl
private def d234_l4 : List DesubTree := d235 :: d234_tl
private theorem d234_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 4 d234_l4 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d236 : DesubTree := (DG 1 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 3).setS 1 3) d236 = true := rfl
private def d234_l3 : List DesubTree := d236 :: d234_l4
private theorem d234_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 3 d234_l3 = true := checkDesubChildren_cons_of d236_ok d234_l4_ok
private def d237 : DesubTree := (DG 1 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 3).setS 1 2) d237 = true := rfl
private def d234_l2 : List DesubTree := d237 :: d234_l3
private theorem d234_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 2 d234_l2 = true := checkDesubChildren_cons_of d237_ok d234_l3_ok
private def d238 : DesubTree := (DG 1 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 3).setS 1 1) d238 = true := rfl
private def d234_l1 : List DesubTree := d238 :: d234_l2
private theorem d234_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 1 d234_l1 = true := checkDesubChildren_cons_of d238_ok d234_l2_ok
private def d239 : DesubTree := (DG 1 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 3).setS 1 0) d239 = true := rfl
private def d234_l0 : List DesubTree := d239 :: d234_l1
private theorem d234_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 3) 1 T 0 d234_l0 = true := checkDesubChildren_cons_of d239_ok d234_l1_ok
private def d234 : DesubTree := BS 1 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 3) d234 = true := checkDesubTree_branchS_of rfl d234_l0_ok
private def d168_l3 : List DesubTree := d234 :: d168_l4
private theorem d168_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 3 d168_l3 = true := checkDesubChildren_cons_of d234_ok d168_l4_ok
private def d240_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d240_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 6 d240_tl = true := rfl
private def d241 : DesubTree := (DG 1 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 5) d241 = true := rfl
private def d240_l5 : List DesubTree := d241 :: d240_tl
private theorem d240_l5_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 5 d240_l5 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d242 : DesubTree := (DG 1 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 4) d242 = true := rfl
private def d240_l4 : List DesubTree := d242 :: d240_l5
private theorem d240_l4_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 4 d240_l4 = true := checkDesubChildren_cons_of d242_ok d240_l5_ok
private def d243 : DesubTree := (DG 1 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 3) d243 = true := rfl
private def d240_l3 : List DesubTree := d243 :: d240_l4
private theorem d240_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 3 d240_l3 = true := checkDesubChildren_cons_of d243_ok d240_l4_ok
private def d244 : DesubTree := (DG 1 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 2) d244 = true := rfl
private def d240_l2 : List DesubTree := d244 :: d240_l3
private theorem d240_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 2 d240_l2 = true := checkDesubChildren_cons_of d244_ok d240_l3_ok
private def d245 : DesubTree := (DG 1 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 1) d245 = true := rfl
private def d240_l1 : List DesubTree := d245 :: d240_l2
private theorem d240_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 1 d240_l1 = true := checkDesubChildren_cons_of d245_ok d240_l2_ok
private def d246 : DesubTree := (DG 1 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 2).setS 1 0) d246 = true := rfl
private def d240_l0 : List DesubTree := d246 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 2) 1 T 0 d240_l0 = true := checkDesubChildren_cons_of d246_ok d240_l1_ok
private def d240 : DesubTree := BS 1 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 2) d240 = true := checkDesubTree_branchS_of rfl d240_l0_ok
private def d168_l2 : List DesubTree := d240 :: d168_l3
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 2 d168_l2 = true := checkDesubChildren_cons_of d240_ok d168_l3_ok
private def d247_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 1) 1 T 4 d247_tl = true := rfl
private def d248 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 1).setS 1 3) d248 = true := rfl
private def d247_l3 : List DesubTree := d248 :: d247_tl
private theorem d247_l3_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 1) 1 T 3 d247_l3 = true := checkDesubChildren_cons_of d248_ok d247_tl_ok
private def d249 : DesubTree := (DG 1 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 1).setS 1 2) d249 = true := rfl
private def d247_l2 : List DesubTree := d249 :: d247_l3
private theorem d247_l2_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 1) 1 T 2 d247_l2 = true := checkDesubChildren_cons_of d249_ok d247_l3_ok
private def d250 : DesubTree := (DG 1 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 1).setS 1 1) d250 = true := rfl
private def d247_l1 : List DesubTree := d250 :: d247_l2
private theorem d247_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 1) 1 T 1 d247_l1 = true := checkDesubChildren_cons_of d250_ok d247_l2_ok
private def d251 : DesubTree := (DG 1 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_547 ((A0.setP 0 1).setS 1 0) d251 = true := rfl
private def d247_l0 : List DesubTree := d251 :: d247_l1
private theorem d247_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 (A0.setP 0 1) 1 T 0 d247_l0 = true := checkDesubChildren_cons_of d251_ok d247_l1_ok
private def d247 : DesubTree := BS 1 d247_l0
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 1) d247 = true := checkDesubTree_branchS_of rfl d247_l0_ok
private def d168_l1 : List DesubTree := d247 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 1 d168_l1 = true := checkDesubChildren_cons_of d247_ok d168_l2_ok
private def d252 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_547 (A0.setP 0 0) d252 = true := rfl
private def d168_l0 : List DesubTree := d252 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl st_547 A0 0 F 0 d168_l0 = true := checkDesubChildren_cons_of d252_ok d168_l1_ok
private def d168 : DesubTree := BP 0 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_547 A0 d168 = true := checkDesubTree_branchP_of rfl d168_l0_ok
private theorem st_547_ok : ∃ st mv, certSigmaS1Tbl.get 547 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_547) (mv := MD d168) rfl (checkSigmaMove_desub_of rfl d168_ok)

private def st_548 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 7)
private def d253_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d253_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 8 d253_tl = true := rfl
private def d254 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 7) d254 = true := rfl
private def d253_l7 : List DesubTree := d254 :: d253_tl
private theorem d253_l7_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 7 d253_l7 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d255 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 6) d255 = true := rfl
private def d253_l6 : List DesubTree := d255 :: d253_l7
private theorem d253_l6_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 6 d253_l6 = true := checkDesubChildren_cons_of d255_ok d253_l7_ok
private def d256 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 5) d256 = true := rfl
private def d253_l5 : List DesubTree := d256 :: d253_l6
private theorem d253_l5_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 5 d253_l5 = true := checkDesubChildren_cons_of d256_ok d253_l6_ok
private def d257 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 4) d257 = true := rfl
private def d253_l4 : List DesubTree := d257 :: d253_l5
private theorem d253_l4_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 4 d253_l4 = true := checkDesubChildren_cons_of d257_ok d253_l5_ok
private def d258_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 5 d258_tl = true := rfl
private def d259 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 3).setS 1 4) d259 = true := rfl
private def d258_l4 : List DesubTree := d259 :: d258_tl
private theorem d258_l4_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 4 d258_l4 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d260 : DesubTree := (DG 1 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 3).setS 1 3) d260 = true := rfl
private def d258_l3 : List DesubTree := d260 :: d258_l4
private theorem d258_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 3 d258_l3 = true := checkDesubChildren_cons_of d260_ok d258_l4_ok
private def d261 : DesubTree := (DG 1 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 3).setS 1 2) d261 = true := rfl
private def d258_l2 : List DesubTree := d261 :: d258_l3
private theorem d258_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 2 d258_l2 = true := checkDesubChildren_cons_of d261_ok d258_l3_ok
private def d262 : DesubTree := (DG 1 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 3).setS 1 1) d262 = true := rfl
private def d258_l1 : List DesubTree := d262 :: d258_l2
private theorem d258_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 1 d258_l1 = true := checkDesubChildren_cons_of d262_ok d258_l2_ok
private def d263 : DesubTree := (DG 1 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 3).setS 1 0) d263 = true := rfl
private def d258_l0 : List DesubTree := d263 :: d258_l1
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 3) 1 T 0 d258_l0 = true := checkDesubChildren_cons_of d263_ok d258_l1_ok
private def d258 : DesubTree := BS 1 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 3) d258 = true := checkDesubTree_branchS_of rfl d258_l0_ok
private def d253_l3 : List DesubTree := d258 :: d253_l4
private theorem d253_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 3 d253_l3 = true := checkDesubChildren_cons_of d258_ok d253_l4_ok
private def d264_tl : List DesubTree := []
private theorem d264_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 11 d264_tl = true := rfl
private def d265_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d265_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 10) 2 F 3 d265_tl = true := rfl
private def d266_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d266_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 9 d266_tl = true := rfl
private def d267 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) d267 = true := rfl
private def d266_l8 : List DesubTree := d267 :: d266_tl
private theorem d266_l8_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 8 d266_l8 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d268 : DesubTree := (DG 0 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 7) d268 = true := rfl
private def d266_l7 : List DesubTree := d268 :: d266_l8
private theorem d266_l7_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 7 d266_l7 = true := checkDesubChildren_cons_of d268_ok d266_l8_ok
private def d269 : DesubTree := (DG 0 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 6) d269 = true := rfl
private def d266_l6 : List DesubTree := d269 :: d266_l7
private theorem d266_l6_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 6 d266_l6 = true := checkDesubChildren_cons_of d269_ok d266_l7_ok
private def d270 : DesubTree := (DG 0 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 5) d270 = true := rfl
private def d266_l5 : List DesubTree := d270 :: d266_l6
private theorem d266_l5_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 5 d266_l5 = true := checkDesubChildren_cons_of d270_ok d266_l6_ok
private def d271 : DesubTree := (DG 0 0)
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 4) d271 = true := rfl
private def d266_l4 : List DesubTree := d271 :: d266_l5
private theorem d266_l4_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 4 d266_l4 = true := checkDesubChildren_cons_of d271_ok d266_l5_ok
private def d272 : DesubTree := (DG 0 0)
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 3) d272 = true := rfl
private def d266_l3 : List DesubTree := d272 :: d266_l4
private theorem d266_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 3 d266_l3 = true := checkDesubChildren_cons_of d272_ok d266_l4_ok
private def d273 : DesubTree := (DG 0 0)
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 2) d273 = true := rfl
private def d266_l2 : List DesubTree := d273 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 2 d266_l2 = true := checkDesubChildren_cons_of d273_ok d266_l3_ok
private def d274 : DesubTree := (DG 0 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 1) d274 = true := rfl
private def d266_l1 : List DesubTree := d274 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 1 d266_l1 = true := checkDesubChildren_cons_of d274_ok d266_l2_ok
private def d275 : DesubTree := (DG 0 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 0) d275 = true := rfl
private def d266_l0 : List DesubTree := d275 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 0 d266_l0 = true := checkDesubChildren_cons_of d275_ok d266_l1_ok
private def d266 : DesubTree := BS 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 2) d266 = true := checkDesubTree_branchS_of rfl d266_l0_ok
private def d265_l2 : List DesubTree := d266 :: d265_tl
private theorem d265_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 10) 2 F 2 d265_l2 = true := checkDesubChildren_cons_of d266_ok d265_tl_ok
private def d276 : DesubTree := (DG 5 1)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 1) d276 = true := rfl
private def d265_l1 : List DesubTree := d276 :: d265_l2
private theorem d265_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 10) 2 F 1 d265_l1 = true := checkDesubChildren_cons_of d276_ok d265_l2_ok
private def d277 : DesubTree := (DG 5 1)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 10).setP 2 0) d277 = true := rfl
private def d265_l0 : List DesubTree := d277 :: d265_l1
private theorem d265_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 10) 2 F 0 d265_l0 = true := checkDesubChildren_cons_of d277_ok d265_l1_ok
private def d265 : DesubTree := BP 2 d265_l0
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 10) d265 = true := checkDesubTree_branchP_of rfl d265_l0_ok
private def d264_l10 : List DesubTree := d265 :: d264_tl
private theorem d264_l10_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 10 d264_l10 = true := checkDesubChildren_cons_of d265_ok d264_tl_ok
private def d278 : DesubTree := (DG 1 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 9) d278 = true := rfl
private def d264_l9 : List DesubTree := d278 :: d264_l10
private theorem d264_l9_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 9 d264_l9 = true := checkDesubChildren_cons_of d278_ok d264_l10_ok
private def d279_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d279_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 8) 2 F 3 d279_tl = true := rfl
private def d280_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d280_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 9 d280_tl = true := rfl
private def d281 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) d281 = true := rfl
private def d280_l8 : List DesubTree := d281 :: d280_tl
private theorem d280_l8_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 8 d280_l8 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d282 : DesubTree := (DG 0 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 7) d282 = true := rfl
private def d280_l7 : List DesubTree := d282 :: d280_l8
private theorem d280_l7_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 7 d280_l7 = true := checkDesubChildren_cons_of d282_ok d280_l8_ok
private def d283 : DesubTree := (DG 0 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 6) d283 = true := rfl
private def d280_l6 : List DesubTree := d283 :: d280_l7
private theorem d280_l6_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 6 d280_l6 = true := checkDesubChildren_cons_of d283_ok d280_l7_ok
private def d284 : DesubTree := (DG 0 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 5) d284 = true := rfl
private def d280_l5 : List DesubTree := d284 :: d280_l6
private theorem d280_l5_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 5 d280_l5 = true := checkDesubChildren_cons_of d284_ok d280_l6_ok
private def d285 : DesubTree := (DG 0 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 4) d285 = true := rfl
private def d280_l4 : List DesubTree := d285 :: d280_l5
private theorem d280_l4_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 4 d280_l4 = true := checkDesubChildren_cons_of d285_ok d280_l5_ok
private def d286 : DesubTree := (DG 0 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 3) d286 = true := rfl
private def d280_l3 : List DesubTree := d286 :: d280_l4
private theorem d280_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 3 d280_l3 = true := checkDesubChildren_cons_of d286_ok d280_l4_ok
private def d287 : DesubTree := (DG 0 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 2) d287 = true := rfl
private def d280_l2 : List DesubTree := d287 :: d280_l3
private theorem d280_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 2 d280_l2 = true := checkDesubChildren_cons_of d287_ok d280_l3_ok
private def d288 : DesubTree := (DG 0 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 1) d288 = true := rfl
private def d280_l1 : List DesubTree := d288 :: d280_l2
private theorem d280_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 1 d280_l1 = true := checkDesubChildren_cons_of d288_ok d280_l2_ok
private def d289 : DesubTree := (DG 0 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_548 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 0) d289 = true := rfl
private def d280_l0 : List DesubTree := d289 :: d280_l1
private theorem d280_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 0 d280_l0 = true := checkDesubChildren_cons_of d289_ok d280_l1_ok
private def d280 : DesubTree := BS 0 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 2) d280 = true := checkDesubTree_branchS_of rfl d280_l0_ok
private def d279_l2 : List DesubTree := d280 :: d279_tl
private theorem d279_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 8) 2 F 2 d279_l2 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d290 : DesubTree := (DG 5 1)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 1) d290 = true := rfl
private def d279_l1 : List DesubTree := d290 :: d279_l2
private theorem d279_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 8) 2 F 1 d279_l1 = true := checkDesubChildren_cons_of d290_ok d279_l2_ok
private def d291 : DesubTree := (DG 5 1)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_548 (((A0.setP 0 2).setS 1 8).setP 2 0) d291 = true := rfl
private def d279_l0 : List DesubTree := d291 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 8) 2 F 0 d279_l0 = true := checkDesubChildren_cons_of d291_ok d279_l1_ok
private def d279 : DesubTree := BP 2 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 8) d279 = true := checkDesubTree_branchP_of rfl d279_l0_ok
private def d264_l8 : List DesubTree := d279 :: d264_l9
private theorem d264_l8_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 8 d264_l8 = true := checkDesubChildren_cons_of d279_ok d264_l9_ok
private def d292 : DesubTree := (DG 1 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 7) d292 = true := rfl
private def d264_l7 : List DesubTree := d292 :: d264_l8
private theorem d264_l7_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 7 d264_l7 = true := checkDesubChildren_cons_of d292_ok d264_l8_ok
private def d293 : DesubTree := (DG 1 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 6) d293 = true := rfl
private def d264_l6 : List DesubTree := d293 :: d264_l7
private theorem d264_l6_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 6 d264_l6 = true := checkDesubChildren_cons_of d293_ok d264_l7_ok
private def d294 : DesubTree := (DG 1 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 5) d294 = true := rfl
private def d264_l5 : List DesubTree := d294 :: d264_l6
private theorem d264_l5_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 5 d264_l5 = true := checkDesubChildren_cons_of d294_ok d264_l6_ok
private def d295 : DesubTree := (DG 1 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 4) d295 = true := rfl
private def d264_l4 : List DesubTree := d295 :: d264_l5
private theorem d264_l4_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 4 d264_l4 = true := checkDesubChildren_cons_of d295_ok d264_l5_ok
private def d296 : DesubTree := (DG 1 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 3) d296 = true := rfl
private def d264_l3 : List DesubTree := d296 :: d264_l4
private theorem d264_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 3 d264_l3 = true := checkDesubChildren_cons_of d296_ok d264_l4_ok
private def d297 : DesubTree := (DG 1 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 2) d297 = true := rfl
private def d264_l2 : List DesubTree := d297 :: d264_l3
private theorem d264_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 2 d264_l2 = true := checkDesubChildren_cons_of d297_ok d264_l3_ok
private def d298 : DesubTree := (DG 1 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 1) d298 = true := rfl
private def d264_l1 : List DesubTree := d298 :: d264_l2
private theorem d264_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 1 d264_l1 = true := checkDesubChildren_cons_of d298_ok d264_l2_ok
private def d299 : DesubTree := (DG 1 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 2).setS 1 0) d299 = true := rfl
private def d264_l0 : List DesubTree := d299 :: d264_l1
private theorem d264_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 2) 1 T 0 d264_l0 = true := checkDesubChildren_cons_of d299_ok d264_l1_ok
private def d264 : DesubTree := BS 1 d264_l0
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 2) d264 = true := checkDesubTree_branchS_of rfl d264_l0_ok
private def d253_l2 : List DesubTree := d264 :: d253_l3
private theorem d253_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 2 d253_l2 = true := checkDesubChildren_cons_of d264_ok d253_l3_ok
private def d300_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 1) 1 T 4 d300_tl = true := rfl
private def d301 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 1).setS 1 3) d301 = true := rfl
private def d300_l3 : List DesubTree := d301 :: d300_tl
private theorem d300_l3_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 1) 1 T 3 d300_l3 = true := checkDesubChildren_cons_of d301_ok d300_tl_ok
private def d302 : DesubTree := (DG 1 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 1).setS 1 2) d302 = true := rfl
private def d300_l2 : List DesubTree := d302 :: d300_l3
private theorem d300_l2_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 1) 1 T 2 d300_l2 = true := checkDesubChildren_cons_of d302_ok d300_l3_ok
private def d303 : DesubTree := (DG 1 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 1).setS 1 1) d303 = true := rfl
private def d300_l1 : List DesubTree := d303 :: d300_l2
private theorem d300_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 1) 1 T 1 d300_l1 = true := checkDesubChildren_cons_of d303_ok d300_l2_ok
private def d304 : DesubTree := (DG 1 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_548 ((A0.setP 0 1).setS 1 0) d304 = true := rfl
private def d300_l0 : List DesubTree := d304 :: d300_l1
private theorem d300_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 (A0.setP 0 1) 1 T 0 d300_l0 = true := checkDesubChildren_cons_of d304_ok d300_l1_ok
private def d300 : DesubTree := BS 1 d300_l0
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 1) d300 = true := checkDesubTree_branchS_of rfl d300_l0_ok
private def d253_l1 : List DesubTree := d300 :: d253_l2
private theorem d253_l1_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 1 d253_l1 = true := checkDesubChildren_cons_of d300_ok d253_l2_ok
private def d305 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_548 (A0.setP 0 0) d305 = true := rfl
private def d253_l0 : List DesubTree := d305 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS1Tbl st_548 A0 0 F 0 d253_l0 = true := checkDesubChildren_cons_of d305_ok d253_l1_ok
private def d253 : DesubTree := BP 0 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_548 A0 d253 = true := checkDesubTree_branchP_of rfl d253_l0_ok
private theorem st_548_ok : ∃ st mv, certSigmaS1Tbl.get 548 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_548) (mv := MD d253) rfl (checkSigmaMove_desub_of rfl d253_ok)

private def st_549 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d306_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d306_tl_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 8 d306_tl = true := rfl
private def d307 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 7) d307 = true := rfl
private def d306_l7 : List DesubTree := d307 :: d306_tl
private theorem d306_l7_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 7 d306_l7 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d308 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 6) d308 = true := rfl
private def d306_l6 : List DesubTree := d308 :: d306_l7
private theorem d306_l6_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 6 d306_l6 = true := checkDesubChildren_cons_of d308_ok d306_l7_ok
private def d309 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 5) d309 = true := rfl
private def d306_l5 : List DesubTree := d309 :: d306_l6
private theorem d306_l5_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 5 d306_l5 = true := checkDesubChildren_cons_of d309_ok d306_l6_ok
private def d310 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 4) d310 = true := rfl
private def d306_l4 : List DesubTree := d310 :: d306_l5
private theorem d306_l4_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 4 d306_l4 = true := checkDesubChildren_cons_of d310_ok d306_l5_ok
private def d311_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d311_tl_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 5 d311_tl = true := rfl
private def d312 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 3).setS 1 4) d312 = true := rfl
private def d311_l4 : List DesubTree := d312 :: d311_tl
private theorem d311_l4_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 4 d311_l4 = true := checkDesubChildren_cons_of d312_ok d311_tl_ok
private def d313 : DesubTree := (DG 1 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 3).setS 1 3) d313 = true := rfl
private def d311_l3 : List DesubTree := d313 :: d311_l4
private theorem d311_l3_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 3 d311_l3 = true := checkDesubChildren_cons_of d313_ok d311_l4_ok
private def d314 : DesubTree := (DG 1 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 3).setS 1 2) d314 = true := rfl
private def d311_l2 : List DesubTree := d314 :: d311_l3
private theorem d311_l2_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 2 d311_l2 = true := checkDesubChildren_cons_of d314_ok d311_l3_ok
private def d315 : DesubTree := (DG 1 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 3).setS 1 1) d315 = true := rfl
private def d311_l1 : List DesubTree := d315 :: d311_l2
private theorem d311_l1_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 1 d311_l1 = true := checkDesubChildren_cons_of d315_ok d311_l2_ok
private def d316 : DesubTree := (DG 1 0)
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 3).setS 1 0) d316 = true := rfl
private def d311_l0 : List DesubTree := d316 :: d311_l1
private theorem d311_l0_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 3) 1 T 0 d311_l0 = true := checkDesubChildren_cons_of d316_ok d311_l1_ok
private def d311 : DesubTree := BS 1 d311_l0
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 3) d311 = true := checkDesubTree_branchS_of rfl d311_l0_ok
private def d306_l3 : List DesubTree := d311 :: d306_l4
private theorem d306_l3_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 3 d306_l3 = true := checkDesubChildren_cons_of d311_ok d306_l4_ok
private def d317_tl : List DesubTree := []
private theorem d317_tl_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 11 d317_tl = true := rfl
private def d318_tl : List DesubTree := [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d318_tl_ok : checkDesubChildren certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 10) 2 F 0 d318_tl = true := rfl
private def d318 : DesubTree := BP 2 d318_tl
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 10) d318 = true := checkDesubTree_branchP_of rfl d318_tl_ok
private def d317_l10 : List DesubTree := d318 :: d317_tl
private theorem d317_l10_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 10 d317_l10 = true := checkDesubChildren_cons_of d318_ok d317_tl_ok
private def d319 : DesubTree := (DG 1 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 9) d319 = true := rfl
private def d317_l9 : List DesubTree := d319 :: d317_l10
private theorem d317_l9_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 9 d317_l9 = true := checkDesubChildren_cons_of d319_ok d317_l10_ok
private def d320 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 8) d320 = true := rfl
private def d317_l8 : List DesubTree := d320 :: d317_l9
private theorem d317_l8_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 8 d317_l8 = true := checkDesubChildren_cons_of d320_ok d317_l9_ok
private def d321 : DesubTree := (DG 1 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 7) d321 = true := rfl
private def d317_l7 : List DesubTree := d321 :: d317_l8
private theorem d317_l7_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 7 d317_l7 = true := checkDesubChildren_cons_of d321_ok d317_l8_ok
private def d322 : DesubTree := (DG 1 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 6) d322 = true := rfl
private def d317_l6 : List DesubTree := d322 :: d317_l7
private theorem d317_l6_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 6 d317_l6 = true := checkDesubChildren_cons_of d322_ok d317_l7_ok
private def d323 : DesubTree := (DG 1 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 5) d323 = true := rfl
private def d317_l5 : List DesubTree := d323 :: d317_l6
private theorem d317_l5_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 5 d317_l5 = true := checkDesubChildren_cons_of d323_ok d317_l6_ok
private def d324 : DesubTree := (DG 1 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 4) d324 = true := rfl
private def d317_l4 : List DesubTree := d324 :: d317_l5
private theorem d317_l4_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 4 d317_l4 = true := checkDesubChildren_cons_of d324_ok d317_l5_ok
private def d325 : DesubTree := (DG 1 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 3) d325 = true := rfl
private def d317_l3 : List DesubTree := d325 :: d317_l4
private theorem d317_l3_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 3 d317_l3 = true := checkDesubChildren_cons_of d325_ok d317_l4_ok
private def d326 : DesubTree := (DG 1 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 2) d326 = true := rfl
private def d317_l2 : List DesubTree := d326 :: d317_l3
private theorem d317_l2_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 2 d317_l2 = true := checkDesubChildren_cons_of d326_ok d317_l3_ok
private def d327 : DesubTree := (DG 1 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 1) d327 = true := rfl
private def d317_l1 : List DesubTree := d327 :: d317_l2
private theorem d317_l1_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 1 d317_l1 = true := checkDesubChildren_cons_of d327_ok d317_l2_ok
private def d328 : DesubTree := (DG 1 0)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 2).setS 1 0) d328 = true := rfl
private def d317_l0 : List DesubTree := d328 :: d317_l1
private theorem d317_l0_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 2) 1 T 0 d317_l0 = true := checkDesubChildren_cons_of d328_ok d317_l1_ok
private def d317 : DesubTree := BS 1 d317_l0
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 2) d317 = true := checkDesubTree_branchS_of rfl d317_l0_ok
private def d306_l2 : List DesubTree := d317 :: d306_l3
private theorem d306_l2_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 2 d306_l2 = true := checkDesubChildren_cons_of d317_ok d306_l3_ok
private def d329_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d329_tl_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 1) 1 T 4 d329_tl = true := rfl
private def d330 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 1).setS 1 3) d330 = true := rfl
private def d329_l3 : List DesubTree := d330 :: d329_tl
private theorem d329_l3_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 1) 1 T 3 d329_l3 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d331 : DesubTree := (DG 1 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 1).setS 1 2) d331 = true := rfl
private def d329_l2 : List DesubTree := d331 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 1) 1 T 2 d329_l2 = true := checkDesubChildren_cons_of d331_ok d329_l3_ok
private def d332 : DesubTree := (DG 1 0)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 1).setS 1 1) d332 = true := rfl
private def d329_l1 : List DesubTree := d332 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 1) 1 T 1 d329_l1 = true := checkDesubChildren_cons_of d332_ok d329_l2_ok
private def d333 : DesubTree := (DG 1 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_549 ((A0.setP 0 1).setS 1 0) d333 = true := rfl
private def d329_l0 : List DesubTree := d333 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS1Tbl st_549 (A0.setP 0 1) 1 T 0 d329_l0 = true := checkDesubChildren_cons_of d333_ok d329_l1_ok
private def d329 : DesubTree := BS 1 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 1) d329 = true := checkDesubTree_branchS_of rfl d329_l0_ok
private def d306_l1 : List DesubTree := d329 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 1 d306_l1 = true := checkDesubChildren_cons_of d329_ok d306_l2_ok
private def d334 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_549 (A0.setP 0 0) d334 = true := rfl
private def d306_l0 : List DesubTree := d334 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS1Tbl st_549 A0 0 F 0 d306_l0 = true := checkDesubChildren_cons_of d334_ok d306_l1_ok
private def d306 : DesubTree := BP 0 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_549 A0 d306 = true := checkDesubTree_branchP_of rfl d306_l0_ok
private theorem st_549_ok : ∃ st mv, certSigmaS1Tbl.get 549 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_549) (mv := MD d306) rfl (checkSigmaMove_desub_of rfl d306_ok)

private def st_550 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] [])] 7)
private def d335_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d335_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 8 d335_tl = true := rfl
private def d336 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 7) d336 = true := rfl
private def d335_l7 : List DesubTree := d336 :: d335_tl
private theorem d335_l7_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 7 d335_l7 = true := checkDesubChildren_cons_of d336_ok d335_tl_ok
private def d337 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 6) d337 = true := rfl
private def d335_l6 : List DesubTree := d337 :: d335_l7
private theorem d335_l6_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 6 d335_l6 = true := checkDesubChildren_cons_of d337_ok d335_l7_ok
private def d338 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 5) d338 = true := rfl
private def d335_l5 : List DesubTree := d338 :: d335_l6
private theorem d335_l5_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 5 d335_l5 = true := checkDesubChildren_cons_of d338_ok d335_l6_ok
private def d339_tl : List DesubTree := [(DG 1 0)]
private theorem d339_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 10 d339_tl = true := rfl
private def d340_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d340_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 9) 2 F 0 d340_tl = true := rfl
private def d340 : DesubTree := BP 2 d340_tl
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 9) d340 = true := checkDesubTree_branchP_of rfl d340_tl_ok
private def d339_l9 : List DesubTree := d340 :: d339_tl
private theorem d339_l9_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 9 d339_l9 = true := checkDesubChildren_cons_of d340_ok d339_tl_ok
private def d341 : DesubTree := (DG 1 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 8) d341 = true := rfl
private def d339_l8 : List DesubTree := d341 :: d339_l9
private theorem d339_l8_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 8 d339_l8 = true := checkDesubChildren_cons_of d341_ok d339_l9_ok
private def d342 : DesubTree := (DG 1 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 7) d342 = true := rfl
private def d339_l7 : List DesubTree := d342 :: d339_l8
private theorem d339_l7_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 7 d339_l7 = true := checkDesubChildren_cons_of d342_ok d339_l8_ok
private def d343 : DesubTree := (DG 1 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 6) d343 = true := rfl
private def d339_l6 : List DesubTree := d343 :: d339_l7
private theorem d339_l6_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 6 d339_l6 = true := checkDesubChildren_cons_of d343_ok d339_l7_ok
private def d344 : DesubTree := (DG 1 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 5) d344 = true := rfl
private def d339_l5 : List DesubTree := d344 :: d339_l6
private theorem d339_l5_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 5 d339_l5 = true := checkDesubChildren_cons_of d344_ok d339_l6_ok
private def d345 : DesubTree := (DG 1 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 4) d345 = true := rfl
private def d339_l4 : List DesubTree := d345 :: d339_l5
private theorem d339_l4_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 4 d339_l4 = true := checkDesubChildren_cons_of d345_ok d339_l5_ok
private def d346 : DesubTree := (DG 1 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 3) d346 = true := rfl
private def d339_l3 : List DesubTree := d346 :: d339_l4
private theorem d339_l3_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 3 d339_l3 = true := checkDesubChildren_cons_of d346_ok d339_l4_ok
private def d347 : DesubTree := (DG 1 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 2) d347 = true := rfl
private def d339_l2 : List DesubTree := d347 :: d339_l3
private theorem d339_l2_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 2 d339_l2 = true := checkDesubChildren_cons_of d347_ok d339_l3_ok
private def d348 : DesubTree := (DG 1 0)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 1) d348 = true := rfl
private def d339_l1 : List DesubTree := d348 :: d339_l2
private theorem d339_l1_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 1 d339_l1 = true := checkDesubChildren_cons_of d348_ok d339_l2_ok
private def d349 : DesubTree := (DG 1 0)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 4).setS 1 0) d349 = true := rfl
private def d339_l0 : List DesubTree := d349 :: d339_l1
private theorem d339_l0_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 4) 1 T 0 d339_l0 = true := checkDesubChildren_cons_of d349_ok d339_l1_ok
private def d339 : DesubTree := BS 1 d339_l0
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 4) d339 = true := checkDesubTree_branchS_of rfl d339_l0_ok
private def d335_l4 : List DesubTree := d339 :: d335_l5
private theorem d335_l4_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 4 d335_l4 = true := checkDesubChildren_cons_of d339_ok d335_l5_ok
private def d350_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d350_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 5 d350_tl = true := rfl
private def d351 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 3).setS 1 4) d351 = true := rfl
private def d350_l4 : List DesubTree := d351 :: d350_tl
private theorem d350_l4_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 4 d350_l4 = true := checkDesubChildren_cons_of d351_ok d350_tl_ok
private def d352 : DesubTree := (DG 1 0)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 3).setS 1 3) d352 = true := rfl
private def d350_l3 : List DesubTree := d352 :: d350_l4
private theorem d350_l3_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 3 d350_l3 = true := checkDesubChildren_cons_of d352_ok d350_l4_ok
private def d353 : DesubTree := (DG 1 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 3).setS 1 2) d353 = true := rfl
private def d350_l2 : List DesubTree := d353 :: d350_l3
private theorem d350_l2_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 2 d350_l2 = true := checkDesubChildren_cons_of d353_ok d350_l3_ok
private def d354 : DesubTree := (DG 1 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 3).setS 1 1) d354 = true := rfl
private def d350_l1 : List DesubTree := d354 :: d350_l2
private theorem d350_l1_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 1 d350_l1 = true := checkDesubChildren_cons_of d354_ok d350_l2_ok
private def d355 : DesubTree := (DG 1 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 3).setS 1 0) d355 = true := rfl
private def d350_l0 : List DesubTree := d355 :: d350_l1
private theorem d350_l0_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 3) 1 T 0 d350_l0 = true := checkDesubChildren_cons_of d355_ok d350_l1_ok
private def d350 : DesubTree := BS 1 d350_l0
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 3) d350 = true := checkDesubTree_branchS_of rfl d350_l0_ok
private def d335_l3 : List DesubTree := d350 :: d335_l4
private theorem d335_l3_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 3 d335_l3 = true := checkDesubChildren_cons_of d350_ok d335_l4_ok
private def d356_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0),(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 1),(DG 0 0),(DG 2 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])]
private theorem d356_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 6 d356_tl = true := rfl
private def d357 : DesubTree := (DG 1 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 5) d357 = true := rfl
private def d356_l5 : List DesubTree := d357 :: d356_tl
private theorem d356_l5_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 5 d356_l5 = true := checkDesubChildren_cons_of d357_ok d356_tl_ok
private def d358 : DesubTree := (DG 1 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 4) d358 = true := rfl
private def d356_l4 : List DesubTree := d358 :: d356_l5
private theorem d356_l4_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 4 d356_l4 = true := checkDesubChildren_cons_of d358_ok d356_l5_ok
private def d359 : DesubTree := (DG 1 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 3) d359 = true := rfl
private def d356_l3 : List DesubTree := d359 :: d356_l4
private theorem d356_l3_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 3 d356_l3 = true := checkDesubChildren_cons_of d359_ok d356_l4_ok
private def d360 : DesubTree := (DG 1 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 2) d360 = true := rfl
private def d356_l2 : List DesubTree := d360 :: d356_l3
private theorem d356_l2_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 2 d356_l2 = true := checkDesubChildren_cons_of d360_ok d356_l3_ok
private def d361 : DesubTree := (DG 1 0)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 1) d361 = true := rfl
private def d356_l1 : List DesubTree := d361 :: d356_l2
private theorem d356_l1_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 1 d356_l1 = true := checkDesubChildren_cons_of d361_ok d356_l2_ok
private def d362 : DesubTree := (DG 1 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 2).setS 1 0) d362 = true := rfl
private def d356_l0 : List DesubTree := d362 :: d356_l1
private theorem d356_l0_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 2) 1 T 0 d356_l0 = true := checkDesubChildren_cons_of d362_ok d356_l1_ok
private def d356 : DesubTree := BS 1 d356_l0
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 2) d356 = true := checkDesubTree_branchS_of rfl d356_l0_ok
private def d335_l2 : List DesubTree := d356 :: d335_l3
private theorem d335_l2_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 2 d335_l2 = true := checkDesubChildren_cons_of d356_ok d335_l3_ok
private def d363_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 1) 1 T 4 d363_tl = true := rfl
private def d364 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 1).setS 1 3) d364 = true := rfl
private def d363_l3 : List DesubTree := d364 :: d363_tl
private theorem d363_l3_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 1) 1 T 3 d363_l3 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d365 : DesubTree := (DG 1 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 1).setS 1 2) d365 = true := rfl
private def d363_l2 : List DesubTree := d365 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 1) 1 T 2 d363_l2 = true := checkDesubChildren_cons_of d365_ok d363_l3_ok
private def d366 : DesubTree := (DG 1 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 1).setS 1 1) d366 = true := rfl
private def d363_l1 : List DesubTree := d366 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 1) 1 T 1 d363_l1 = true := checkDesubChildren_cons_of d366_ok d363_l2_ok
private def d367 : DesubTree := (DG 1 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_550 ((A0.setP 0 1).setS 1 0) d367 = true := rfl
private def d363_l0 : List DesubTree := d367 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS1Tbl st_550 (A0.setP 0 1) 1 T 0 d363_l0 = true := checkDesubChildren_cons_of d367_ok d363_l1_ok
private def d363 : DesubTree := BS 1 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 1) d363 = true := checkDesubTree_branchS_of rfl d363_l0_ok
private def d335_l1 : List DesubTree := d363 :: d335_l2
private theorem d335_l1_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 1 d335_l1 = true := checkDesubChildren_cons_of d363_ok d335_l2_ok
private def d368 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_550 (A0.setP 0 0) d368 = true := rfl
private def d335_l0 : List DesubTree := d368 :: d335_l1
private theorem d335_l0_ok : checkDesubChildren certSigmaS1Tbl st_550 A0 0 F 0 d335_l0 = true := checkDesubChildren_cons_of d368_ok d335_l1_ok
private def d335 : DesubTree := BP 0 d335_l0
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_550 A0 d335 = true := checkDesubTree_branchP_of rfl d335_l0_ok
private theorem st_550_ok : ∃ st mv, certSigmaS1Tbl.get 550 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_550) (mv := MD d335) rfl (checkSigmaMove_desub_of rfl d335_ok)

private def st_551 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 7)
private def d369_tl : List DesubTree := [(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d369_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 8 d369_tl = true := rfl
private def d370 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 7) d370 = true := rfl
private def d369_l7 : List DesubTree := d370 :: d369_tl
private theorem d369_l7_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 7 d369_l7 = true := checkDesubChildren_cons_of d370_ok d369_tl_ok
private def d371 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 6) d371 = true := rfl
private def d369_l6 : List DesubTree := d371 :: d369_l7
private theorem d369_l6_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 6 d369_l6 = true := checkDesubChildren_cons_of d371_ok d369_l7_ok
private def d372 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 5) d372 = true := rfl
private def d369_l5 : List DesubTree := d372 :: d369_l6
private theorem d369_l5_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 5 d369_l5 = true := checkDesubChildren_cons_of d372_ok d369_l6_ok
private def d373 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0)])
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 4) d373 = true := rfl
private def d369_l4 : List DesubTree := d373 :: d369_l5
private theorem d369_l4_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 4 d369_l4 = true := checkDesubChildren_cons_of d373_ok d369_l5_ok
private def d374_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d374_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 5 d374_tl = true := rfl
private def d375 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 3).setS 1 4) d375 = true := rfl
private def d374_l4 : List DesubTree := d375 :: d374_tl
private theorem d374_l4_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 4 d374_l4 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d376 : DesubTree := (DG 1 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 3).setS 1 3) d376 = true := rfl
private def d374_l3 : List DesubTree := d376 :: d374_l4
private theorem d374_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 3 d374_l3 = true := checkDesubChildren_cons_of d376_ok d374_l4_ok
private def d377 : DesubTree := (DG 1 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 3).setS 1 2) d377 = true := rfl
private def d374_l2 : List DesubTree := d377 :: d374_l3
private theorem d374_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 2 d374_l2 = true := checkDesubChildren_cons_of d377_ok d374_l3_ok
private def d378 : DesubTree := (DG 1 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 3).setS 1 1) d378 = true := rfl
private def d374_l1 : List DesubTree := d378 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 1 d374_l1 = true := checkDesubChildren_cons_of d378_ok d374_l2_ok
private def d379 : DesubTree := (DG 1 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 3).setS 1 0) d379 = true := rfl
private def d374_l0 : List DesubTree := d379 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 3) 1 T 0 d374_l0 = true := checkDesubChildren_cons_of d379_ok d374_l1_ok
private def d374 : DesubTree := BS 1 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 3) d374 = true := checkDesubTree_branchS_of rfl d374_l0_ok
private def d369_l3 : List DesubTree := d374 :: d369_l4
private theorem d369_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 3 d369_l3 = true := checkDesubChildren_cons_of d374_ok d369_l4_ok
private def d380_tl : List DesubTree := []
private theorem d380_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 11 d380_tl = true := rfl
private def d381_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d381_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 10) 2 F 3 d381_tl = true := rfl
private def d382_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 9 d382_tl = true := rfl
private def d383 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) d383 = true := rfl
private def d382_l8 : List DesubTree := d383 :: d382_tl
private theorem d382_l8_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 8 d382_l8 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d384 : DesubTree := (DG 0 0)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 7) d384 = true := rfl
private def d382_l7 : List DesubTree := d384 :: d382_l8
private theorem d382_l7_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 7 d382_l7 = true := checkDesubChildren_cons_of d384_ok d382_l8_ok
private def d385 : DesubTree := (DG 0 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 6) d385 = true := rfl
private def d382_l6 : List DesubTree := d385 :: d382_l7
private theorem d382_l6_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 6 d382_l6 = true := checkDesubChildren_cons_of d385_ok d382_l7_ok
private def d386 : DesubTree := (DG 0 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 5) d386 = true := rfl
private def d382_l5 : List DesubTree := d386 :: d382_l6
private theorem d382_l5_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 5 d382_l5 = true := checkDesubChildren_cons_of d386_ok d382_l6_ok
private def d387 : DesubTree := (DG 0 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 4) d387 = true := rfl
private def d382_l4 : List DesubTree := d387 :: d382_l5
private theorem d382_l4_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 4 d382_l4 = true := checkDesubChildren_cons_of d387_ok d382_l5_ok
private def d388 : DesubTree := (DG 0 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 3) d388 = true := rfl
private def d382_l3 : List DesubTree := d388 :: d382_l4
private theorem d382_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 3 d382_l3 = true := checkDesubChildren_cons_of d388_ok d382_l4_ok
private def d389 : DesubTree := (DG 0 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 2) d389 = true := rfl
private def d382_l2 : List DesubTree := d389 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 2 d382_l2 = true := checkDesubChildren_cons_of d389_ok d382_l3_ok
private def d390 : DesubTree := (DG 0 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 1) d390 = true := rfl
private def d382_l1 : List DesubTree := d390 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 1 d382_l1 = true := checkDesubChildren_cons_of d390_ok d382_l2_ok
private def d391 : DesubTree := (DG 0 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 0) d391 = true := rfl
private def d382_l0 : List DesubTree := d391 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 0 d382_l0 = true := checkDesubChildren_cons_of d391_ok d382_l1_ok
private def d382 : DesubTree := BS 0 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 2) d382 = true := checkDesubTree_branchS_of rfl d382_l0_ok
private def d381_l2 : List DesubTree := d382 :: d381_tl
private theorem d381_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 10) 2 F 2 d381_l2 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d392 : DesubTree := (DG 5 1)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 1) d392 = true := rfl
private def d381_l1 : List DesubTree := d392 :: d381_l2
private theorem d381_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 10) 2 F 1 d381_l1 = true := checkDesubChildren_cons_of d392_ok d381_l2_ok
private def d393 : DesubTree := (DG 5 1)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 10).setP 2 0) d393 = true := rfl
private def d381_l0 : List DesubTree := d393 :: d381_l1
private theorem d381_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 10) 2 F 0 d381_l0 = true := checkDesubChildren_cons_of d393_ok d381_l1_ok
private def d381 : DesubTree := BP 2 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 10) d381 = true := checkDesubTree_branchP_of rfl d381_l0_ok
private def d380_l10 : List DesubTree := d381 :: d380_tl
private theorem d380_l10_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 10 d380_l10 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d394 : DesubTree := (DG 1 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 9) d394 = true := rfl
private def d380_l9 : List DesubTree := d394 :: d380_l10
private theorem d380_l9_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 9 d380_l9 = true := checkDesubChildren_cons_of d394_ok d380_l10_ok
private def d395_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d395_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 8) 2 F 3 d395_tl = true := rfl
private def d396_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d396_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 9 d396_tl = true := rfl
private def d397 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) d397 = true := rfl
private def d396_l8 : List DesubTree := d397 :: d396_tl
private theorem d396_l8_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 8 d396_l8 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d398 : DesubTree := (DG 0 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 7) d398 = true := rfl
private def d396_l7 : List DesubTree := d398 :: d396_l8
private theorem d396_l7_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 7 d396_l7 = true := checkDesubChildren_cons_of d398_ok d396_l8_ok
private def d399 : DesubTree := (DG 0 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 6) d399 = true := rfl
private def d396_l6 : List DesubTree := d399 :: d396_l7
private theorem d396_l6_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 6 d396_l6 = true := checkDesubChildren_cons_of d399_ok d396_l7_ok
private def d400 : DesubTree := (DG 0 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 5) d400 = true := rfl
private def d396_l5 : List DesubTree := d400 :: d396_l6
private theorem d396_l5_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 5 d396_l5 = true := checkDesubChildren_cons_of d400_ok d396_l6_ok
private def d401 : DesubTree := (DG 0 0)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 4) d401 = true := rfl
private def d396_l4 : List DesubTree := d401 :: d396_l5
private theorem d396_l4_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 4 d396_l4 = true := checkDesubChildren_cons_of d401_ok d396_l5_ok
private def d402 : DesubTree := (DG 0 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 3) d402 = true := rfl
private def d396_l3 : List DesubTree := d402 :: d396_l4
private theorem d396_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 3 d396_l3 = true := checkDesubChildren_cons_of d402_ok d396_l4_ok
private def d403 : DesubTree := (DG 0 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 2) d403 = true := rfl
private def d396_l2 : List DesubTree := d403 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 2 d396_l2 = true := checkDesubChildren_cons_of d403_ok d396_l3_ok
private def d404 : DesubTree := (DG 0 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 1) d404 = true := rfl
private def d396_l1 : List DesubTree := d404 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 1 d396_l1 = true := checkDesubChildren_cons_of d404_ok d396_l2_ok
private def d405 : DesubTree := (DG 0 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_551 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 0) d405 = true := rfl
private def d396_l0 : List DesubTree := d405 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 0 d396_l0 = true := checkDesubChildren_cons_of d405_ok d396_l1_ok
private def d396 : DesubTree := BS 0 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 2) d396 = true := checkDesubTree_branchS_of rfl d396_l0_ok
private def d395_l2 : List DesubTree := d396 :: d395_tl
private theorem d395_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 8) 2 F 2 d395_l2 = true := checkDesubChildren_cons_of d396_ok d395_tl_ok
private def d406 : DesubTree := (DG 5 1)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 1) d406 = true := rfl
private def d395_l1 : List DesubTree := d406 :: d395_l2
private theorem d395_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 8) 2 F 1 d395_l1 = true := checkDesubChildren_cons_of d406_ok d395_l2_ok
private def d407 : DesubTree := (DG 5 1)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_551 (((A0.setP 0 2).setS 1 8).setP 2 0) d407 = true := rfl
private def d395_l0 : List DesubTree := d407 :: d395_l1
private theorem d395_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 8) 2 F 0 d395_l0 = true := checkDesubChildren_cons_of d407_ok d395_l1_ok
private def d395 : DesubTree := BP 2 d395_l0
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 8) d395 = true := checkDesubTree_branchP_of rfl d395_l0_ok
private def d380_l8 : List DesubTree := d395 :: d380_l9
private theorem d380_l8_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 8 d380_l8 = true := checkDesubChildren_cons_of d395_ok d380_l9_ok
private def d408 : DesubTree := (DG 1 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 7) d408 = true := rfl
private def d380_l7 : List DesubTree := d408 :: d380_l8
private theorem d380_l7_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 7 d380_l7 = true := checkDesubChildren_cons_of d408_ok d380_l8_ok
private def d409 : DesubTree := (DG 1 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 6) d409 = true := rfl
private def d380_l6 : List DesubTree := d409 :: d380_l7
private theorem d380_l6_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 6 d380_l6 = true := checkDesubChildren_cons_of d409_ok d380_l7_ok
private def d410 : DesubTree := (DG 1 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 5) d410 = true := rfl
private def d380_l5 : List DesubTree := d410 :: d380_l6
private theorem d380_l5_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 5 d380_l5 = true := checkDesubChildren_cons_of d410_ok d380_l6_ok
private def d411 : DesubTree := (DG 1 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 4) d411 = true := rfl
private def d380_l4 : List DesubTree := d411 :: d380_l5
private theorem d380_l4_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 4 d380_l4 = true := checkDesubChildren_cons_of d411_ok d380_l5_ok
private def d412 : DesubTree := (DG 1 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 3) d412 = true := rfl
private def d380_l3 : List DesubTree := d412 :: d380_l4
private theorem d380_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 3 d380_l3 = true := checkDesubChildren_cons_of d412_ok d380_l4_ok
private def d413 : DesubTree := (DG 1 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 2) d413 = true := rfl
private def d380_l2 : List DesubTree := d413 :: d380_l3
private theorem d380_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 2 d380_l2 = true := checkDesubChildren_cons_of d413_ok d380_l3_ok
private def d414 : DesubTree := (DG 1 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 1) d414 = true := rfl
private def d380_l1 : List DesubTree := d414 :: d380_l2
private theorem d380_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 1 d380_l1 = true := checkDesubChildren_cons_of d414_ok d380_l2_ok
private def d415 : DesubTree := (DG 1 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 2).setS 1 0) d415 = true := rfl
private def d380_l0 : List DesubTree := d415 :: d380_l1
private theorem d380_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 2) 1 T 0 d380_l0 = true := checkDesubChildren_cons_of d415_ok d380_l1_ok
private def d380 : DesubTree := BS 1 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 2) d380 = true := checkDesubTree_branchS_of rfl d380_l0_ok
private def d369_l2 : List DesubTree := d380 :: d369_l3
private theorem d369_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 2 d369_l2 = true := checkDesubChildren_cons_of d380_ok d369_l3_ok
private def d416_tl : List DesubTree := [(DG 1 0),(BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 1) 1 T 4 d416_tl = true := rfl
private def d417 : DesubTree := (BP 2 [(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 1).setS 1 3) d417 = true := rfl
private def d416_l3 : List DesubTree := d417 :: d416_tl
private theorem d416_l3_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 1) 1 T 3 d416_l3 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d418 : DesubTree := (DG 1 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 1).setS 1 2) d418 = true := rfl
private def d416_l2 : List DesubTree := d418 :: d416_l3
private theorem d416_l2_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 1) 1 T 2 d416_l2 = true := checkDesubChildren_cons_of d418_ok d416_l3_ok
private def d419 : DesubTree := (DG 1 0)
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 1).setS 1 1) d419 = true := rfl
private def d416_l1 : List DesubTree := d419 :: d416_l2
private theorem d416_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 1) 1 T 1 d416_l1 = true := checkDesubChildren_cons_of d419_ok d416_l2_ok
private def d420 : DesubTree := (DG 1 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_551 ((A0.setP 0 1).setS 1 0) d420 = true := rfl
private def d416_l0 : List DesubTree := d420 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 (A0.setP 0 1) 1 T 0 d416_l0 = true := checkDesubChildren_cons_of d420_ok d416_l1_ok
private def d416 : DesubTree := BS 1 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 1) d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private def d369_l1 : List DesubTree := d416 :: d369_l2
private theorem d369_l1_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 1 d369_l1 = true := checkDesubChildren_cons_of d416_ok d369_l2_ok
private def d421 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_551 (A0.setP 0 0) d421 = true := rfl
private def d369_l0 : List DesubTree := d421 :: d369_l1
private theorem d369_l0_ok : checkDesubChildren certSigmaS1Tbl st_551 A0 0 F 0 d369_l0 = true := checkDesubChildren_cons_of d421_ok d369_l1_ok
private def d369 : DesubTree := BP 0 d369_l0
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_551 A0 d369 = true := checkDesubTree_branchP_of rfl d369_l0_ok
private theorem st_551_ok : ∃ st mv, certSigmaS1Tbl.get 551 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_551) (mv := MD d369) rfl (checkSigmaMove_desub_of rfl d369_ok)

private def st_552 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T])] 7)
private def d422_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d422_tl_ok : checkDesubChildren certSigmaS1Tbl st_552 A0 0 T 2 d422_tl = true := rfl
private def d423_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d423_tl_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 7 d423_tl = true := rfl
private def d424_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d424_tl_ok : checkDesubChildren certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 6) 1 T 0 d424_tl = true := rfl
private def d424 : DesubTree := BS 1 d424_tl
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 6) d424 = true := checkDesubTree_branchS_of rfl d424_tl_ok
private def d423_l6 : List DesubTree := d424 :: d423_tl
private theorem d423_l6_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 6 d423_l6 = true := checkDesubChildren_cons_of d424_ok d423_tl_ok
private def d425 : DesubTree := (DG 2 1)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 5) d425 = true := rfl
private def d423_l5 : List DesubTree := d425 :: d423_l6
private theorem d423_l5_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 5 d423_l5 = true := checkDesubChildren_cons_of d425_ok d423_l6_ok
private def d426 : DesubTree := (DG 2 1)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 4) d426 = true := rfl
private def d423_l4 : List DesubTree := d426 :: d423_l5
private theorem d423_l4_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 4 d423_l4 = true := checkDesubChildren_cons_of d426_ok d423_l5_ok
private def d427 : DesubTree := (DG 2 1)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 3) d427 = true := rfl
private def d423_l3 : List DesubTree := d427 :: d423_l4
private theorem d423_l3_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 3 d423_l3 = true := checkDesubChildren_cons_of d427_ok d423_l4_ok
private def d428 : DesubTree := (DG 2 1)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 2) d428 = true := rfl
private def d423_l2 : List DesubTree := d428 :: d423_l3
private theorem d423_l2_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 2 d423_l2 = true := checkDesubChildren_cons_of d428_ok d423_l3_ok
private def d429 : DesubTree := (DG 2 1)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 1) d429 = true := rfl
private def d423_l1 : List DesubTree := d429 :: d423_l2
private theorem d423_l1_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 1 d423_l1 = true := checkDesubChildren_cons_of d429_ok d423_l2_ok
private def d430 : DesubTree := (DG 2 1)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_552 ((A0.setS 0 1).setP 1 0) d430 = true := rfl
private def d423_l0 : List DesubTree := d430 :: d423_l1
private theorem d423_l0_ok : checkDesubChildren certSigmaS1Tbl st_552 (A0.setS 0 1) 1 F 0 d423_l0 = true := checkDesubChildren_cons_of d430_ok d423_l1_ok
private def d423 : DesubTree := BP 1 d423_l0
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_552 (A0.setS 0 1) d423 = true := checkDesubTree_branchP_of rfl d423_l0_ok
private def d422_l1 : List DesubTree := d423 :: d422_tl
private theorem d422_l1_ok : checkDesubChildren certSigmaS1Tbl st_552 A0 0 T 1 d422_l1 = true := checkDesubChildren_cons_of d423_ok d422_tl_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_552 (A0.setS 0 0) d431 = true := rfl
private def d422_l0 : List DesubTree := d431 :: d422_l1
private theorem d422_l0_ok : checkDesubChildren certSigmaS1Tbl st_552 A0 0 T 0 d422_l0 = true := checkDesubChildren_cons_of d431_ok d422_l1_ok
private def d422 : DesubTree := BS 0 d422_l0
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_552 A0 d422 = true := checkDesubTree_branchS_of rfl d422_l0_ok
private theorem st_552_ok : ∃ st mv, certSigmaS1Tbl.get 552 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_552) (mv := MD d422) rfl (checkSigmaMove_desub_of rfl d422_ok)

private def st_553 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T])] 7)
private def d432_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS1Tbl st_553 A0 0 T 1 d432_tl = true := rfl
private def d433_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS1Tbl st_553 (A0.setS 0 0) 1 F 1 d433_tl = true := rfl
private def d434_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 2 [(DN (SW 2 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl st_553 ((A0.setS 0 0).setP 1 0) 1 T 0 d434_tl = true := rfl
private def d434 : DesubTree := BS 1 d434_tl
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_553 ((A0.setS 0 0).setP 1 0) d434 = true := checkDesubTree_branchS_of rfl d434_tl_ok
private def d433_l0 : List DesubTree := d434 :: d433_tl
private theorem d433_l0_ok : checkDesubChildren certSigmaS1Tbl st_553 (A0.setS 0 0) 1 F 0 d433_l0 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d433 : DesubTree := BP 1 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_553 (A0.setS 0 0) d433 = true := checkDesubTree_branchP_of rfl d433_l0_ok
private def d432_l0 : List DesubTree := d433 :: d432_tl
private theorem d432_l0_ok : checkDesubChildren certSigmaS1Tbl st_553 A0 0 T 0 d432_l0 = true := checkDesubChildren_cons_of d433_ok d432_tl_ok
private def d432 : DesubTree := BS 0 d432_l0
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_553 A0 d432 = true := checkDesubTree_branchS_of rfl d432_l0_ok
private theorem st_553_ok : ∃ st mv, certSigmaS1Tbl.get 553 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_553) (mv := MD d432) rfl (checkSigmaMove_desub_of rfl d432_ok)

private def st_554 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d435_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS1Tbl st_554 A0 0 T 0 d435_tl = true := rfl
private def d435 : DesubTree := BS 0 d435_tl
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_554 A0 d435 = true := checkDesubTree_branchS_of rfl d435_tl_ok
private theorem st_554_ok : ∃ st mv, certSigmaS1Tbl.get 554 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_554) (mv := MD d435) rfl (checkSigmaMove_desub_of rfl d435_ok)

private def st_555 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 3)
private def d436_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 185 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d436_tl_ok : checkDesubChildren certSigmaS1Tbl st_555 A0 0 T 0 d436_tl = true := rfl
private def d436 : DesubTree := BS 0 d436_tl
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_555 A0 d436 = true := checkDesubTree_branchS_of rfl d436_tl_ok
private theorem st_555_ok : ∃ st mv, certSigmaS1Tbl.get 555 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_555) (mv := MD d436) rfl (checkSigmaMove_desub_of rfl d436_ok)

private def st_556 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T])] 7)
private def d437_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d437_tl_ok : checkDesubChildren certSigmaS1Tbl st_556 A0 0 T 1 d437_tl = true := rfl
private def d438_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d438_tl_ok : checkDesubChildren certSigmaS1Tbl st_556 (A0.setS 0 0) 1 F 1 d438_tl = true := rfl
private def d439_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 2 [(DN (SW 3 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d439_tl_ok : checkDesubChildren certSigmaS1Tbl st_556 ((A0.setS 0 0).setP 1 0) 1 T 0 d439_tl = true := rfl
private def d439 : DesubTree := BS 1 d439_tl
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_556 ((A0.setS 0 0).setP 1 0) d439 = true := checkDesubTree_branchS_of rfl d439_tl_ok
private def d438_l0 : List DesubTree := d439 :: d438_tl
private theorem d438_l0_ok : checkDesubChildren certSigmaS1Tbl st_556 (A0.setS 0 0) 1 F 0 d438_l0 = true := checkDesubChildren_cons_of d439_ok d438_tl_ok
private def d438 : DesubTree := BP 1 d438_l0
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_556 (A0.setS 0 0) d438 = true := checkDesubTree_branchP_of rfl d438_l0_ok
private def d437_l0 : List DesubTree := d438 :: d437_tl
private theorem d437_l0_ok : checkDesubChildren certSigmaS1Tbl st_556 A0 0 T 0 d437_l0 = true := checkDesubChildren_cons_of d438_ok d437_tl_ok
private def d437 : DesubTree := BS 0 d437_l0
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_556 A0 d437 = true := checkDesubTree_branchS_of rfl d437_l0_ok
private theorem st_556_ok : ∃ st mv, certSigmaS1Tbl.get 556 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_556) (mv := MD d437) rfl (checkSigmaMove_desub_of rfl d437_ok)

private def st_557 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d440_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d440_tl_ok : checkDesubChildren certSigmaS1Tbl st_557 A0 0 T 0 d440_tl = true := rfl
private def d440 : DesubTree := BS 0 d440_tl
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_557 A0 d440 = true := checkDesubTree_branchS_of rfl d440_tl_ok
private theorem st_557_ok : ∃ st mv, certSigmaS1Tbl.get 557 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_557) (mv := MD d440) rfl (checkSigmaMove_desub_of rfl d440_ok)

private def st_558 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 3)
private def d441_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 194 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d441_tl_ok : checkDesubChildren certSigmaS1Tbl st_558 A0 0 T 0 d441_tl = true := rfl
private def d441 : DesubTree := BS 0 d441_tl
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_558 A0 d441 = true := checkDesubTree_branchS_of rfl d441_tl_ok
private theorem st_558_ok : ∃ st mv, certSigmaS1Tbl.get 558 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_558) (mv := MD d441) rfl (checkSigmaMove_desub_of rfl d441_ok)

private def st_559 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 7)
private def d442_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d442_tl_ok : checkDesubChildren certSigmaS1Tbl st_559 A0 0 T 1 d442_tl = true := rfl
private def d443_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d443_tl_ok : checkDesubChildren certSigmaS1Tbl st_559 (A0.setS 0 0) 1 F 1 d443_tl = true := rfl
private def d444_tl : List DesubTree := [(BP 0 [(BS 2 [(BP 2 [(DN (SW 98 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d444_tl_ok : checkDesubChildren certSigmaS1Tbl st_559 ((A0.setS 0 0).setP 1 0) 1 T 0 d444_tl = true := rfl
private def d444 : DesubTree := BS 1 d444_tl
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_559 ((A0.setS 0 0).setP 1 0) d444 = true := checkDesubTree_branchS_of rfl d444_tl_ok
private def d443_l0 : List DesubTree := d444 :: d443_tl
private theorem d443_l0_ok : checkDesubChildren certSigmaS1Tbl st_559 (A0.setS 0 0) 1 F 0 d443_l0 = true := checkDesubChildren_cons_of d444_ok d443_tl_ok
private def d443 : DesubTree := BP 1 d443_l0
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_559 (A0.setS 0 0) d443 = true := checkDesubTree_branchP_of rfl d443_l0_ok
private def d442_l0 : List DesubTree := d443 :: d442_tl
private theorem d442_l0_ok : checkDesubChildren certSigmaS1Tbl st_559 A0 0 T 0 d442_l0 = true := checkDesubChildren_cons_of d443_ok d442_tl_ok
private def d442 : DesubTree := BS 0 d442_l0
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_559 A0 d442 = true := checkDesubTree_branchS_of rfl d442_l0_ok
private theorem st_559_ok : ∃ st mv, certSigmaS1Tbl.get 559 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_559) (mv := MD d442) rfl (checkSigmaMove_desub_of rfl d442_ok)

private def st_560 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d445_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 641 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS1Tbl st_560 A0 0 T 0 d445_tl = true := rfl
private def d445 : DesubTree := BS 0 d445_tl
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_560 A0 d445 = true := checkDesubTree_branchS_of rfl d445_tl_ok
private theorem st_560_ok : ∃ st mv, certSigmaS1Tbl.get 560 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_560) (mv := MD d445) rfl (checkSigmaMove_desub_of rfl d445_ok)

private def st_561 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d446_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 642 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS1Tbl st_561 A0 0 T 0 d446_tl = true := rfl
private def d446 : DesubTree := BS 0 d446_tl
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_561 A0 d446 = true := checkDesubTree_branchS_of rfl d446_tl_ok
private theorem st_561_ok : ∃ st mv, certSigmaS1Tbl.get 561 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_561) (mv := MD d446) rfl (checkSigmaMove_desub_of rfl d446_ok)

private def st_562 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F])] 7)
private def d447_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS1Tbl st_562 A0 0 T 3 d447_tl = true := rfl
private def d448_tl : List DesubTree := [(DG 2 1)]
private theorem d448_tl_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 8 d448_tl = true := rfl
private def d449_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d449_tl_ok : checkDesubChildren certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 7) 1 T 0 d449_tl = true := rfl
private def d449 : DesubTree := BS 1 d449_tl
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 7) d449 = true := checkDesubTree_branchS_of rfl d449_tl_ok
private def d448_l7 : List DesubTree := d449 :: d448_tl
private theorem d448_l7_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 7 d448_l7 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d450 : DesubTree := (DG 2 1)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 6) d450 = true := rfl
private def d448_l6 : List DesubTree := d450 :: d448_l7
private theorem d448_l6_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 6 d448_l6 = true := checkDesubChildren_cons_of d450_ok d448_l7_ok
private def d451 : DesubTree := (DG 2 1)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 5) d451 = true := rfl
private def d448_l5 : List DesubTree := d451 :: d448_l6
private theorem d448_l5_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 5 d448_l5 = true := checkDesubChildren_cons_of d451_ok d448_l6_ok
private def d452 : DesubTree := (DG 2 1)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 4) d452 = true := rfl
private def d448_l4 : List DesubTree := d452 :: d448_l5
private theorem d448_l4_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 4 d448_l4 = true := checkDesubChildren_cons_of d452_ok d448_l5_ok
private def d453 : DesubTree := (DG 2 1)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 3) d453 = true := rfl
private def d448_l3 : List DesubTree := d453 :: d448_l4
private theorem d448_l3_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 3 d448_l3 = true := checkDesubChildren_cons_of d453_ok d448_l4_ok
private def d454 : DesubTree := (DG 2 1)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 2) d454 = true := rfl
private def d448_l2 : List DesubTree := d454 :: d448_l3
private theorem d448_l2_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 2 d448_l2 = true := checkDesubChildren_cons_of d454_ok d448_l3_ok
private def d455 : DesubTree := (DG 2 1)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 1) d455 = true := rfl
private def d448_l1 : List DesubTree := d455 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 1 d448_l1 = true := checkDesubChildren_cons_of d455_ok d448_l2_ok
private def d456 : DesubTree := (DG 2 1)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_562 ((A0.setS 0 2).setP 1 0) d456 = true := rfl
private def d448_l0 : List DesubTree := d456 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS1Tbl st_562 (A0.setS 0 2) 1 F 0 d448_l0 = true := checkDesubChildren_cons_of d456_ok d448_l1_ok
private def d448 : DesubTree := BP 1 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_562 (A0.setS 0 2) d448 = true := checkDesubTree_branchP_of rfl d448_l0_ok
private def d447_l2 : List DesubTree := d448 :: d447_tl
private theorem d447_l2_ok : checkDesubChildren certSigmaS1Tbl st_562 A0 0 T 2 d447_l2 = true := checkDesubChildren_cons_of d448_ok d447_tl_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_562 (A0.setS 0 1) d457 = true := rfl
private def d447_l1 : List DesubTree := d457 :: d447_l2
private theorem d447_l1_ok : checkDesubChildren certSigmaS1Tbl st_562 A0 0 T 1 d447_l1 = true := checkDesubChildren_cons_of d457_ok d447_l2_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_562 (A0.setS 0 0) d458 = true := rfl
private def d447_l0 : List DesubTree := d458 :: d447_l1
private theorem d447_l0_ok : checkDesubChildren certSigmaS1Tbl st_562 A0 0 T 0 d447_l0 = true := checkDesubChildren_cons_of d458_ok d447_l1_ok
private def d447 : DesubTree := BS 0 d447_l0
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_562 A0 d447 = true := checkDesubTree_branchS_of rfl d447_l0_ok
private theorem st_562_ok : ∃ st mv, certSigmaS1Tbl.get 562 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_562) (mv := MD d447) rfl (checkSigmaMove_desub_of rfl d447_ok)

private def st_563 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F])] 7)
private def d459_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d459_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 A0 0 F 2 d459_tl = true := rfl
private def d460_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 6 d460_tl = true := rfl
private def d461_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d461_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 5) 1 F 2 d461_tl = true := rfl
private def d462_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 4 d462_tl = true := rfl
private def d463 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 3) d463 = true := rfl
private def d462_l3 : List DesubTree := d463 :: d462_tl
private theorem d462_l3_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 3 d462_l3 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 2) d464 = true := rfl
private def d462_l2 : List DesubTree := d464 :: d462_l3
private theorem d462_l2_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 2 d462_l2 = true := checkDesubChildren_cons_of d464_ok d462_l3_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 1) d465 = true := rfl
private def d462_l1 : List DesubTree := d465 :: d462_l2
private theorem d462_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 1 d462_l1 = true := checkDesubChildren_cons_of d465_ok d462_l2_ok
private def d466 : DesubTree := (DL 0)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 0) d466 = true := rfl
private def d462_l0 : List DesubTree := d466 :: d462_l1
private theorem d462_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 0 d462_l0 = true := checkDesubChildren_cons_of d466_ok d462_l1_ok
private def d462 : DesubTree := BS 0 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 1) d462 = true := checkDesubTree_branchS_of rfl d462_l0_ok
private def d461_l1 : List DesubTree := d462 :: d461_tl
private theorem d461_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 5) 1 F 1 d461_l1 = true := checkDesubChildren_cons_of d462_ok d461_tl_ok
private def d467 : DesubTree := (DR 4)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 5).setP 1 0) d467 = true := rfl
private def d461_l0 : List DesubTree := d467 :: d461_l1
private theorem d461_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 5) 1 F 0 d461_l0 = true := checkDesubChildren_cons_of d467_ok d461_l1_ok
private def d461 : DesubTree := BP 1 d461_l0
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 5) d461 = true := checkDesubTree_branchP_of rfl d461_l0_ok
private def d460_l5 : List DesubTree := d461 :: d460_tl
private theorem d460_l5_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 5 d460_l5 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d468 : DesubTree := (DG 2 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 4) d468 = true := rfl
private def d460_l4 : List DesubTree := d468 :: d460_l5
private theorem d460_l4_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 4 d460_l4 = true := checkDesubChildren_cons_of d468_ok d460_l5_ok
private def d469_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d469_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 3) 1 F 2 d469_tl = true := rfl
private def d470_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 4 d470_tl = true := rfl
private def d471 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 3) d471 = true := rfl
private def d470_l3 : List DesubTree := d471 :: d470_tl
private theorem d470_l3_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 3 d470_l3 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 2) d472 = true := rfl
private def d470_l2 : List DesubTree := d472 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 2 d470_l2 = true := checkDesubChildren_cons_of d472_ok d470_l3_ok
private def d473 : DesubTree := (DL 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 1) d473 = true := rfl
private def d470_l1 : List DesubTree := d473 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 1 d470_l1 = true := checkDesubChildren_cons_of d473_ok d470_l2_ok
private def d474 : DesubTree := (DL 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_563 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 0) d474 = true := rfl
private def d470_l0 : List DesubTree := d474 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 0 d470_l0 = true := checkDesubChildren_cons_of d474_ok d470_l1_ok
private def d470 : DesubTree := BS 0 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 1) d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private def d469_l1 : List DesubTree := d470 :: d469_tl
private theorem d469_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 3) 1 F 1 d469_l1 = true := checkDesubChildren_cons_of d470_ok d469_tl_ok
private def d475 : DesubTree := (DR 4)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_563 (((A0.setP 0 1).setS 1 3).setP 1 0) d475 = true := rfl
private def d469_l0 : List DesubTree := d475 :: d469_l1
private theorem d469_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 3) 1 F 0 d469_l0 = true := checkDesubChildren_cons_of d475_ok d469_l1_ok
private def d469 : DesubTree := BP 1 d469_l0
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 3) d469 = true := checkDesubTree_branchP_of rfl d469_l0_ok
private def d460_l3 : List DesubTree := d469 :: d460_l4
private theorem d460_l3_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 3 d460_l3 = true := checkDesubChildren_cons_of d469_ok d460_l4_ok
private def d476 : DesubTree := (DG 2 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 2) d476 = true := rfl
private def d460_l2 : List DesubTree := d476 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 2 d460_l2 = true := checkDesubChildren_cons_of d476_ok d460_l3_ok
private def d477 : DesubTree := (DG 2 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 1) d477 = true := rfl
private def d460_l1 : List DesubTree := d477 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 1 d460_l1 = true := checkDesubChildren_cons_of d477_ok d460_l2_ok
private def d478 : DesubTree := (DG 2 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_563 ((A0.setP 0 1).setS 1 0) d478 = true := rfl
private def d460_l0 : List DesubTree := d478 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 (A0.setP 0 1) 1 T 0 d460_l0 = true := checkDesubChildren_cons_of d478_ok d460_l1_ok
private def d460 : DesubTree := BS 1 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_563 (A0.setP 0 1) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d459_l1 : List DesubTree := d460 :: d459_tl
private theorem d459_l1_ok : checkDesubChildren certSigmaS1Tbl st_563 A0 0 F 1 d459_l1 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d479 : DesubTree := (DR 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_563 (A0.setP 0 0) d479 = true := rfl
private def d459_l0 : List DesubTree := d479 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS1Tbl st_563 A0 0 F 0 d459_l0 = true := checkDesubChildren_cons_of d479_ok d459_l1_ok
private def d459 : DesubTree := BP 0 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_563 A0 d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private theorem st_563_ok : ∃ st mv, certSigmaS1Tbl.get 563 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_563) (mv := MD d459) rfl (checkSigmaMove_desub_of rfl d459_ok)

private def st_564 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d480_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS1Tbl st_564 A0 0 F 2 d480_tl = true := rfl
private def d481_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS1Tbl st_564 (A0.setP 0 1) 0 T 4 d481_tl = true := rfl
private def d482 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_564 ((A0.setP 0 1).setS 0 3) d482 = true := rfl
private def d481_l3 : List DesubTree := d482 :: d481_tl
private theorem d481_l3_ok : checkDesubChildren certSigmaS1Tbl st_564 (A0.setP 0 1) 0 T 3 d481_l3 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_564 ((A0.setP 0 1).setS 0 2) d483 = true := rfl
private def d481_l2 : List DesubTree := d483 :: d481_l3
private theorem d481_l2_ok : checkDesubChildren certSigmaS1Tbl st_564 (A0.setP 0 1) 0 T 2 d481_l2 = true := checkDesubChildren_cons_of d483_ok d481_l3_ok
private def d484 : DesubTree := (DL 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_564 ((A0.setP 0 1).setS 0 1) d484 = true := rfl
private def d481_l1 : List DesubTree := d484 :: d481_l2
private theorem d481_l1_ok : checkDesubChildren certSigmaS1Tbl st_564 (A0.setP 0 1) 0 T 1 d481_l1 = true := checkDesubChildren_cons_of d484_ok d481_l2_ok
private def d485 : DesubTree := (DL 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_564 ((A0.setP 0 1).setS 0 0) d485 = true := rfl
private def d481_l0 : List DesubTree := d485 :: d481_l1
private theorem d481_l0_ok : checkDesubChildren certSigmaS1Tbl st_564 (A0.setP 0 1) 0 T 0 d481_l0 = true := checkDesubChildren_cons_of d485_ok d481_l1_ok
private def d481 : DesubTree := BS 0 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_564 (A0.setP 0 1) d481 = true := checkDesubTree_branchS_of rfl d481_l0_ok
private def d480_l1 : List DesubTree := d481 :: d480_tl
private theorem d480_l1_ok : checkDesubChildren certSigmaS1Tbl st_564 A0 0 F 1 d480_l1 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d486 : DesubTree := (DR 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_564 (A0.setP 0 0) d486 = true := rfl
private def d480_l0 : List DesubTree := d486 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS1Tbl st_564 A0 0 F 0 d480_l0 = true := checkDesubChildren_cons_of d486_ok d480_l1_ok
private def d480 : DesubTree := BP 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_564 A0 d480 = true := checkDesubTree_branchP_of rfl d480_l0_ok
private theorem st_564_ok : ∃ st mv, certSigmaS1Tbl.get 564 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_564) (mv := MD d480) rfl (checkSigmaMove_desub_of rfl d480_ok)

private def st_565 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 3)
private def d487_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl st_565 A0 0 F 2 d487_tl = true := rfl
private def d488_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl st_565 (A0.setP 0 1) 0 T 4 d488_tl = true := rfl
private def d489 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_565 ((A0.setP 0 1).setS 0 3) d489 = true := rfl
private def d488_l3 : List DesubTree := d489 :: d488_tl
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl st_565 (A0.setP 0 1) 0 T 3 d488_l3 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_565 ((A0.setP 0 1).setS 0 2) d490 = true := rfl
private def d488_l2 : List DesubTree := d490 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl st_565 (A0.setP 0 1) 0 T 2 d488_l2 = true := checkDesubChildren_cons_of d490_ok d488_l3_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_565 ((A0.setP 0 1).setS 0 1) d491 = true := rfl
private def d488_l1 : List DesubTree := d491 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl st_565 (A0.setP 0 1) 0 T 1 d488_l1 = true := checkDesubChildren_cons_of d491_ok d488_l2_ok
private def d492 : DesubTree := (DL 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_565 ((A0.setP 0 1).setS 0 0) d492 = true := rfl
private def d488_l0 : List DesubTree := d492 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl st_565 (A0.setP 0 1) 0 T 0 d488_l0 = true := checkDesubChildren_cons_of d492_ok d488_l1_ok
private def d488 : DesubTree := BS 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_565 (A0.setP 0 1) d488 = true := checkDesubTree_branchS_of rfl d488_l0_ok
private def d487_l1 : List DesubTree := d488 :: d487_tl
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl st_565 A0 0 F 1 d487_l1 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d493 : DesubTree := (DR 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_565 (A0.setP 0 0) d493 = true := rfl
private def d487_l0 : List DesubTree := d493 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl st_565 A0 0 F 0 d487_l0 = true := checkDesubChildren_cons_of d493_ok d487_l1_ok
private def d487 : DesubTree := BP 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_565 A0 d487 = true := checkDesubTree_branchP_of rfl d487_l0_ok
private theorem st_565_ok : ∃ st mv, certSigmaS1Tbl.get 565 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_565) (mv := MD d487) rfl (checkSigmaMove_desub_of rfl d487_ok)

private def st_566 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 7)
private def d494_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 6 d494_tl = true := rfl
private def d495_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d495_tl_ok : checkDesubChildren certSigmaS1Tbl st_566 (A0.setS 0 5) 1 F 2 d495_tl = true := rfl
private def d496_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d496_tl_ok : checkDesubChildren certSigmaS1Tbl st_566 ((A0.setS 0 5).setP 1 1) 1 T 0 d496_tl = true := rfl
private def d496 : DesubTree := BS 1 d496_tl
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_566 ((A0.setS 0 5).setP 1 1) d496 = true := checkDesubTree_branchS_of rfl d496_tl_ok
private def d495_l1 : List DesubTree := d496 :: d495_tl
private theorem d495_l1_ok : checkDesubChildren certSigmaS1Tbl st_566 (A0.setS 0 5) 1 F 1 d495_l1 = true := checkDesubChildren_cons_of d496_ok d495_tl_ok
private def d497 : DesubTree := (DG 2 1)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_566 ((A0.setS 0 5).setP 1 0) d497 = true := rfl
private def d495_l0 : List DesubTree := d497 :: d495_l1
private theorem d495_l0_ok : checkDesubChildren certSigmaS1Tbl st_566 (A0.setS 0 5) 1 F 0 d495_l0 = true := checkDesubChildren_cons_of d497_ok d495_l1_ok
private def d495 : DesubTree := BP 1 d495_l0
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 5) d495 = true := checkDesubTree_branchP_of rfl d495_l0_ok
private def d494_l5 : List DesubTree := d495 :: d494_tl
private theorem d494_l5_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 5 d494_l5 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 4) d498 = true := rfl
private def d494_l4 : List DesubTree := d498 :: d494_l5
private theorem d494_l4_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 4 d494_l4 = true := checkDesubChildren_cons_of d498_ok d494_l5_ok
private def d499 : DesubTree := (DL 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 3) d499 = true := rfl
private def d494_l3 : List DesubTree := d499 :: d494_l4
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 3 d494_l3 = true := checkDesubChildren_cons_of d499_ok d494_l4_ok
private def d500 : DesubTree := (DL 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 2) d500 = true := rfl
private def d494_l2 : List DesubTree := d500 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 2 d494_l2 = true := checkDesubChildren_cons_of d500_ok d494_l3_ok
private def d501 : DesubTree := (DL 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 1) d501 = true := rfl
private def d494_l1 : List DesubTree := d501 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 1 d494_l1 = true := checkDesubChildren_cons_of d501_ok d494_l2_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_566 (A0.setS 0 0) d502 = true := rfl
private def d494_l0 : List DesubTree := d502 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl st_566 A0 0 T 0 d494_l0 = true := checkDesubChildren_cons_of d502_ok d494_l1_ok
private def d494 : DesubTree := BS 0 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_566 A0 d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private theorem st_566_ok : ∃ st mv, certSigmaS1Tbl.get 566 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_566) (mv := MD d494) rfl (checkSigmaMove_desub_of rfl d494_ok)

private def st_567 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d503_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d503_tl_ok : checkDesubChildren certSigmaS1Tbl st_567 A0 0 T 0 d503_tl = true := rfl
private def d503 : DesubTree := BS 0 d503_tl
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_567 A0 d503 = true := checkDesubTree_branchS_of rfl d503_tl_ok
private theorem st_567_ok : ∃ st mv, certSigmaS1Tbl.get 567 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_567) (mv := MD d503) rfl (checkSigmaMove_desub_of rfl d503_ok)

private def st_568 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 3)
private def d504_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d504_tl_ok : checkDesubChildren certSigmaS1Tbl st_568 A0 0 T 0 d504_tl = true := rfl
private def d504 : DesubTree := BS 0 d504_tl
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_568 A0 d504 = true := checkDesubTree_branchS_of rfl d504_tl_ok
private theorem st_568_ok : ∃ st mv, certSigmaS1Tbl.get 568 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_568) (mv := MD d504) rfl (checkSigmaMove_desub_of rfl d504_ok)

private def st_569 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 7)
private def d505_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d505_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 A0 0 F 4 d505_tl = true := rfl
private def d506_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d506_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 8 d506_tl = true := rfl
private def d507_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d507_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) 1 F 4 d507_tl = true := rfl
private def d508_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 5 d508_tl = true := rfl
private def d509 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 4) d509 = true := rfl
private def d508_l4 : List DesubTree := d509 :: d508_tl
private theorem d508_l4_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 4 d508_l4 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 3) d510 = true := rfl
private def d508_l3 : List DesubTree := d510 :: d508_l4
private theorem d508_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 3 d508_l3 = true := checkDesubChildren_cons_of d510_ok d508_l4_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 2) d511 = true := rfl
private def d508_l2 : List DesubTree := d511 :: d508_l3
private theorem d508_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 2 d508_l2 = true := checkDesubChildren_cons_of d511_ok d508_l3_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 1) d512 = true := rfl
private def d508_l1 : List DesubTree := d512 :: d508_l2
private theorem d508_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 1 d508_l1 = true := checkDesubChildren_cons_of d512_ok d508_l2_ok
private def d513 : DesubTree := (DG 1 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 0) d513 = true := rfl
private def d508_l0 : List DesubTree := d513 :: d508_l1
private theorem d508_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 0 d508_l0 = true := checkDesubChildren_cons_of d513_ok d508_l1_ok
private def d508 : DesubTree := BS 0 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 3) d508 = true := checkDesubTree_branchS_of rfl d508_l0_ok
private def d507_l3 : List DesubTree := d508 :: d507_tl
private theorem d507_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) 1 F 3 d507_l3 = true := checkDesubChildren_cons_of d508_ok d507_tl_ok
private def d514 : DesubTree := (DR 4)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 2) d514 = true := rfl
private def d507_l2 : List DesubTree := d514 :: d507_l3
private theorem d507_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) 1 F 2 d507_l2 = true := checkDesubChildren_cons_of d514_ok d507_l3_ok
private def d515 : DesubTree := (DG 6 0)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 1) d515 = true := rfl
private def d507_l1 : List DesubTree := d515 :: d507_l2
private theorem d507_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) 1 F 1 d507_l1 = true := checkDesubChildren_cons_of d515_ok d507_l2_ok
private def d516 : DesubTree := (DR 4)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 7).setP 1 0) d516 = true := rfl
private def d507_l0 : List DesubTree := d516 :: d507_l1
private theorem d507_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) 1 F 0 d507_l0 = true := checkDesubChildren_cons_of d516_ok d507_l1_ok
private def d507 : DesubTree := BP 1 d507_l0
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 7) d507 = true := checkDesubTree_branchP_of rfl d507_l0_ok
private def d506_l7 : List DesubTree := d507 :: d506_tl
private theorem d506_l7_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 7 d506_l7 = true := checkDesubChildren_cons_of d507_ok d506_tl_ok
private def d517 : DesubTree := (DG 2 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 6) d517 = true := rfl
private def d506_l6 : List DesubTree := d517 :: d506_l7
private theorem d506_l6_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 6 d506_l6 = true := checkDesubChildren_cons_of d517_ok d506_l7_ok
private def d518 : DesubTree := (DG 2 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 5) d518 = true := rfl
private def d506_l5 : List DesubTree := d518 :: d506_l6
private theorem d506_l5_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 5 d506_l5 = true := checkDesubChildren_cons_of d518_ok d506_l6_ok
private def d519_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d519_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) 1 F 4 d519_tl = true := rfl
private def d520_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 5 d520_tl = true := rfl
private def d521 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 4) d521 = true := rfl
private def d520_l4 : List DesubTree := d521 :: d520_tl
private theorem d520_l4_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 4 d520_l4 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d522 : DesubTree := (DL 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 3) d522 = true := rfl
private def d520_l3 : List DesubTree := d522 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 3 d520_l3 = true := checkDesubChildren_cons_of d522_ok d520_l4_ok
private def d523 : DesubTree := (DL 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 2) d523 = true := rfl
private def d520_l2 : List DesubTree := d523 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 2 d520_l2 = true := checkDesubChildren_cons_of d523_ok d520_l3_ok
private def d524 : DesubTree := (DL 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 1) d524 = true := rfl
private def d520_l1 : List DesubTree := d524 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 1 d520_l1 = true := checkDesubChildren_cons_of d524_ok d520_l2_ok
private def d525 : DesubTree := (DG 1 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_569 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 0) d525 = true := rfl
private def d520_l0 : List DesubTree := d525 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 0 d520_l0 = true := checkDesubChildren_cons_of d525_ok d520_l1_ok
private def d520 : DesubTree := BS 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 3) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d519_l3 : List DesubTree := d520 :: d519_tl
private theorem d519_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) 1 F 3 d519_l3 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d526 : DesubTree := (DR 4)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 2) d526 = true := rfl
private def d519_l2 : List DesubTree := d526 :: d519_l3
private theorem d519_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) 1 F 2 d519_l2 = true := checkDesubChildren_cons_of d526_ok d519_l3_ok
private def d527 : DesubTree := (DG 6 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 1) d527 = true := rfl
private def d519_l1 : List DesubTree := d527 :: d519_l2
private theorem d519_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) 1 F 1 d519_l1 = true := checkDesubChildren_cons_of d527_ok d519_l2_ok
private def d528 : DesubTree := (DR 4)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_569 (((A0.setP 0 3).setS 1 4).setP 1 0) d528 = true := rfl
private def d519_l0 : List DesubTree := d528 :: d519_l1
private theorem d519_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) 1 F 0 d519_l0 = true := checkDesubChildren_cons_of d528_ok d519_l1_ok
private def d519 : DesubTree := BP 1 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 4) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d506_l4 : List DesubTree := d519 :: d506_l5
private theorem d506_l4_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 4 d506_l4 = true := checkDesubChildren_cons_of d519_ok d506_l5_ok
private def d529 : DesubTree := (DG 2 0)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 3) d529 = true := rfl
private def d506_l3 : List DesubTree := d529 :: d506_l4
private theorem d506_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 3 d506_l3 = true := checkDesubChildren_cons_of d529_ok d506_l4_ok
private def d530 : DesubTree := (DG 2 0)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 2) d530 = true := rfl
private def d506_l2 : List DesubTree := d530 :: d506_l3
private theorem d506_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 2 d506_l2 = true := checkDesubChildren_cons_of d530_ok d506_l3_ok
private def d531 : DesubTree := (DG 2 0)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 1) d531 = true := rfl
private def d506_l1 : List DesubTree := d531 :: d506_l2
private theorem d506_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 1 d506_l1 = true := checkDesubChildren_cons_of d531_ok d506_l2_ok
private def d532 : DesubTree := (DG 2 0)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_569 ((A0.setP 0 3).setS 1 0) d532 = true := rfl
private def d506_l0 : List DesubTree := d532 :: d506_l1
private theorem d506_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 (A0.setP 0 3) 1 T 0 d506_l0 = true := checkDesubChildren_cons_of d532_ok d506_l1_ok
private def d506 : DesubTree := BS 1 d506_l0
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_569 (A0.setP 0 3) d506 = true := checkDesubTree_branchS_of rfl d506_l0_ok
private def d505_l3 : List DesubTree := d506 :: d505_tl
private theorem d505_l3_ok : checkDesubChildren certSigmaS1Tbl st_569 A0 0 F 3 d505_l3 = true := checkDesubChildren_cons_of d506_ok d505_tl_ok
private def d533 : DesubTree := (DR 0)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_569 (A0.setP 0 2) d533 = true := rfl
private def d505_l2 : List DesubTree := d533 :: d505_l3
private theorem d505_l2_ok : checkDesubChildren certSigmaS1Tbl st_569 A0 0 F 2 d505_l2 = true := checkDesubChildren_cons_of d533_ok d505_l3_ok
private def d534 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_569 (A0.setP 0 1) d534 = true := rfl
private def d505_l1 : List DesubTree := d534 :: d505_l2
private theorem d505_l1_ok : checkDesubChildren certSigmaS1Tbl st_569 A0 0 F 1 d505_l1 = true := checkDesubChildren_cons_of d534_ok d505_l2_ok
private def d535 : DesubTree := (DR 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_569 (A0.setP 0 0) d535 = true := rfl
private def d505_l0 : List DesubTree := d535 :: d505_l1
private theorem d505_l0_ok : checkDesubChildren certSigmaS1Tbl st_569 A0 0 F 0 d505_l0 = true := checkDesubChildren_cons_of d535_ok d505_l1_ok
private def d505 : DesubTree := BP 0 d505_l0
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_569 A0 d505 = true := checkDesubTree_branchP_of rfl d505_l0_ok
private theorem st_569_ok : ∃ st mv, certSigmaS1Tbl.get 569 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_569) (mv := MD d505) rfl (checkSigmaMove_desub_of rfl d505_ok)

private def st_570 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d536_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS1Tbl st_570 A0 0 F 4 d536_tl = true := rfl
private def d537_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d537_tl_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 5 d537_tl = true := rfl
private def d538 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_570 ((A0.setP 0 3).setS 0 4) d538 = true := rfl
private def d537_l4 : List DesubTree := d538 :: d537_tl
private theorem d537_l4_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 4 d537_l4 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_570 ((A0.setP 0 3).setS 0 3) d539 = true := rfl
private def d537_l3 : List DesubTree := d539 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 3 d537_l3 = true := checkDesubChildren_cons_of d539_ok d537_l4_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_570 ((A0.setP 0 3).setS 0 2) d540 = true := rfl
private def d537_l2 : List DesubTree := d540 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 2 d537_l2 = true := checkDesubChildren_cons_of d540_ok d537_l3_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_570 ((A0.setP 0 3).setS 0 1) d541 = true := rfl
private def d537_l1 : List DesubTree := d541 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 1 d537_l1 = true := checkDesubChildren_cons_of d541_ok d537_l2_ok
private def d542 : DesubTree := (DG 1 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_570 ((A0.setP 0 3).setS 0 0) d542 = true := rfl
private def d537_l0 : List DesubTree := d542 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS1Tbl st_570 (A0.setP 0 3) 0 T 0 d537_l0 = true := checkDesubChildren_cons_of d542_ok d537_l1_ok
private def d537 : DesubTree := BS 0 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_570 (A0.setP 0 3) d537 = true := checkDesubTree_branchS_of rfl d537_l0_ok
private def d536_l3 : List DesubTree := d537 :: d536_tl
private theorem d536_l3_ok : checkDesubChildren certSigmaS1Tbl st_570 A0 0 F 3 d536_l3 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d543 : DesubTree := (DR 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_570 (A0.setP 0 2) d543 = true := rfl
private def d536_l2 : List DesubTree := d543 :: d536_l3
private theorem d536_l2_ok : checkDesubChildren certSigmaS1Tbl st_570 A0 0 F 2 d536_l2 = true := checkDesubChildren_cons_of d543_ok d536_l3_ok
private def d544 : DesubTree := (BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_570 (A0.setP 0 1) d544 = true := rfl
private def d536_l1 : List DesubTree := d544 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS1Tbl st_570 A0 0 F 1 d536_l1 = true := checkDesubChildren_cons_of d544_ok d536_l2_ok
private def d545 : DesubTree := (DR 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_570 (A0.setP 0 0) d545 = true := rfl
private def d536_l0 : List DesubTree := d545 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS1Tbl st_570 A0 0 F 0 d536_l0 = true := checkDesubChildren_cons_of d545_ok d536_l1_ok
private def d536 : DesubTree := BP 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_570 A0 d536 = true := checkDesubTree_branchP_of rfl d536_l0_ok
private theorem st_570_ok : ∃ st mv, certSigmaS1Tbl.get 570 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_570) (mv := MD d536) rfl (checkSigmaMove_desub_of rfl d536_ok)

private def st_571 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 3)
private def d546_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS1Tbl st_571 A0 0 F 4 d546_tl = true := rfl
private def d547_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 5 d547_tl = true := rfl
private def d548 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_571 ((A0.setP 0 3).setS 0 4) d548 = true := rfl
private def d547_l4 : List DesubTree := d548 :: d547_tl
private theorem d547_l4_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 4 d547_l4 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_571 ((A0.setP 0 3).setS 0 3) d549 = true := rfl
private def d547_l3 : List DesubTree := d549 :: d547_l4
private theorem d547_l3_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 3 d547_l3 = true := checkDesubChildren_cons_of d549_ok d547_l4_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_571 ((A0.setP 0 3).setS 0 2) d550 = true := rfl
private def d547_l2 : List DesubTree := d550 :: d547_l3
private theorem d547_l2_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 2 d547_l2 = true := checkDesubChildren_cons_of d550_ok d547_l3_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_571 ((A0.setP 0 3).setS 0 1) d551 = true := rfl
private def d547_l1 : List DesubTree := d551 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 1 d547_l1 = true := checkDesubChildren_cons_of d551_ok d547_l2_ok
private def d552 : DesubTree := (DL 1)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_571 ((A0.setP 0 3).setS 0 0) d552 = true := rfl
private def d547_l0 : List DesubTree := d552 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS1Tbl st_571 (A0.setP 0 3) 0 T 0 d547_l0 = true := checkDesubChildren_cons_of d552_ok d547_l1_ok
private def d547 : DesubTree := BS 0 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_571 (A0.setP 0 3) d547 = true := checkDesubTree_branchS_of rfl d547_l0_ok
private def d546_l3 : List DesubTree := d547 :: d546_tl
private theorem d546_l3_ok : checkDesubChildren certSigmaS1Tbl st_571 A0 0 F 3 d546_l3 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d553 : DesubTree := (DR 0)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_571 (A0.setP 0 2) d553 = true := rfl
private def d546_l2 : List DesubTree := d553 :: d546_l3
private theorem d546_l2_ok : checkDesubChildren certSigmaS1Tbl st_571 A0 0 F 2 d546_l2 = true := checkDesubChildren_cons_of d553_ok d546_l3_ok
private def d554 : DesubTree := (DR 1)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_571 (A0.setP 0 1) d554 = true := rfl
private def d546_l1 : List DesubTree := d554 :: d546_l2
private theorem d546_l1_ok : checkDesubChildren certSigmaS1Tbl st_571 A0 0 F 1 d546_l1 = true := checkDesubChildren_cons_of d554_ok d546_l2_ok
private def d555 : DesubTree := (DR 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_571 (A0.setP 0 0) d555 = true := rfl
private def d546_l0 : List DesubTree := d555 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS1Tbl st_571 A0 0 F 0 d546_l0 = true := checkDesubChildren_cons_of d555_ok d546_l1_ok
private def d546 : DesubTree := BP 0 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_571 A0 d546 = true := checkDesubTree_branchP_of rfl d546_l0_ok
private theorem st_571_ok : ∃ st mv, certSigmaS1Tbl.get 571 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_571) (mv := MD d546) rfl (checkSigmaMove_desub_of rfl d546_ok)

private def st_572 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 7)
private def d556_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d556_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 A0 0 F 2 d556_tl = true := rfl
private def d557_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d557_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 6 d557_tl = true := rfl
private def d558_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 5) 1 F 2 d558_tl = true := rfl
private def d559_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 4 d559_tl = true := rfl
private def d560 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 3) d560 = true := rfl
private def d559_l3 : List DesubTree := d560 :: d559_tl
private theorem d559_l3_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 3 d559_l3 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 2) d561 = true := rfl
private def d559_l2 : List DesubTree := d561 :: d559_l3
private theorem d559_l2_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 2 d559_l2 = true := checkDesubChildren_cons_of d561_ok d559_l3_ok
private def d562 : DesubTree := (DL 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 1) d562 = true := rfl
private def d559_l1 : List DesubTree := d562 :: d559_l2
private theorem d559_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 1 d559_l1 = true := checkDesubChildren_cons_of d562_ok d559_l2_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 5).setP 1 1).setS 0 0) d563 = true := rfl
private def d559_l0 : List DesubTree := d563 :: d559_l1
private theorem d559_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) 0 T 0 d559_l0 = true := checkDesubChildren_cons_of d563_ok d559_l1_ok
private def d559 : DesubTree := BS 0 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 1) d559 = true := checkDesubTree_branchS_of rfl d559_l0_ok
private def d558_l1 : List DesubTree := d559 :: d558_tl
private theorem d558_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 5) 1 F 1 d558_l1 = true := checkDesubChildren_cons_of d559_ok d558_tl_ok
private def d564 : DesubTree := (DR 4)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 5).setP 1 0) d564 = true := rfl
private def d558_l0 : List DesubTree := d564 :: d558_l1
private theorem d558_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 5) 1 F 0 d558_l0 = true := checkDesubChildren_cons_of d564_ok d558_l1_ok
private def d558 : DesubTree := BP 1 d558_l0
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 5) d558 = true := checkDesubTree_branchP_of rfl d558_l0_ok
private def d557_l5 : List DesubTree := d558 :: d557_tl
private theorem d557_l5_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 5 d557_l5 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d565 : DesubTree := (DG 2 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 4) d565 = true := rfl
private def d557_l4 : List DesubTree := d565 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 4 d557_l4 = true := checkDesubChildren_cons_of d565_ok d557_l5_ok
private def d566_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 3) 1 F 2 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 4 d567_tl = true := rfl
private def d568 : DesubTree := (BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 3) d568 = true := rfl
private def d567_l3 : List DesubTree := d568 :: d567_tl
private theorem d567_l3_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 3 d567_l3 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d569 : DesubTree := (DL 0)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 2) d569 = true := rfl
private def d567_l2 : List DesubTree := d569 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 2 d567_l2 = true := checkDesubChildren_cons_of d569_ok d567_l3_ok
private def d570 : DesubTree := (DL 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 1) d570 = true := rfl
private def d567_l1 : List DesubTree := d570 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 1 d567_l1 = true := checkDesubChildren_cons_of d570_ok d567_l2_ok
private def d571 : DesubTree := (DL 0)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_572 ((((A0.setP 0 1).setS 1 3).setP 1 1).setS 0 0) d571 = true := rfl
private def d567_l0 : List DesubTree := d571 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) 0 T 0 d567_l0 = true := checkDesubChildren_cons_of d571_ok d567_l1_ok
private def d567 : DesubTree := BS 0 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 1) d567 = true := checkDesubTree_branchS_of rfl d567_l0_ok
private def d566_l1 : List DesubTree := d567 :: d566_tl
private theorem d566_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 3) 1 F 1 d566_l1 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d572 : DesubTree := (DR 4)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_572 (((A0.setP 0 1).setS 1 3).setP 1 0) d572 = true := rfl
private def d566_l0 : List DesubTree := d572 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 3) 1 F 0 d566_l0 = true := checkDesubChildren_cons_of d572_ok d566_l1_ok
private def d566 : DesubTree := BP 1 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 3) d566 = true := checkDesubTree_branchP_of rfl d566_l0_ok
private def d557_l3 : List DesubTree := d566 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 3 d557_l3 = true := checkDesubChildren_cons_of d566_ok d557_l4_ok
private def d573 : DesubTree := (DG 2 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 2) d573 = true := rfl
private def d557_l2 : List DesubTree := d573 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 2 d557_l2 = true := checkDesubChildren_cons_of d573_ok d557_l3_ok
private def d574 : DesubTree := (DG 2 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 1) d574 = true := rfl
private def d557_l1 : List DesubTree := d574 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 1 d557_l1 = true := checkDesubChildren_cons_of d574_ok d557_l2_ok
private def d575 : DesubTree := (DG 2 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_572 ((A0.setP 0 1).setS 1 0) d575 = true := rfl
private def d557_l0 : List DesubTree := d575 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 (A0.setP 0 1) 1 T 0 d557_l0 = true := checkDesubChildren_cons_of d575_ok d557_l1_ok
private def d557 : DesubTree := BS 1 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_572 (A0.setP 0 1) d557 = true := checkDesubTree_branchS_of rfl d557_l0_ok
private def d556_l1 : List DesubTree := d557 :: d556_tl
private theorem d556_l1_ok : checkDesubChildren certSigmaS1Tbl st_572 A0 0 F 1 d556_l1 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d576 : DesubTree := (DR 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_572 (A0.setP 0 0) d576 = true := rfl
private def d556_l0 : List DesubTree := d576 :: d556_l1
private theorem d556_l0_ok : checkDesubChildren certSigmaS1Tbl st_572 A0 0 F 0 d556_l0 = true := checkDesubChildren_cons_of d576_ok d556_l1_ok
private def d556 : DesubTree := BP 0 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_572 A0 d556 = true := checkDesubTree_branchP_of rfl d556_l0_ok
private theorem st_572_ok : ∃ st mv, certSigmaS1Tbl.get 572 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_572) (mv := MD d556) rfl (checkSigmaMove_desub_of rfl d556_ok)

private def st_573 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d577_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d577_tl_ok : checkDesubChildren certSigmaS1Tbl st_573 A0 0 F 2 d577_tl = true := rfl
private def d578_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d578_tl_ok : checkDesubChildren certSigmaS1Tbl st_573 (A0.setP 0 1) 0 T 4 d578_tl = true := rfl
private def d579 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_573 ((A0.setP 0 1).setS 0 3) d579 = true := rfl
private def d578_l3 : List DesubTree := d579 :: d578_tl
private theorem d578_l3_ok : checkDesubChildren certSigmaS1Tbl st_573 (A0.setP 0 1) 0 T 3 d578_l3 = true := checkDesubChildren_cons_of d579_ok d578_tl_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_573 ((A0.setP 0 1).setS 0 2) d580 = true := rfl
private def d578_l2 : List DesubTree := d580 :: d578_l3
private theorem d578_l2_ok : checkDesubChildren certSigmaS1Tbl st_573 (A0.setP 0 1) 0 T 2 d578_l2 = true := checkDesubChildren_cons_of d580_ok d578_l3_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_573 ((A0.setP 0 1).setS 0 1) d581 = true := rfl
private def d578_l1 : List DesubTree := d581 :: d578_l2
private theorem d578_l1_ok : checkDesubChildren certSigmaS1Tbl st_573 (A0.setP 0 1) 0 T 1 d578_l1 = true := checkDesubChildren_cons_of d581_ok d578_l2_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_573 ((A0.setP 0 1).setS 0 0) d582 = true := rfl
private def d578_l0 : List DesubTree := d582 :: d578_l1
private theorem d578_l0_ok : checkDesubChildren certSigmaS1Tbl st_573 (A0.setP 0 1) 0 T 0 d578_l0 = true := checkDesubChildren_cons_of d582_ok d578_l1_ok
private def d578 : DesubTree := BS 0 d578_l0
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_573 (A0.setP 0 1) d578 = true := checkDesubTree_branchS_of rfl d578_l0_ok
private def d577_l1 : List DesubTree := d578 :: d577_tl
private theorem d577_l1_ok : checkDesubChildren certSigmaS1Tbl st_573 A0 0 F 1 d577_l1 = true := checkDesubChildren_cons_of d578_ok d577_tl_ok
private def d583 : DesubTree := (DR 0)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_573 (A0.setP 0 0) d583 = true := rfl
private def d577_l0 : List DesubTree := d583 :: d577_l1
private theorem d577_l0_ok : checkDesubChildren certSigmaS1Tbl st_573 A0 0 F 0 d577_l0 = true := checkDesubChildren_cons_of d583_ok d577_l1_ok
private def d577 : DesubTree := BP 0 d577_l0
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_573 A0 d577 = true := checkDesubTree_branchP_of rfl d577_l0_ok
private theorem st_573_ok : ∃ st mv, certSigmaS1Tbl.get 573 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_573) (mv := MD d577) rfl (checkSigmaMove_desub_of rfl d577_ok)

private def st_574 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d584_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS1Tbl st_574 A0 0 F 2 d584_tl = true := rfl
private def d585 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_574 (A0.setP 0 1) d585 = true := rfl
private def d584_l1 : List DesubTree := d585 :: d584_tl
private theorem d584_l1_ok : checkDesubChildren certSigmaS1Tbl st_574 A0 0 F 1 d584_l1 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d586 : DesubTree := (DR 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_574 (A0.setP 0 0) d586 = true := rfl
private def d584_l0 : List DesubTree := d586 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS1Tbl st_574 A0 0 F 0 d584_l0 = true := checkDesubChildren_cons_of d586_ok d584_l1_ok
private def d584 : DesubTree := BP 0 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_574 A0 d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private theorem st_574_ok : ∃ st mv, certSigmaS1Tbl.get 574 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_574) (mv := MD d584) rfl (checkSigmaMove_desub_of rfl d584_ok)

private def st_575 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T])] 7)
private def d587_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d587_tl_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 8 d587_tl = true := rfl
private def d588_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS1Tbl st_575 (A0.setS 0 7) 1 F 4 d588_tl = true := rfl
private def d589_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS1Tbl st_575 ((A0.setS 0 7).setP 1 3) 1 T 0 d589_tl = true := rfl
private def d589 : DesubTree := BS 1 d589_tl
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_575 ((A0.setS 0 7).setP 1 3) d589 = true := checkDesubTree_branchS_of rfl d589_tl_ok
private def d588_l3 : List DesubTree := d589 :: d588_tl
private theorem d588_l3_ok : checkDesubChildren certSigmaS1Tbl st_575 (A0.setS 0 7) 1 F 3 d588_l3 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d590 : DesubTree := (DG 2 1)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_575 ((A0.setS 0 7).setP 1 2) d590 = true := rfl
private def d588_l2 : List DesubTree := d590 :: d588_l3
private theorem d588_l2_ok : checkDesubChildren certSigmaS1Tbl st_575 (A0.setS 0 7) 1 F 2 d588_l2 = true := checkDesubChildren_cons_of d590_ok d588_l3_ok
private def d591 : DesubTree := (DG 2 1)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_575 ((A0.setS 0 7).setP 1 1) d591 = true := rfl
private def d588_l1 : List DesubTree := d591 :: d588_l2
private theorem d588_l1_ok : checkDesubChildren certSigmaS1Tbl st_575 (A0.setS 0 7) 1 F 1 d588_l1 = true := checkDesubChildren_cons_of d591_ok d588_l2_ok
private def d592 : DesubTree := (DG 2 1)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_575 ((A0.setS 0 7).setP 1 0) d592 = true := rfl
private def d588_l0 : List DesubTree := d592 :: d588_l1
private theorem d588_l0_ok : checkDesubChildren certSigmaS1Tbl st_575 (A0.setS 0 7) 1 F 0 d588_l0 = true := checkDesubChildren_cons_of d592_ok d588_l1_ok
private def d588 : DesubTree := BP 1 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 7) d588 = true := checkDesubTree_branchP_of rfl d588_l0_ok
private def d587_l7 : List DesubTree := d588 :: d587_tl
private theorem d587_l7_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 7 d587_l7 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 6) d593 = true := rfl
private def d587_l6 : List DesubTree := d593 :: d587_l7
private theorem d587_l6_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 6 d587_l6 = true := checkDesubChildren_cons_of d593_ok d587_l7_ok
private def d594 : DesubTree := (DL 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 5) d594 = true := rfl
private def d587_l5 : List DesubTree := d594 :: d587_l6
private theorem d587_l5_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 5 d587_l5 = true := checkDesubChildren_cons_of d594_ok d587_l6_ok
private def d595 : DesubTree := (DL 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 4) d595 = true := rfl
private def d587_l4 : List DesubTree := d595 :: d587_l5
private theorem d587_l4_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 4 d587_l4 = true := checkDesubChildren_cons_of d595_ok d587_l5_ok
private def d596 : DesubTree := (DL 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 3) d596 = true := rfl
private def d587_l3 : List DesubTree := d596 :: d587_l4
private theorem d587_l3_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 3 d587_l3 = true := checkDesubChildren_cons_of d596_ok d587_l4_ok
private def d597 : DesubTree := (DL 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 2) d597 = true := rfl
private def d587_l2 : List DesubTree := d597 :: d587_l3
private theorem d587_l2_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 2 d587_l2 = true := checkDesubChildren_cons_of d597_ok d587_l3_ok
private def d598 : DesubTree := (DL 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 1) d598 = true := rfl
private def d587_l1 : List DesubTree := d598 :: d587_l2
private theorem d587_l1_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 1 d587_l1 = true := checkDesubChildren_cons_of d598_ok d587_l2_ok
private def d599 : DesubTree := (DL 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_575 (A0.setS 0 0) d599 = true := rfl
private def d587_l0 : List DesubTree := d599 :: d587_l1
private theorem d587_l0_ok : checkDesubChildren certSigmaS1Tbl st_575 A0 0 T 0 d587_l0 = true := checkDesubChildren_cons_of d599_ok d587_l1_ok
private def d587 : DesubTree := BS 0 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_575 A0 d587 = true := checkDesubTree_branchS_of rfl d587_l0_ok
private theorem st_575_ok : ∃ st mv, certSigmaS1Tbl.get 575 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_575) (mv := MD d587) rfl (checkSigmaMove_desub_of rfl d587_ok)

private def st_576 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d600_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS1Tbl st_576 A0 0 T 0 d600_tl = true := rfl
private def d600 : DesubTree := BS 0 d600_tl
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_576 A0 d600 = true := checkDesubTree_branchS_of rfl d600_tl_ok
private theorem st_576_ok : ∃ st mv, certSigmaS1Tbl.get 576 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_576) (mv := MD d600) rfl (checkSigmaMove_desub_of rfl d600_ok)

private def st_577 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 3)
private def d601_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d601_tl_ok : checkDesubChildren certSigmaS1Tbl st_577 A0 0 T 0 d601_tl = true := rfl
private def d601 : DesubTree := BS 0 d601_tl
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_577 A0 d601 = true := checkDesubTree_branchS_of rfl d601_tl_ok
private theorem st_577_ok : ∃ st mv, certSigmaS1Tbl.get 577 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_577) (mv := MD d601) rfl (checkSigmaMove_desub_of rfl d601_ok)

private def st_578 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T])] 7)
private def d602_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d602_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 A0 0 F 4 d602_tl = true := rfl
private def d603_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 8 d603_tl = true := rfl
private def d604_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) 1 F 4 d604_tl = true := rfl
private def d605_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d605_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 5 d605_tl = true := rfl
private def d606 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 4) d606 = true := rfl
private def d605_l4 : List DesubTree := d606 :: d605_tl
private theorem d605_l4_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 4 d605_l4 = true := checkDesubChildren_cons_of d606_ok d605_tl_ok
private def d607 : DesubTree := (DL 0)
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 3) d607 = true := rfl
private def d605_l3 : List DesubTree := d607 :: d605_l4
private theorem d605_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 3 d605_l3 = true := checkDesubChildren_cons_of d607_ok d605_l4_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 2) d608 = true := rfl
private def d605_l2 : List DesubTree := d608 :: d605_l3
private theorem d605_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 2 d605_l2 = true := checkDesubChildren_cons_of d608_ok d605_l3_ok
private def d609 : DesubTree := (DL 0)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 1) d609 = true := rfl
private def d605_l1 : List DesubTree := d609 :: d605_l2
private theorem d605_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 1 d605_l1 = true := checkDesubChildren_cons_of d609_ok d605_l2_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 7).setP 1 3).setS 0 0) d610 = true := rfl
private def d605_l0 : List DesubTree := d610 :: d605_l1
private theorem d605_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) 0 T 0 d605_l0 = true := checkDesubChildren_cons_of d610_ok d605_l1_ok
private def d605 : DesubTree := BS 0 d605_l0
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 3) d605 = true := checkDesubTree_branchS_of rfl d605_l0_ok
private def d604_l3 : List DesubTree := d605 :: d604_tl
private theorem d604_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) 1 F 3 d604_l3 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d611 : DesubTree := (DR 4)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 2) d611 = true := rfl
private def d604_l2 : List DesubTree := d611 :: d604_l3
private theorem d604_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) 1 F 2 d604_l2 = true := checkDesubChildren_cons_of d611_ok d604_l3_ok
private def d612 : DesubTree := (DR 4)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 1) d612 = true := rfl
private def d604_l1 : List DesubTree := d612 :: d604_l2
private theorem d604_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) 1 F 1 d604_l1 = true := checkDesubChildren_cons_of d612_ok d604_l2_ok
private def d613 : DesubTree := (DR 4)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 7).setP 1 0) d613 = true := rfl
private def d604_l0 : List DesubTree := d613 :: d604_l1
private theorem d604_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) 1 F 0 d604_l0 = true := checkDesubChildren_cons_of d613_ok d604_l1_ok
private def d604 : DesubTree := BP 1 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 7) d604 = true := checkDesubTree_branchP_of rfl d604_l0_ok
private def d603_l7 : List DesubTree := d604 :: d603_tl
private theorem d603_l7_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 7 d603_l7 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d614 : DesubTree := (DG 2 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 6) d614 = true := rfl
private def d603_l6 : List DesubTree := d614 :: d603_l7
private theorem d603_l6_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 6 d603_l6 = true := checkDesubChildren_cons_of d614_ok d603_l7_ok
private def d615 : DesubTree := (DG 2 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 5) d615 = true := rfl
private def d603_l5 : List DesubTree := d615 :: d603_l6
private theorem d603_l5_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 5 d603_l5 = true := checkDesubChildren_cons_of d615_ok d603_l6_ok
private def d616_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) 1 F 4 d616_tl = true := rfl
private def d617_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 5 d617_tl = true := rfl
private def d618 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 4) d618 = true := rfl
private def d617_l4 : List DesubTree := d618 :: d617_tl
private theorem d617_l4_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 4 d617_l4 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DL 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 3) d619 = true := rfl
private def d617_l3 : List DesubTree := d619 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 3 d617_l3 = true := checkDesubChildren_cons_of d619_ok d617_l4_ok
private def d620 : DesubTree := (DL 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 2) d620 = true := rfl
private def d617_l2 : List DesubTree := d620 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 2 d617_l2 = true := checkDesubChildren_cons_of d620_ok d617_l3_ok
private def d621 : DesubTree := (DL 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 1) d621 = true := rfl
private def d617_l1 : List DesubTree := d621 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 1 d617_l1 = true := checkDesubChildren_cons_of d621_ok d617_l2_ok
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_578 ((((A0.setP 0 3).setS 1 4).setP 1 3).setS 0 0) d622 = true := rfl
private def d617_l0 : List DesubTree := d622 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) 0 T 0 d617_l0 = true := checkDesubChildren_cons_of d622_ok d617_l1_ok
private def d617 : DesubTree := BS 0 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 3) d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private def d616_l3 : List DesubTree := d617 :: d616_tl
private theorem d616_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) 1 F 3 d616_l3 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d623 : DesubTree := (DR 4)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 2) d623 = true := rfl
private def d616_l2 : List DesubTree := d623 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) 1 F 2 d616_l2 = true := checkDesubChildren_cons_of d623_ok d616_l3_ok
private def d624 : DesubTree := (DR 4)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 1) d624 = true := rfl
private def d616_l1 : List DesubTree := d624 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) 1 F 1 d616_l1 = true := checkDesubChildren_cons_of d624_ok d616_l2_ok
private def d625 : DesubTree := (DR 4)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_578 (((A0.setP 0 3).setS 1 4).setP 1 0) d625 = true := rfl
private def d616_l0 : List DesubTree := d625 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) 1 F 0 d616_l0 = true := checkDesubChildren_cons_of d625_ok d616_l1_ok
private def d616 : DesubTree := BP 1 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 4) d616 = true := checkDesubTree_branchP_of rfl d616_l0_ok
private def d603_l4 : List DesubTree := d616 :: d603_l5
private theorem d603_l4_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 4 d603_l4 = true := checkDesubChildren_cons_of d616_ok d603_l5_ok
private def d626 : DesubTree := (DG 2 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 3) d626 = true := rfl
private def d603_l3 : List DesubTree := d626 :: d603_l4
private theorem d603_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 3 d603_l3 = true := checkDesubChildren_cons_of d626_ok d603_l4_ok
private def d627 : DesubTree := (DG 2 0)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 2) d627 = true := rfl
private def d603_l2 : List DesubTree := d627 :: d603_l3
private theorem d603_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 2 d603_l2 = true := checkDesubChildren_cons_of d627_ok d603_l3_ok
private def d628 : DesubTree := (DG 2 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 1) d628 = true := rfl
private def d603_l1 : List DesubTree := d628 :: d603_l2
private theorem d603_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 1 d603_l1 = true := checkDesubChildren_cons_of d628_ok d603_l2_ok
private def d629 : DesubTree := (DG 2 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_578 ((A0.setP 0 3).setS 1 0) d629 = true := rfl
private def d603_l0 : List DesubTree := d629 :: d603_l1
private theorem d603_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 (A0.setP 0 3) 1 T 0 d603_l0 = true := checkDesubChildren_cons_of d629_ok d603_l1_ok
private def d603 : DesubTree := BS 1 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_578 (A0.setP 0 3) d603 = true := checkDesubTree_branchS_of rfl d603_l0_ok
private def d602_l3 : List DesubTree := d603 :: d602_tl
private theorem d602_l3_ok : checkDesubChildren certSigmaS1Tbl st_578 A0 0 F 3 d602_l3 = true := checkDesubChildren_cons_of d603_ok d602_tl_ok
private def d630 : DesubTree := (DR 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_578 (A0.setP 0 2) d630 = true := rfl
private def d602_l2 : List DesubTree := d630 :: d602_l3
private theorem d602_l2_ok : checkDesubChildren certSigmaS1Tbl st_578 A0 0 F 2 d602_l2 = true := checkDesubChildren_cons_of d630_ok d602_l3_ok
private def d631 : DesubTree := (DR 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_578 (A0.setP 0 1) d631 = true := rfl
private def d602_l1 : List DesubTree := d631 :: d602_l2
private theorem d602_l1_ok : checkDesubChildren certSigmaS1Tbl st_578 A0 0 F 1 d602_l1 = true := checkDesubChildren_cons_of d631_ok d602_l2_ok
private def d632 : DesubTree := (DR 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_578 (A0.setP 0 0) d632 = true := rfl
private def d602_l0 : List DesubTree := d632 :: d602_l1
private theorem d602_l0_ok : checkDesubChildren certSigmaS1Tbl st_578 A0 0 F 0 d602_l0 = true := checkDesubChildren_cons_of d632_ok d602_l1_ok
private def d602 : DesubTree := BP 0 d602_l0
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_578 A0 d602 = true := checkDesubTree_branchP_of rfl d602_l0_ok
private theorem st_578_ok : ∃ st mv, certSigmaS1Tbl.get 578 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_578) (mv := MD d602) rfl (checkSigmaMove_desub_of rfl d602_ok)

private def st_579 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d633_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl st_579 A0 0 F 4 d633_tl = true := rfl
private def d634_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d634_tl_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 5 d634_tl = true := rfl
private def d635 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_579 ((A0.setP 0 3).setS 0 4) d635 = true := rfl
private def d634_l4 : List DesubTree := d635 :: d634_tl
private theorem d634_l4_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 4 d634_l4 = true := checkDesubChildren_cons_of d635_ok d634_tl_ok
private def d636 : DesubTree := (DL 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_579 ((A0.setP 0 3).setS 0 3) d636 = true := rfl
private def d634_l3 : List DesubTree := d636 :: d634_l4
private theorem d634_l3_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 3 d634_l3 = true := checkDesubChildren_cons_of d636_ok d634_l4_ok
private def d637 : DesubTree := (DL 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_579 ((A0.setP 0 3).setS 0 2) d637 = true := rfl
private def d634_l2 : List DesubTree := d637 :: d634_l3
private theorem d634_l2_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 2 d634_l2 = true := checkDesubChildren_cons_of d637_ok d634_l3_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_579 ((A0.setP 0 3).setS 0 1) d638 = true := rfl
private def d634_l1 : List DesubTree := d638 :: d634_l2
private theorem d634_l1_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 1 d634_l1 = true := checkDesubChildren_cons_of d638_ok d634_l2_ok
private def d639 : DesubTree := (DL 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_579 ((A0.setP 0 3).setS 0 0) d639 = true := rfl
private def d634_l0 : List DesubTree := d639 :: d634_l1
private theorem d634_l0_ok : checkDesubChildren certSigmaS1Tbl st_579 (A0.setP 0 3) 0 T 0 d634_l0 = true := checkDesubChildren_cons_of d639_ok d634_l1_ok
private def d634 : DesubTree := BS 0 d634_l0
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_579 (A0.setP 0 3) d634 = true := checkDesubTree_branchS_of rfl d634_l0_ok
private def d633_l3 : List DesubTree := d634 :: d633_tl
private theorem d633_l3_ok : checkDesubChildren certSigmaS1Tbl st_579 A0 0 F 3 d633_l3 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d640 : DesubTree := (DR 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_579 (A0.setP 0 2) d640 = true := rfl
private def d633_l2 : List DesubTree := d640 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS1Tbl st_579 A0 0 F 2 d633_l2 = true := checkDesubChildren_cons_of d640_ok d633_l3_ok
private def d641 : DesubTree := (DR 0)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_579 (A0.setP 0 1) d641 = true := rfl
private def d633_l1 : List DesubTree := d641 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS1Tbl st_579 A0 0 F 1 d633_l1 = true := checkDesubChildren_cons_of d641_ok d633_l2_ok
private def d642 : DesubTree := (DR 0)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_579 (A0.setP 0 0) d642 = true := rfl
private def d633_l0 : List DesubTree := d642 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl st_579 A0 0 F 0 d633_l0 = true := checkDesubChildren_cons_of d642_ok d633_l1_ok
private def d633 : DesubTree := BP 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_579 A0 d633 = true := checkDesubTree_branchP_of rfl d633_l0_ok
private theorem st_579_ok : ∃ st mv, certSigmaS1Tbl.get 579 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_579) (mv := MD d633) rfl (checkSigmaMove_desub_of rfl d633_ok)

private def st_580 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d643_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS1Tbl st_580 A0 0 F 0 d643_tl = true := rfl
private def d643 : DesubTree := BP 0 d643_tl
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_580 A0 d643 = true := checkDesubTree_branchP_of rfl d643_tl_ok
private theorem st_580_ok : ∃ st mv, certSigmaS1Tbl.get 580 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_580) (mv := MD d643) rfl (checkSigmaMove_desub_of rfl d643_ok)

private def st_581 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T])] 7)
private def d644_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 7 d644_tl = true := rfl
private def d645_tl : List DesubTree := []
private theorem d645_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 9 d645_tl = true := rfl
private def d646_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d646_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 7 d646_tl = true := rfl
private def d647_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 673 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 6 d647_tl = true := rfl
private def d648 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 5) d648 = true := rfl
private def d647_l5 : List DesubTree := d648 :: d647_tl
private theorem d647_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 5 d647_l5 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DR 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 4) d649 = true := rfl
private def d647_l4 : List DesubTree := d649 :: d647_l5
private theorem d647_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 4 d647_l4 = true := checkDesubChildren_cons_of d649_ok d647_l5_ok
private def d650 : DesubTree := (DR 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 3) d650 = true := rfl
private def d647_l3 : List DesubTree := d650 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 3 d647_l3 = true := checkDesubChildren_cons_of d650_ok d647_l4_ok
private def d651 : DesubTree := (DR 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 2) d651 = true := rfl
private def d647_l2 : List DesubTree := d651 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 2 d647_l2 = true := checkDesubChildren_cons_of d651_ok d647_l3_ok
private def d652 : DesubTree := (DR 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 1) d652 = true := rfl
private def d647_l1 : List DesubTree := d652 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 1 d647_l1 = true := checkDesubChildren_cons_of d652_ok d647_l2_ok
private def d653 : DesubTree := (DR 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 0) d653 = true := rfl
private def d647_l0 : List DesubTree := d653 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 0 d647_l0 = true := checkDesubChildren_cons_of d653_ok d647_l1_ok
private def d647 : DesubTree := BP 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 6) d647 = true := checkDesubTree_branchP_of rfl d647_l0_ok
private def d646_l6 : List DesubTree := d647 :: d646_tl
private theorem d646_l6_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 6 d646_l6 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d654 : DesubTree := (DL 4)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 5) d654 = true := rfl
private def d646_l5 : List DesubTree := d654 :: d646_l6
private theorem d646_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 5 d646_l5 = true := checkDesubChildren_cons_of d654_ok d646_l6_ok
private def d655 : DesubTree := (DL 4)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 4) d655 = true := rfl
private def d646_l4 : List DesubTree := d655 :: d646_l5
private theorem d646_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 4 d646_l4 = true := checkDesubChildren_cons_of d655_ok d646_l5_ok
private def d656 : DesubTree := (DL 4)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 3) d656 = true := rfl
private def d646_l3 : List DesubTree := d656 :: d646_l4
private theorem d646_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 3 d646_l3 = true := checkDesubChildren_cons_of d656_ok d646_l4_ok
private def d657 : DesubTree := (DL 4)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 2) d657 = true := rfl
private def d646_l2 : List DesubTree := d657 :: d646_l3
private theorem d646_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 2 d646_l2 = true := checkDesubChildren_cons_of d657_ok d646_l3_ok
private def d658 : DesubTree := (DL 4)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 1) d658 = true := rfl
private def d646_l1 : List DesubTree := d658 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 1 d646_l1 = true := checkDesubChildren_cons_of d658_ok d646_l2_ok
private def d659 : DesubTree := (DL 4)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 8).setS 1 0) d659 = true := rfl
private def d646_l0 : List DesubTree := d659 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) 1 T 0 d646_l0 = true := checkDesubChildren_cons_of d659_ok d646_l1_ok
private def d646 : DesubTree := BS 1 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 8) d646 = true := checkDesubTree_branchS_of rfl d646_l0_ok
private def d645_l8 : List DesubTree := d646 :: d645_tl
private theorem d645_l8_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 8 d645_l8 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d660 : DesubTree := (DG 2 1)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 7) d660 = true := rfl
private def d645_l7 : List DesubTree := d660 :: d645_l8
private theorem d645_l7_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 7 d645_l7 = true := checkDesubChildren_cons_of d660_ok d645_l8_ok
private def d661 : DesubTree := (DG 2 1)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 6) d661 = true := rfl
private def d645_l6 : List DesubTree := d661 :: d645_l7
private theorem d645_l6_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 6 d645_l6 = true := checkDesubChildren_cons_of d661_ok d645_l7_ok
private def d662_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d662_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 7 d662_tl = true := rfl
private def d663_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 672 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d663_tl_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 6 d663_tl = true := rfl
private def d664 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 670 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 5) d664 = true := rfl
private def d663_l5 : List DesubTree := d664 :: d663_tl
private theorem d663_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 5 d663_l5 = true := checkDesubChildren_cons_of d664_ok d663_tl_ok
private def d665 : DesubTree := (DR 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 4) d665 = true := rfl
private def d663_l4 : List DesubTree := d665 :: d663_l5
private theorem d663_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 4 d663_l4 = true := checkDesubChildren_cons_of d665_ok d663_l5_ok
private def d666 : DesubTree := (DR 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 3) d666 = true := rfl
private def d663_l3 : List DesubTree := d666 :: d663_l4
private theorem d663_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 3 d663_l3 = true := checkDesubChildren_cons_of d666_ok d663_l4_ok
private def d667 : DesubTree := (DR 0)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 2) d667 = true := rfl
private def d663_l2 : List DesubTree := d667 :: d663_l3
private theorem d663_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 2 d663_l2 = true := checkDesubChildren_cons_of d667_ok d663_l3_ok
private def d668 : DesubTree := (DR 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 1) d668 = true := rfl
private def d663_l1 : List DesubTree := d668 :: d663_l2
private theorem d663_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 1 d663_l1 = true := checkDesubChildren_cons_of d668_ok d663_l2_ok
private def d669 : DesubTree := (DR 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_581 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 0) d669 = true := rfl
private def d663_l0 : List DesubTree := d669 :: d663_l1
private theorem d663_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 0 d663_l0 = true := checkDesubChildren_cons_of d669_ok d663_l1_ok
private def d663 : DesubTree := BP 0 d663_l0
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 6) d663 = true := checkDesubTree_branchP_of rfl d663_l0_ok
private def d662_l6 : List DesubTree := d663 :: d662_tl
private theorem d662_l6_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 6 d662_l6 = true := checkDesubChildren_cons_of d663_ok d662_tl_ok
private def d670 : DesubTree := (DL 4)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 5) d670 = true := rfl
private def d662_l5 : List DesubTree := d670 :: d662_l6
private theorem d662_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 5 d662_l5 = true := checkDesubChildren_cons_of d670_ok d662_l6_ok
private def d671 : DesubTree := (DL 4)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 4) d671 = true := rfl
private def d662_l4 : List DesubTree := d671 :: d662_l5
private theorem d662_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 4 d662_l4 = true := checkDesubChildren_cons_of d671_ok d662_l5_ok
private def d672 : DesubTree := (DL 4)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 3) d672 = true := rfl
private def d662_l3 : List DesubTree := d672 :: d662_l4
private theorem d662_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 3 d662_l3 = true := checkDesubChildren_cons_of d672_ok d662_l4_ok
private def d673 : DesubTree := (DL 4)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 2) d673 = true := rfl
private def d662_l2 : List DesubTree := d673 :: d662_l3
private theorem d662_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 2 d662_l2 = true := checkDesubChildren_cons_of d673_ok d662_l3_ok
private def d674 : DesubTree := (DL 4)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 1) d674 = true := rfl
private def d662_l1 : List DesubTree := d674 :: d662_l2
private theorem d662_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 1 d662_l1 = true := checkDesubChildren_cons_of d674_ok d662_l2_ok
private def d675 : DesubTree := (DL 4)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_581 (((A0.setS 0 6).setP 1 5).setS 1 0) d675 = true := rfl
private def d662_l0 : List DesubTree := d675 :: d662_l1
private theorem d662_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) 1 T 0 d662_l0 = true := checkDesubChildren_cons_of d675_ok d662_l1_ok
private def d662 : DesubTree := BS 1 d662_l0
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 5) d662 = true := checkDesubTree_branchS_of rfl d662_l0_ok
private def d645_l5 : List DesubTree := d662 :: d645_l6
private theorem d645_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 5 d645_l5 = true := checkDesubChildren_cons_of d662_ok d645_l6_ok
private def d676 : DesubTree := (DG 2 1)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 4) d676 = true := rfl
private def d645_l4 : List DesubTree := d676 :: d645_l5
private theorem d645_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 4 d645_l4 = true := checkDesubChildren_cons_of d676_ok d645_l5_ok
private def d677 : DesubTree := (DG 2 1)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 3) d677 = true := rfl
private def d645_l3 : List DesubTree := d677 :: d645_l4
private theorem d645_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 3 d645_l3 = true := checkDesubChildren_cons_of d677_ok d645_l4_ok
private def d678 : DesubTree := (DG 2 1)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 2) d678 = true := rfl
private def d645_l2 : List DesubTree := d678 :: d645_l3
private theorem d645_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 2 d645_l2 = true := checkDesubChildren_cons_of d678_ok d645_l3_ok
private def d679 : DesubTree := (DG 2 1)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 1) d679 = true := rfl
private def d645_l1 : List DesubTree := d679 :: d645_l2
private theorem d645_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 1 d645_l1 = true := checkDesubChildren_cons_of d679_ok d645_l2_ok
private def d680 : DesubTree := (DG 2 1)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_581 ((A0.setS 0 6).setP 1 0) d680 = true := rfl
private def d645_l0 : List DesubTree := d680 :: d645_l1
private theorem d645_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 (A0.setS 0 6) 1 F 0 d645_l0 = true := checkDesubChildren_cons_of d680_ok d645_l1_ok
private def d645 : DesubTree := BP 1 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 6) d645 = true := checkDesubTree_branchP_of rfl d645_l0_ok
private def d644_l6 : List DesubTree := d645 :: d644_tl
private theorem d644_l6_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 6 d644_l6 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d681 : DesubTree := (DL 0)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 5) d681 = true := rfl
private def d644_l5 : List DesubTree := d681 :: d644_l6
private theorem d644_l5_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 5 d644_l5 = true := checkDesubChildren_cons_of d681_ok d644_l6_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 4) d682 = true := rfl
private def d644_l4 : List DesubTree := d682 :: d644_l5
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 4 d644_l4 = true := checkDesubChildren_cons_of d682_ok d644_l5_ok
private def d683 : DesubTree := (DL 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 3) d683 = true := rfl
private def d644_l3 : List DesubTree := d683 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 3 d644_l3 = true := checkDesubChildren_cons_of d683_ok d644_l4_ok
private def d684 : DesubTree := (DL 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 2) d684 = true := rfl
private def d644_l2 : List DesubTree := d684 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 2 d644_l2 = true := checkDesubChildren_cons_of d684_ok d644_l3_ok
private def d685 : DesubTree := (DL 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 1) d685 = true := rfl
private def d644_l1 : List DesubTree := d685 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 1 d644_l1 = true := checkDesubChildren_cons_of d685_ok d644_l2_ok
private def d686 : DesubTree := (DL 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_581 (A0.setS 0 0) d686 = true := rfl
private def d644_l0 : List DesubTree := d686 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_581 A0 0 T 0 d644_l0 = true := checkDesubChildren_cons_of d686_ok d644_l1_ok
private def d644 : DesubTree := BS 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_581 A0 d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private theorem st_581_ok : ∃ st mv, certSigmaS1Tbl.get 581 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_581) (mv := MD d644) rfl (checkSigmaMove_desub_of rfl d644_ok)

private def st_582 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d687_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 7 d687_tl = true := rfl
private def d688_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 676 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 677 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d688_tl_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 6 d688_tl = true := rfl
private def d689 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 676 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 5) d689 = true := rfl
private def d688_l5 : List DesubTree := d689 :: d688_tl
private theorem d688_l5_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 5 d688_l5 = true := checkDesubChildren_cons_of d689_ok d688_tl_ok
private def d690 : DesubTree := (DR 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 4) d690 = true := rfl
private def d688_l4 : List DesubTree := d690 :: d688_l5
private theorem d688_l4_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 4 d688_l4 = true := checkDesubChildren_cons_of d690_ok d688_l5_ok
private def d691 : DesubTree := (DR 0)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 3) d691 = true := rfl
private def d688_l3 : List DesubTree := d691 :: d688_l4
private theorem d688_l3_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 3 d688_l3 = true := checkDesubChildren_cons_of d691_ok d688_l4_ok
private def d692 : DesubTree := (DR 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 2) d692 = true := rfl
private def d688_l2 : List DesubTree := d692 :: d688_l3
private theorem d688_l2_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 2 d688_l2 = true := checkDesubChildren_cons_of d692_ok d688_l3_ok
private def d693 : DesubTree := (DR 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 1) d693 = true := rfl
private def d688_l1 : List DesubTree := d693 :: d688_l2
private theorem d688_l1_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 1 d688_l1 = true := checkDesubChildren_cons_of d693_ok d688_l2_ok
private def d694 : DesubTree := (DR 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_582 ((A0.setS 0 6).setP 0 0) d694 = true := rfl
private def d688_l0 : List DesubTree := d694 :: d688_l1
private theorem d688_l0_ok : checkDesubChildren certSigmaS1Tbl st_582 (A0.setS 0 6) 0 F 0 d688_l0 = true := checkDesubChildren_cons_of d694_ok d688_l1_ok
private def d688 : DesubTree := BP 0 d688_l0
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 6) d688 = true := checkDesubTree_branchP_of rfl d688_l0_ok
private def d687_l6 : List DesubTree := d688 :: d687_tl
private theorem d687_l6_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 6 d687_l6 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 5) d695 = true := rfl
private def d687_l5 : List DesubTree := d695 :: d687_l6
private theorem d687_l5_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 5 d687_l5 = true := checkDesubChildren_cons_of d695_ok d687_l6_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 4) d696 = true := rfl
private def d687_l4 : List DesubTree := d696 :: d687_l5
private theorem d687_l4_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 4 d687_l4 = true := checkDesubChildren_cons_of d696_ok d687_l5_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 3) d697 = true := rfl
private def d687_l3 : List DesubTree := d697 :: d687_l4
private theorem d687_l3_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 3 d687_l3 = true := checkDesubChildren_cons_of d697_ok d687_l4_ok
private def d698 : DesubTree := (DL 0)
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 2) d698 = true := rfl
private def d687_l2 : List DesubTree := d698 :: d687_l3
private theorem d687_l2_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 2 d687_l2 = true := checkDesubChildren_cons_of d698_ok d687_l3_ok
private def d699 : DesubTree := (DL 0)
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 1) d699 = true := rfl
private def d687_l1 : List DesubTree := d699 :: d687_l2
private theorem d687_l1_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 1 d687_l1 = true := checkDesubChildren_cons_of d699_ok d687_l2_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_582 (A0.setS 0 0) d700 = true := rfl
private def d687_l0 : List DesubTree := d700 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS1Tbl st_582 A0 0 T 0 d687_l0 = true := checkDesubChildren_cons_of d700_ok d687_l1_ok
private def d687 : DesubTree := BS 0 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_582 A0 d687 = true := checkDesubTree_branchS_of rfl d687_l0_ok
private theorem st_582_ok : ∃ st mv, certSigmaS1Tbl.get 582 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_582) (mv := MD d687) rfl (checkSigmaMove_desub_of rfl d687_ok)

private def st_583 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 3)
private def d701_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d701_tl_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 7 d701_tl = true := rfl
private def d702_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 680 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 681 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 6 d702_tl = true := rfl
private def d703 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 678 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 679 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 5) d703 = true := rfl
private def d702_l5 : List DesubTree := d703 :: d702_tl
private theorem d702_l5_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 5 d702_l5 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d704 : DesubTree := (DR 0)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 4) d704 = true := rfl
private def d702_l4 : List DesubTree := d704 :: d702_l5
private theorem d702_l4_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 4 d702_l4 = true := checkDesubChildren_cons_of d704_ok d702_l5_ok
private def d705 : DesubTree := (DR 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 3) d705 = true := rfl
private def d702_l3 : List DesubTree := d705 :: d702_l4
private theorem d702_l3_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 3 d702_l3 = true := checkDesubChildren_cons_of d705_ok d702_l4_ok
private def d706 : DesubTree := (DR 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 2) d706 = true := rfl
private def d702_l2 : List DesubTree := d706 :: d702_l3
private theorem d702_l2_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 2 d702_l2 = true := checkDesubChildren_cons_of d706_ok d702_l3_ok
private def d707 : DesubTree := (DR 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 1) d707 = true := rfl
private def d702_l1 : List DesubTree := d707 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 1 d702_l1 = true := checkDesubChildren_cons_of d707_ok d702_l2_ok
private def d708 : DesubTree := (DR 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_583 ((A0.setS 0 6).setP 0 0) d708 = true := rfl
private def d702_l0 : List DesubTree := d708 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl st_583 (A0.setS 0 6) 0 F 0 d702_l0 = true := checkDesubChildren_cons_of d708_ok d702_l1_ok
private def d702 : DesubTree := BP 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 6) d702 = true := checkDesubTree_branchP_of rfl d702_l0_ok
private def d701_l6 : List DesubTree := d702 :: d701_tl
private theorem d701_l6_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 6 d701_l6 = true := checkDesubChildren_cons_of d702_ok d701_tl_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 5) d709 = true := rfl
private def d701_l5 : List DesubTree := d709 :: d701_l6
private theorem d701_l5_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 5 d701_l5 = true := checkDesubChildren_cons_of d709_ok d701_l6_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 4) d710 = true := rfl
private def d701_l4 : List DesubTree := d710 :: d701_l5
private theorem d701_l4_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 4 d701_l4 = true := checkDesubChildren_cons_of d710_ok d701_l5_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 3) d711 = true := rfl
private def d701_l3 : List DesubTree := d711 :: d701_l4
private theorem d701_l3_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 3 d701_l3 = true := checkDesubChildren_cons_of d711_ok d701_l4_ok
private def d712 : DesubTree := (DL 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 2) d712 = true := rfl
private def d701_l2 : List DesubTree := d712 :: d701_l3
private theorem d701_l2_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 2 d701_l2 = true := checkDesubChildren_cons_of d712_ok d701_l3_ok
private def d713 : DesubTree := (DL 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 1) d713 = true := rfl
private def d701_l1 : List DesubTree := d713 :: d701_l2
private theorem d701_l1_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 1 d701_l1 = true := checkDesubChildren_cons_of d713_ok d701_l2_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_583 (A0.setS 0 0) d714 = true := rfl
private def d701_l0 : List DesubTree := d714 :: d701_l1
private theorem d701_l0_ok : checkDesubChildren certSigmaS1Tbl st_583 A0 0 T 0 d701_l0 = true := checkDesubChildren_cons_of d714_ok d701_l1_ok
private def d701 : DesubTree := BS 0 d701_l0
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_583 A0 d701 = true := checkDesubTree_branchS_of rfl d701_l0_ok
private theorem st_583_ok : ∃ st mv, certSigmaS1Tbl.get 583 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_583) (mv := MD d701) rfl (checkSigmaMove_desub_of rfl d701_ok)

private def st_584 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d715_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d715_tl_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 7 d715_tl = true := rfl
private def d716_tl : List DesubTree := []
private theorem d716_tl_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 9 d716_tl = true := rfl
private def d717_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DN (SW 682 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 8) 1 T 0 d717_tl = true := rfl
private def d717 : DesubTree := BS 1 d717_tl
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 8) d717 = true := checkDesubTree_branchS_of rfl d717_tl_ok
private def d716_l8 : List DesubTree := d717 :: d716_tl
private theorem d716_l8_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 8 d716_l8 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d718 : DesubTree := (DG 2 1)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 7) d718 = true := rfl
private def d716_l7 : List DesubTree := d718 :: d716_l8
private theorem d716_l7_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 7 d716_l7 = true := checkDesubChildren_cons_of d718_ok d716_l8_ok
private def d719 : DesubTree := (DG 2 1)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 6) d719 = true := rfl
private def d716_l6 : List DesubTree := d719 :: d716_l7
private theorem d716_l6_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 6 d716_l6 = true := checkDesubChildren_cons_of d719_ok d716_l7_ok
private def d720 : DesubTree := (DR 4)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 5) d720 = true := rfl
private def d716_l5 : List DesubTree := d720 :: d716_l6
private theorem d716_l5_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 5 d716_l5 = true := checkDesubChildren_cons_of d720_ok d716_l6_ok
private def d721 : DesubTree := (DG 2 1)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 4) d721 = true := rfl
private def d716_l4 : List DesubTree := d721 :: d716_l5
private theorem d716_l4_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 4 d716_l4 = true := checkDesubChildren_cons_of d721_ok d716_l5_ok
private def d722 : DesubTree := (DG 2 1)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 3) d722 = true := rfl
private def d716_l3 : List DesubTree := d722 :: d716_l4
private theorem d716_l3_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 3 d716_l3 = true := checkDesubChildren_cons_of d722_ok d716_l4_ok
private def d723 : DesubTree := (DG 2 1)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 2) d723 = true := rfl
private def d716_l2 : List DesubTree := d723 :: d716_l3
private theorem d716_l2_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 2 d716_l2 = true := checkDesubChildren_cons_of d723_ok d716_l3_ok
private def d724 : DesubTree := (DG 2 1)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 1) d724 = true := rfl
private def d716_l1 : List DesubTree := d724 :: d716_l2
private theorem d716_l1_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 1 d716_l1 = true := checkDesubChildren_cons_of d724_ok d716_l2_ok
private def d725 : DesubTree := (DG 2 1)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_584 ((A0.setS 0 6).setP 1 0) d725 = true := rfl
private def d716_l0 : List DesubTree := d725 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS1Tbl st_584 (A0.setS 0 6) 1 F 0 d716_l0 = true := checkDesubChildren_cons_of d725_ok d716_l1_ok
private def d716 : DesubTree := BP 1 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 6) d716 = true := checkDesubTree_branchP_of rfl d716_l0_ok
private def d715_l6 : List DesubTree := d716 :: d715_tl
private theorem d715_l6_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 6 d715_l6 = true := checkDesubChildren_cons_of d716_ok d715_tl_ok
private def d726 : DesubTree := (DL 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 5) d726 = true := rfl
private def d715_l5 : List DesubTree := d726 :: d715_l6
private theorem d715_l5_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 5 d715_l5 = true := checkDesubChildren_cons_of d726_ok d715_l6_ok
private def d727 : DesubTree := (DL 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 4) d727 = true := rfl
private def d715_l4 : List DesubTree := d727 :: d715_l5
private theorem d715_l4_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 4 d715_l4 = true := checkDesubChildren_cons_of d727_ok d715_l5_ok
private def d728 : DesubTree := (DL 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 3) d728 = true := rfl
private def d715_l3 : List DesubTree := d728 :: d715_l4
private theorem d715_l3_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 3 d715_l3 = true := checkDesubChildren_cons_of d728_ok d715_l4_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 2) d729 = true := rfl
private def d715_l2 : List DesubTree := d729 :: d715_l3
private theorem d715_l2_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 2 d715_l2 = true := checkDesubChildren_cons_of d729_ok d715_l3_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 1) d730 = true := rfl
private def d715_l1 : List DesubTree := d730 :: d715_l2
private theorem d715_l1_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 1 d715_l1 = true := checkDesubChildren_cons_of d730_ok d715_l2_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_584 (A0.setS 0 0) d731 = true := rfl
private def d715_l0 : List DesubTree := d731 :: d715_l1
private theorem d715_l0_ok : checkDesubChildren certSigmaS1Tbl st_584 A0 0 T 0 d715_l0 = true := checkDesubChildren_cons_of d731_ok d715_l1_ok
private def d715 : DesubTree := BS 0 d715_l0
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_584 A0 d715 = true := checkDesubTree_branchS_of rfl d715_l0_ok
private theorem st_584_ok : ∃ st mv, certSigmaS1Tbl.get 584 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_584) (mv := MD d715) rfl (checkSigmaMove_desub_of rfl d715_ok)

private def st_585 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d732_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DN (SW 683 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d732_tl_ok : checkDesubChildren certSigmaS1Tbl st_585 A0 0 T 0 d732_tl = true := rfl
private def d732 : DesubTree := BS 0 d732_tl
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_585 A0 d732 = true := checkDesubTree_branchS_of rfl d732_tl_ok
private theorem st_585_ok : ∃ st mv, certSigmaS1Tbl.get 585 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_585) (mv := MD d732) rfl (checkSigmaMove_desub_of rfl d732_ok)

private def st_586 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 3)
private def d733_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 684 0 1 0 0 [1,0,2,3,4,6,5]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d733_tl_ok : checkDesubChildren certSigmaS1Tbl st_586 A0 0 T 0 d733_tl = true := rfl
private def d733 : DesubTree := BS 0 d733_tl
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_586 A0 d733 = true := checkDesubTree_branchS_of rfl d733_tl_ok
private theorem st_586_ok : ∃ st mv, certSigmaS1Tbl.get 586 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_586) (mv := MD d733) rfl (checkSigmaMove_desub_of rfl d733_ok)

private def st_587 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F])] 7)
private def d734_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d734_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 7 d734_tl = true := rfl
private def d735_tl : List DesubTree := []
private theorem d735_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 9 d735_tl = true := rfl
private def d736_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d736_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 7 d736_tl = true := rfl
private def d737_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 689 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 690 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d737_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 6 d737_tl = true := rfl
private def d738 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 688 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 5) d738 = true := rfl
private def d737_l5 : List DesubTree := d738 :: d737_tl
private theorem d737_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 5 d737_l5 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d739 : DesubTree := (DR 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 4) d739 = true := rfl
private def d737_l4 : List DesubTree := d739 :: d737_l5
private theorem d737_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 4 d737_l4 = true := checkDesubChildren_cons_of d739_ok d737_l5_ok
private def d740 : DesubTree := (DR 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 3) d740 = true := rfl
private def d737_l3 : List DesubTree := d740 :: d737_l4
private theorem d737_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 3 d737_l3 = true := checkDesubChildren_cons_of d740_ok d737_l4_ok
private def d741 : DesubTree := (DR 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 2) d741 = true := rfl
private def d737_l2 : List DesubTree := d741 :: d737_l3
private theorem d737_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 2 d737_l2 = true := checkDesubChildren_cons_of d741_ok d737_l3_ok
private def d742 : DesubTree := (DR 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 1) d742 = true := rfl
private def d737_l1 : List DesubTree := d742 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 1 d737_l1 = true := checkDesubChildren_cons_of d742_ok d737_l2_ok
private def d743 : DesubTree := (DR 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 8).setS 1 6).setP 0 0) d743 = true := rfl
private def d737_l0 : List DesubTree := d743 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) 0 F 0 d737_l0 = true := checkDesubChildren_cons_of d743_ok d737_l1_ok
private def d737 : DesubTree := BP 0 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 6) d737 = true := checkDesubTree_branchP_of rfl d737_l0_ok
private def d736_l6 : List DesubTree := d737 :: d736_tl
private theorem d736_l6_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 6 d736_l6 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d744 : DesubTree := (DL 4)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 5) d744 = true := rfl
private def d736_l5 : List DesubTree := d744 :: d736_l6
private theorem d736_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 5 d736_l5 = true := checkDesubChildren_cons_of d744_ok d736_l6_ok
private def d745 : DesubTree := (DL 4)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 4) d745 = true := rfl
private def d736_l4 : List DesubTree := d745 :: d736_l5
private theorem d736_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 4 d736_l4 = true := checkDesubChildren_cons_of d745_ok d736_l5_ok
private def d746 : DesubTree := (DL 4)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 3) d746 = true := rfl
private def d736_l3 : List DesubTree := d746 :: d736_l4
private theorem d736_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 3 d736_l3 = true := checkDesubChildren_cons_of d746_ok d736_l4_ok
private def d747 : DesubTree := (DL 4)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 2) d747 = true := rfl
private def d736_l2 : List DesubTree := d747 :: d736_l3
private theorem d736_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 2 d736_l2 = true := checkDesubChildren_cons_of d747_ok d736_l3_ok
private def d748 : DesubTree := (DL 4)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 1) d748 = true := rfl
private def d736_l1 : List DesubTree := d748 :: d736_l2
private theorem d736_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 1 d736_l1 = true := checkDesubChildren_cons_of d748_ok d736_l2_ok
private def d749 : DesubTree := (DL 4)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 8).setS 1 0) d749 = true := rfl
private def d736_l0 : List DesubTree := d749 :: d736_l1
private theorem d736_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) 1 T 0 d736_l0 = true := checkDesubChildren_cons_of d749_ok d736_l1_ok
private def d736 : DesubTree := BS 1 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 8) d736 = true := checkDesubTree_branchS_of rfl d736_l0_ok
private def d735_l8 : List DesubTree := d736 :: d735_tl
private theorem d735_l8_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 8 d735_l8 = true := checkDesubChildren_cons_of d736_ok d735_tl_ok
private def d750 : DesubTree := (DG 2 1)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 7) d750 = true := rfl
private def d735_l7 : List DesubTree := d750 :: d735_l8
private theorem d735_l7_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 7 d735_l7 = true := checkDesubChildren_cons_of d750_ok d735_l8_ok
private def d751 : DesubTree := (DG 2 1)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 6) d751 = true := rfl
private def d735_l6 : List DesubTree := d751 :: d735_l7
private theorem d735_l6_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 6 d735_l6 = true := checkDesubChildren_cons_of d751_ok d735_l7_ok
private def d752_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d752_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 7 d752_tl = true := rfl
private def d753_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 688 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d753_tl_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 6 d753_tl = true := rfl
private def d754 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 685 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 5) d754 = true := rfl
private def d753_l5 : List DesubTree := d754 :: d753_tl
private theorem d753_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 5 d753_l5 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d755 : DesubTree := (DR 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 4) d755 = true := rfl
private def d753_l4 : List DesubTree := d755 :: d753_l5
private theorem d753_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 4 d753_l4 = true := checkDesubChildren_cons_of d755_ok d753_l5_ok
private def d756 : DesubTree := (DR 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 3) d756 = true := rfl
private def d753_l3 : List DesubTree := d756 :: d753_l4
private theorem d753_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 3 d753_l3 = true := checkDesubChildren_cons_of d756_ok d753_l4_ok
private def d757 : DesubTree := (DR 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 2) d757 = true := rfl
private def d753_l2 : List DesubTree := d757 :: d753_l3
private theorem d753_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 2 d753_l2 = true := checkDesubChildren_cons_of d757_ok d753_l3_ok
private def d758 : DesubTree := (DR 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 1) d758 = true := rfl
private def d753_l1 : List DesubTree := d758 :: d753_l2
private theorem d753_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 1 d753_l1 = true := checkDesubChildren_cons_of d758_ok d753_l2_ok
private def d759 : DesubTree := (DR 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_587 ((((A0.setS 0 6).setP 1 5).setS 1 6).setP 0 0) d759 = true := rfl
private def d753_l0 : List DesubTree := d759 :: d753_l1
private theorem d753_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) 0 F 0 d753_l0 = true := checkDesubChildren_cons_of d759_ok d753_l1_ok
private def d753 : DesubTree := BP 0 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 6) d753 = true := checkDesubTree_branchP_of rfl d753_l0_ok
private def d752_l6 : List DesubTree := d753 :: d752_tl
private theorem d752_l6_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 6 d752_l6 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d760 : DesubTree := (DL 4)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 5) d760 = true := rfl
private def d752_l5 : List DesubTree := d760 :: d752_l6
private theorem d752_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 5 d752_l5 = true := checkDesubChildren_cons_of d760_ok d752_l6_ok
private def d761 : DesubTree := (DL 4)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 4) d761 = true := rfl
private def d752_l4 : List DesubTree := d761 :: d752_l5
private theorem d752_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 4 d752_l4 = true := checkDesubChildren_cons_of d761_ok d752_l5_ok
private def d762 : DesubTree := (DL 4)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 3) d762 = true := rfl
private def d752_l3 : List DesubTree := d762 :: d752_l4
private theorem d752_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 3 d752_l3 = true := checkDesubChildren_cons_of d762_ok d752_l4_ok
private def d763 : DesubTree := (DL 4)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 2) d763 = true := rfl
private def d752_l2 : List DesubTree := d763 :: d752_l3
private theorem d752_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 2 d752_l2 = true := checkDesubChildren_cons_of d763_ok d752_l3_ok
private def d764 : DesubTree := (DL 4)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 1) d764 = true := rfl
private def d752_l1 : List DesubTree := d764 :: d752_l2
private theorem d752_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 1 d752_l1 = true := checkDesubChildren_cons_of d764_ok d752_l2_ok
private def d765 : DesubTree := (DL 4)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_587 (((A0.setS 0 6).setP 1 5).setS 1 0) d765 = true := rfl
private def d752_l0 : List DesubTree := d765 :: d752_l1
private theorem d752_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) 1 T 0 d752_l0 = true := checkDesubChildren_cons_of d765_ok d752_l1_ok
private def d752 : DesubTree := BS 1 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 5) d752 = true := checkDesubTree_branchS_of rfl d752_l0_ok
private def d735_l5 : List DesubTree := d752 :: d735_l6
private theorem d735_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 5 d735_l5 = true := checkDesubChildren_cons_of d752_ok d735_l6_ok
private def d766 : DesubTree := (DG 2 1)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 4) d766 = true := rfl
private def d735_l4 : List DesubTree := d766 :: d735_l5
private theorem d735_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 4 d735_l4 = true := checkDesubChildren_cons_of d766_ok d735_l5_ok
private def d767 : DesubTree := (DG 2 1)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 3) d767 = true := rfl
private def d735_l3 : List DesubTree := d767 :: d735_l4
private theorem d735_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 3 d735_l3 = true := checkDesubChildren_cons_of d767_ok d735_l4_ok
private def d768 : DesubTree := (DG 2 1)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 2) d768 = true := rfl
private def d735_l2 : List DesubTree := d768 :: d735_l3
private theorem d735_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 2 d735_l2 = true := checkDesubChildren_cons_of d768_ok d735_l3_ok
private def d769 : DesubTree := (DG 2 1)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 1) d769 = true := rfl
private def d735_l1 : List DesubTree := d769 :: d735_l2
private theorem d735_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 1 d735_l1 = true := checkDesubChildren_cons_of d769_ok d735_l2_ok
private def d770 : DesubTree := (DG 2 1)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_587 ((A0.setS 0 6).setP 1 0) d770 = true := rfl
private def d735_l0 : List DesubTree := d770 :: d735_l1
private theorem d735_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 (A0.setS 0 6) 1 F 0 d735_l0 = true := checkDesubChildren_cons_of d770_ok d735_l1_ok
private def d735 : DesubTree := BP 1 d735_l0
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 6) d735 = true := checkDesubTree_branchP_of rfl d735_l0_ok
private def d734_l6 : List DesubTree := d735 :: d734_tl
private theorem d734_l6_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 6 d734_l6 = true := checkDesubChildren_cons_of d735_ok d734_tl_ok
private def d771 : DesubTree := (DL 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 5) d771 = true := rfl
private def d734_l5 : List DesubTree := d771 :: d734_l6
private theorem d734_l5_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 5 d734_l5 = true := checkDesubChildren_cons_of d771_ok d734_l6_ok
private def d772 : DesubTree := (DL 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 4) d772 = true := rfl
private def d734_l4 : List DesubTree := d772 :: d734_l5
private theorem d734_l4_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 4 d734_l4 = true := checkDesubChildren_cons_of d772_ok d734_l5_ok
private def d773 : DesubTree := (DL 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 3) d773 = true := rfl
private def d734_l3 : List DesubTree := d773 :: d734_l4
private theorem d734_l3_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 3 d734_l3 = true := checkDesubChildren_cons_of d773_ok d734_l4_ok
private def d774 : DesubTree := (DL 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 2) d774 = true := rfl
private def d734_l2 : List DesubTree := d774 :: d734_l3
private theorem d734_l2_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 2 d734_l2 = true := checkDesubChildren_cons_of d774_ok d734_l3_ok
private def d775 : DesubTree := (DL 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 1) d775 = true := rfl
private def d734_l1 : List DesubTree := d775 :: d734_l2
private theorem d734_l1_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 1 d734_l1 = true := checkDesubChildren_cons_of d775_ok d734_l2_ok
private def d776 : DesubTree := (DL 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_587 (A0.setS 0 0) d776 = true := rfl
private def d734_l0 : List DesubTree := d776 :: d734_l1
private theorem d734_l0_ok : checkDesubChildren certSigmaS1Tbl st_587 A0 0 T 0 d734_l0 = true := checkDesubChildren_cons_of d776_ok d734_l1_ok
private def d734 : DesubTree := BS 0 d734_l0
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_587 A0 d734 = true := checkDesubTree_branchS_of rfl d734_l0_ok
private theorem st_587_ok : ∃ st mv, certSigmaS1Tbl.get 587 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_587) (mv := MD d734) rfl (checkSigmaMove_desub_of rfl d734_ok)

private def st_588 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d777_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d777_tl_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 7 d777_tl = true := rfl
private def d778_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 692 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 693 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d778_tl_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 6 d778_tl = true := rfl
private def d779 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 691 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 692 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 5) d779 = true := rfl
private def d778_l5 : List DesubTree := d779 :: d778_tl
private theorem d778_l5_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 5 d778_l5 = true := checkDesubChildren_cons_of d779_ok d778_tl_ok
private def d780 : DesubTree := (DR 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 4) d780 = true := rfl
private def d778_l4 : List DesubTree := d780 :: d778_l5
private theorem d778_l4_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 4 d778_l4 = true := checkDesubChildren_cons_of d780_ok d778_l5_ok
private def d781 : DesubTree := (DR 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 3) d781 = true := rfl
private def d778_l3 : List DesubTree := d781 :: d778_l4
private theorem d778_l3_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 3 d778_l3 = true := checkDesubChildren_cons_of d781_ok d778_l4_ok
private def d782 : DesubTree := (DR 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 2) d782 = true := rfl
private def d778_l2 : List DesubTree := d782 :: d778_l3
private theorem d778_l2_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 2 d778_l2 = true := checkDesubChildren_cons_of d782_ok d778_l3_ok
private def d783 : DesubTree := (DR 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 1) d783 = true := rfl
private def d778_l1 : List DesubTree := d783 :: d778_l2
private theorem d778_l1_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 1 d778_l1 = true := checkDesubChildren_cons_of d783_ok d778_l2_ok
private def d784 : DesubTree := (DR 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_588 ((A0.setS 0 6).setP 0 0) d784 = true := rfl
private def d778_l0 : List DesubTree := d784 :: d778_l1
private theorem d778_l0_ok : checkDesubChildren certSigmaS1Tbl st_588 (A0.setS 0 6) 0 F 0 d778_l0 = true := checkDesubChildren_cons_of d784_ok d778_l1_ok
private def d778 : DesubTree := BP 0 d778_l0
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 6) d778 = true := checkDesubTree_branchP_of rfl d778_l0_ok
private def d777_l6 : List DesubTree := d778 :: d777_tl
private theorem d777_l6_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 6 d777_l6 = true := checkDesubChildren_cons_of d778_ok d777_tl_ok
private def d785 : DesubTree := (DL 0)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 5) d785 = true := rfl
private def d777_l5 : List DesubTree := d785 :: d777_l6
private theorem d777_l5_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 5 d777_l5 = true := checkDesubChildren_cons_of d785_ok d777_l6_ok
private def d786 : DesubTree := (DL 0)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 4) d786 = true := rfl
private def d777_l4 : List DesubTree := d786 :: d777_l5
private theorem d777_l4_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 4 d777_l4 = true := checkDesubChildren_cons_of d786_ok d777_l5_ok
private def d787 : DesubTree := (DL 0)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 3) d787 = true := rfl
private def d777_l3 : List DesubTree := d787 :: d777_l4
private theorem d777_l3_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 3 d777_l3 = true := checkDesubChildren_cons_of d787_ok d777_l4_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 2) d788 = true := rfl
private def d777_l2 : List DesubTree := d788 :: d777_l3
private theorem d777_l2_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 2 d777_l2 = true := checkDesubChildren_cons_of d788_ok d777_l3_ok
private def d789 : DesubTree := (DL 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 1) d789 = true := rfl
private def d777_l1 : List DesubTree := d789 :: d777_l2
private theorem d777_l1_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 1 d777_l1 = true := checkDesubChildren_cons_of d789_ok d777_l2_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_588 (A0.setS 0 0) d790 = true := rfl
private def d777_l0 : List DesubTree := d790 :: d777_l1
private theorem d777_l0_ok : checkDesubChildren certSigmaS1Tbl st_588 A0 0 T 0 d777_l0 = true := checkDesubChildren_cons_of d790_ok d777_l1_ok
private def d777 : DesubTree := BS 0 d777_l0
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_588 A0 d777 = true := checkDesubTree_branchS_of rfl d777_l0_ok
private theorem st_588_ok : ∃ st mv, certSigmaS1Tbl.get 588 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_588) (mv := MD d777) rfl (checkSigmaMove_desub_of rfl d777_ok)

private def st_589 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d791_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS1Tbl st_589 A0 0 T 0 d791_tl = true := rfl
private def d791 : DesubTree := BS 0 d791_tl
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_589 A0 d791 = true := checkDesubTree_branchS_of rfl d791_tl_ok
private theorem st_589_ok : ∃ st mv, certSigmaS1Tbl.get 589 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_589) (mv := MD d791) rfl (checkSigmaMove_desub_of rfl d791_ok)

private def st_590 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F])] 7)
private def d792_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 A0 0 F 3 d792_tl = true := rfl
private def d793_tl : List DesubTree := []
private theorem d793_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 11 d793_tl = true := rfl
private def d794_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d794_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 10) 1 F 3 d794_tl = true := rfl
private def d795_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d795_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 9 d795_tl = true := rfl
private def d796 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 8) d796 = true := rfl
private def d795_l8 : List DesubTree := d796 :: d795_tl
private theorem d795_l8_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 8 d795_l8 = true := checkDesubChildren_cons_of d796_ok d795_tl_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 7) d797 = true := rfl
private def d795_l7 : List DesubTree := d797 :: d795_l8
private theorem d795_l7_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 7 d795_l7 = true := checkDesubChildren_cons_of d797_ok d795_l8_ok
private def d798 : DesubTree := (DL 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 6) d798 = true := rfl
private def d795_l6 : List DesubTree := d798 :: d795_l7
private theorem d795_l6_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 6 d795_l6 = true := checkDesubChildren_cons_of d798_ok d795_l7_ok
private def d799 : DesubTree := (DL 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 5) d799 = true := rfl
private def d795_l5 : List DesubTree := d799 :: d795_l6
private theorem d795_l5_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 5 d795_l5 = true := checkDesubChildren_cons_of d799_ok d795_l6_ok
private def d800 : DesubTree := (DL 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 4) d800 = true := rfl
private def d795_l4 : List DesubTree := d800 :: d795_l5
private theorem d795_l4_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 4 d795_l4 = true := checkDesubChildren_cons_of d800_ok d795_l5_ok
private def d801 : DesubTree := (DL 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 3) d801 = true := rfl
private def d795_l3 : List DesubTree := d801 :: d795_l4
private theorem d795_l3_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 3 d795_l3 = true := checkDesubChildren_cons_of d801_ok d795_l4_ok
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 2) d802 = true := rfl
private def d795_l2 : List DesubTree := d802 :: d795_l3
private theorem d795_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 2 d795_l2 = true := checkDesubChildren_cons_of d802_ok d795_l3_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 1) d803 = true := rfl
private def d795_l1 : List DesubTree := d803 :: d795_l2
private theorem d795_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 1 d795_l1 = true := checkDesubChildren_cons_of d803_ok d795_l2_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 0) d804 = true := rfl
private def d795_l0 : List DesubTree := d804 :: d795_l1
private theorem d795_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 0 d795_l0 = true := checkDesubChildren_cons_of d804_ok d795_l1_ok
private def d795 : DesubTree := BS 0 d795_l0
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 2) d795 = true := checkDesubTree_branchS_of rfl d795_l0_ok
private def d794_l2 : List DesubTree := d795 :: d794_tl
private theorem d794_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 10) 1 F 2 d794_l2 = true := checkDesubChildren_cons_of d795_ok d794_tl_ok
private def d805 : DesubTree := (DR 4)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 1) d805 = true := rfl
private def d794_l1 : List DesubTree := d805 :: d794_l2
private theorem d794_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 10) 1 F 1 d794_l1 = true := checkDesubChildren_cons_of d805_ok d794_l2_ok
private def d806 : DesubTree := (DR 4)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 10).setP 1 0) d806 = true := rfl
private def d794_l0 : List DesubTree := d806 :: d794_l1
private theorem d794_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 10) 1 F 0 d794_l0 = true := checkDesubChildren_cons_of d806_ok d794_l1_ok
private def d794 : DesubTree := BP 1 d794_l0
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 10) d794 = true := checkDesubTree_branchP_of rfl d794_l0_ok
private def d793_l10 : List DesubTree := d794 :: d793_tl
private theorem d793_l10_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 10 d793_l10 = true := checkDesubChildren_cons_of d794_ok d793_tl_ok
private def d807 : DesubTree := (DG 2 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 9) d807 = true := rfl
private def d793_l9 : List DesubTree := d807 :: d793_l10
private theorem d793_l9_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 9 d793_l9 = true := checkDesubChildren_cons_of d807_ok d793_l10_ok
private def d808_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d808_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 8) 1 F 3 d808_tl = true := rfl
private def d809_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d809_tl_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 9 d809_tl = true := rfl
private def d810 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 8) d810 = true := rfl
private def d809_l8 : List DesubTree := d810 :: d809_tl
private theorem d809_l8_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 8 d809_l8 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 7) d811 = true := rfl
private def d809_l7 : List DesubTree := d811 :: d809_l8
private theorem d809_l7_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 7 d809_l7 = true := checkDesubChildren_cons_of d811_ok d809_l8_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 6) d812 = true := rfl
private def d809_l6 : List DesubTree := d812 :: d809_l7
private theorem d809_l6_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 6 d809_l6 = true := checkDesubChildren_cons_of d812_ok d809_l7_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 5) d813 = true := rfl
private def d809_l5 : List DesubTree := d813 :: d809_l6
private theorem d809_l5_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 5 d809_l5 = true := checkDesubChildren_cons_of d813_ok d809_l6_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 4) d814 = true := rfl
private def d809_l4 : List DesubTree := d814 :: d809_l5
private theorem d809_l4_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 4 d809_l4 = true := checkDesubChildren_cons_of d814_ok d809_l5_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 3) d815 = true := rfl
private def d809_l3 : List DesubTree := d815 :: d809_l4
private theorem d809_l3_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 3 d809_l3 = true := checkDesubChildren_cons_of d815_ok d809_l4_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 2) d816 = true := rfl
private def d809_l2 : List DesubTree := d816 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 2 d809_l2 = true := checkDesubChildren_cons_of d816_ok d809_l3_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 1) d817 = true := rfl
private def d809_l1 : List DesubTree := d817 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 1 d809_l1 = true := checkDesubChildren_cons_of d817_ok d809_l2_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl st_590 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 0) d818 = true := rfl
private def d809_l0 : List DesubTree := d818 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 0 d809_l0 = true := checkDesubChildren_cons_of d818_ok d809_l1_ok
private def d809 : DesubTree := BS 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 2) d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def d808_l2 : List DesubTree := d809 :: d808_tl
private theorem d808_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 8) 1 F 2 d808_l2 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d819 : DesubTree := (DR 4)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 1) d819 = true := rfl
private def d808_l1 : List DesubTree := d819 :: d808_l2
private theorem d808_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 8) 1 F 1 d808_l1 = true := checkDesubChildren_cons_of d819_ok d808_l2_ok
private def d820 : DesubTree := (DR 4)
private theorem d820_ok : checkDesubTree certSigmaS1Tbl st_590 (((A0.setP 0 2).setS 1 8).setP 1 0) d820 = true := rfl
private def d808_l0 : List DesubTree := d820 :: d808_l1
private theorem d808_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 8) 1 F 0 d808_l0 = true := checkDesubChildren_cons_of d820_ok d808_l1_ok
private def d808 : DesubTree := BP 1 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 8) d808 = true := checkDesubTree_branchP_of rfl d808_l0_ok
private def d793_l8 : List DesubTree := d808 :: d793_l9
private theorem d793_l8_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 8 d793_l8 = true := checkDesubChildren_cons_of d808_ok d793_l9_ok
private def d821 : DesubTree := (DG 2 0)
private theorem d821_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 7) d821 = true := rfl
private def d793_l7 : List DesubTree := d821 :: d793_l8
private theorem d793_l7_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 7 d793_l7 = true := checkDesubChildren_cons_of d821_ok d793_l8_ok
private def d822 : DesubTree := (DG 2 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 6) d822 = true := rfl
private def d793_l6 : List DesubTree := d822 :: d793_l7
private theorem d793_l6_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 6 d793_l6 = true := checkDesubChildren_cons_of d822_ok d793_l7_ok
private def d823 : DesubTree := (DG 2 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 5) d823 = true := rfl
private def d793_l5 : List DesubTree := d823 :: d793_l6
private theorem d793_l5_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 5 d793_l5 = true := checkDesubChildren_cons_of d823_ok d793_l6_ok
private def d824 : DesubTree := (DG 2 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 4) d824 = true := rfl
private def d793_l4 : List DesubTree := d824 :: d793_l5
private theorem d793_l4_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 4 d793_l4 = true := checkDesubChildren_cons_of d824_ok d793_l5_ok
private def d825 : DesubTree := (DG 2 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 3) d825 = true := rfl
private def d793_l3 : List DesubTree := d825 :: d793_l4
private theorem d793_l3_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 3 d793_l3 = true := checkDesubChildren_cons_of d825_ok d793_l4_ok
private def d826 : DesubTree := (DG 2 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 2) d826 = true := rfl
private def d793_l2 : List DesubTree := d826 :: d793_l3
private theorem d793_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 2 d793_l2 = true := checkDesubChildren_cons_of d826_ok d793_l3_ok
private def d827 : DesubTree := (DG 2 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 1) d827 = true := rfl
private def d793_l1 : List DesubTree := d827 :: d793_l2
private theorem d793_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 1 d793_l1 = true := checkDesubChildren_cons_of d827_ok d793_l2_ok
private def d828 : DesubTree := (DG 2 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl st_590 ((A0.setP 0 2).setS 1 0) d828 = true := rfl
private def d793_l0 : List DesubTree := d828 :: d793_l1
private theorem d793_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 (A0.setP 0 2) 1 T 0 d793_l0 = true := checkDesubChildren_cons_of d828_ok d793_l1_ok
private def d793 : DesubTree := BS 1 d793_l0
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_590 (A0.setP 0 2) d793 = true := checkDesubTree_branchS_of rfl d793_l0_ok
private def d792_l2 : List DesubTree := d793 :: d792_tl
private theorem d792_l2_ok : checkDesubChildren certSigmaS1Tbl st_590 A0 0 F 2 d792_l2 = true := checkDesubChildren_cons_of d793_ok d792_tl_ok
private def d829 : DesubTree := (DR 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl st_590 (A0.setP 0 1) d829 = true := rfl
private def d792_l1 : List DesubTree := d829 :: d792_l2
private theorem d792_l1_ok : checkDesubChildren certSigmaS1Tbl st_590 A0 0 F 1 d792_l1 = true := checkDesubChildren_cons_of d829_ok d792_l2_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl st_590 (A0.setP 0 0) d830 = true := rfl
private def d792_l0 : List DesubTree := d830 :: d792_l1
private theorem d792_l0_ok : checkDesubChildren certSigmaS1Tbl st_590 A0 0 F 0 d792_l0 = true := checkDesubChildren_cons_of d830_ok d792_l1_ok
private def d792 : DesubTree := BP 0 d792_l0
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_590 A0 d792 = true := checkDesubTree_branchP_of rfl d792_l0_ok
private theorem st_590_ok : ∃ st mv, certSigmaS1Tbl.get 590 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_590) (mv := MD d792) rfl (checkSigmaMove_desub_of rfl d792_ok)

private def st_591 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d831_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d831_tl_ok : checkDesubChildren certSigmaS1Tbl st_591 A0 0 F 3 d831_tl = true := rfl
private def d832_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d832_tl_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 9 d832_tl = true := rfl
private def d833 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d833_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 8) d833 = true := rfl
private def d832_l8 : List DesubTree := d833 :: d832_tl
private theorem d832_l8_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 8 d832_l8 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d834 : DesubTree := (DL 0)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 7) d834 = true := rfl
private def d832_l7 : List DesubTree := d834 :: d832_l8
private theorem d832_l7_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 7 d832_l7 = true := checkDesubChildren_cons_of d834_ok d832_l8_ok
private def d835 : DesubTree := (DL 0)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 6) d835 = true := rfl
private def d832_l6 : List DesubTree := d835 :: d832_l7
private theorem d832_l6_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 6 d832_l6 = true := checkDesubChildren_cons_of d835_ok d832_l7_ok
private def d836 : DesubTree := (DL 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 5) d836 = true := rfl
private def d832_l5 : List DesubTree := d836 :: d832_l6
private theorem d832_l5_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 5 d832_l5 = true := checkDesubChildren_cons_of d836_ok d832_l6_ok
private def d837 : DesubTree := (DL 0)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 4) d837 = true := rfl
private def d832_l4 : List DesubTree := d837 :: d832_l5
private theorem d832_l4_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 4 d832_l4 = true := checkDesubChildren_cons_of d837_ok d832_l5_ok
private def d838 : DesubTree := (DL 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 3) d838 = true := rfl
private def d832_l3 : List DesubTree := d838 :: d832_l4
private theorem d832_l3_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 3 d832_l3 = true := checkDesubChildren_cons_of d838_ok d832_l4_ok
private def d839 : DesubTree := (DL 0)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 2) d839 = true := rfl
private def d832_l2 : List DesubTree := d839 :: d832_l3
private theorem d832_l2_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 2 d832_l2 = true := checkDesubChildren_cons_of d839_ok d832_l3_ok
private def d840 : DesubTree := (DL 0)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 1) d840 = true := rfl
private def d832_l1 : List DesubTree := d840 :: d832_l2
private theorem d832_l1_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 1 d832_l1 = true := checkDesubChildren_cons_of d840_ok d832_l2_ok
private def d841 : DesubTree := (DL 0)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl st_591 ((A0.setP 0 2).setS 0 0) d841 = true := rfl
private def d832_l0 : List DesubTree := d841 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS1Tbl st_591 (A0.setP 0 2) 0 T 0 d832_l0 = true := checkDesubChildren_cons_of d841_ok d832_l1_ok
private def d832 : DesubTree := BS 0 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS1Tbl st_591 (A0.setP 0 2) d832 = true := checkDesubTree_branchS_of rfl d832_l0_ok
private def d831_l2 : List DesubTree := d832 :: d831_tl
private theorem d831_l2_ok : checkDesubChildren certSigmaS1Tbl st_591 A0 0 F 2 d831_l2 = true := checkDesubChildren_cons_of d832_ok d831_tl_ok
private def d842 : DesubTree := (DR 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl st_591 (A0.setP 0 1) d842 = true := rfl
private def d831_l1 : List DesubTree := d842 :: d831_l2
private theorem d831_l1_ok : checkDesubChildren certSigmaS1Tbl st_591 A0 0 F 1 d831_l1 = true := checkDesubChildren_cons_of d842_ok d831_l2_ok
private def d843 : DesubTree := (DR 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl st_591 (A0.setP 0 0) d843 = true := rfl
private def d831_l0 : List DesubTree := d843 :: d831_l1
private theorem d831_l0_ok : checkDesubChildren certSigmaS1Tbl st_591 A0 0 F 0 d831_l0 = true := checkDesubChildren_cons_of d843_ok d831_l1_ok
private def d831 : DesubTree := BP 0 d831_l0
private theorem d831_ok : checkDesubTree certSigmaS1Tbl st_591 A0 d831 = true := checkDesubTree_branchP_of rfl d831_l0_ok
private theorem st_591_ok : ∃ st mv, certSigmaS1Tbl.get 591 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_591) (mv := MD d831) rfl (checkSigmaMove_desub_of rfl d831_ok)

private def st_592 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 3)
private def d844_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS1Tbl st_592 A0 0 F 3 d844_tl = true := rfl
private def d845_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d845_tl_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 9 d845_tl = true := rfl
private def d846 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d846_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 8) d846 = true := rfl
private def d845_l8 : List DesubTree := d846 :: d845_tl
private theorem d845_l8_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 8 d845_l8 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d847 : DesubTree := (DL 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 7) d847 = true := rfl
private def d845_l7 : List DesubTree := d847 :: d845_l8
private theorem d845_l7_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 7 d845_l7 = true := checkDesubChildren_cons_of d847_ok d845_l8_ok
private def d848 : DesubTree := (DL 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 6) d848 = true := rfl
private def d845_l6 : List DesubTree := d848 :: d845_l7
private theorem d845_l6_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 6 d845_l6 = true := checkDesubChildren_cons_of d848_ok d845_l7_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 5) d849 = true := rfl
private def d845_l5 : List DesubTree := d849 :: d845_l6
private theorem d845_l5_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 5 d845_l5 = true := checkDesubChildren_cons_of d849_ok d845_l6_ok
private def d850 : DesubTree := (DL 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 4) d850 = true := rfl
private def d845_l4 : List DesubTree := d850 :: d845_l5
private theorem d845_l4_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 4 d845_l4 = true := checkDesubChildren_cons_of d850_ok d845_l5_ok
private def d851 : DesubTree := (DL 0)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 3) d851 = true := rfl
private def d845_l3 : List DesubTree := d851 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 3 d845_l3 = true := checkDesubChildren_cons_of d851_ok d845_l4_ok
private def d852 : DesubTree := (DL 0)
private theorem d852_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 2) d852 = true := rfl
private def d845_l2 : List DesubTree := d852 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 2 d845_l2 = true := checkDesubChildren_cons_of d852_ok d845_l3_ok
private def d853 : DesubTree := (DL 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 1) d853 = true := rfl
private def d845_l1 : List DesubTree := d853 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 1 d845_l1 = true := checkDesubChildren_cons_of d853_ok d845_l2_ok
private def d854 : DesubTree := (DL 0)
private theorem d854_ok : checkDesubTree certSigmaS1Tbl st_592 ((A0.setP 0 2).setS 0 0) d854 = true := rfl
private def d845_l0 : List DesubTree := d854 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS1Tbl st_592 (A0.setP 0 2) 0 T 0 d845_l0 = true := checkDesubChildren_cons_of d854_ok d845_l1_ok
private def d845 : DesubTree := BS 0 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS1Tbl st_592 (A0.setP 0 2) d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private def d844_l2 : List DesubTree := d845 :: d844_tl
private theorem d844_l2_ok : checkDesubChildren certSigmaS1Tbl st_592 A0 0 F 2 d844_l2 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d855 : DesubTree := (DR 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl st_592 (A0.setP 0 1) d855 = true := rfl
private def d844_l1 : List DesubTree := d855 :: d844_l2
private theorem d844_l1_ok : checkDesubChildren certSigmaS1Tbl st_592 A0 0 F 1 d844_l1 = true := checkDesubChildren_cons_of d855_ok d844_l2_ok
private def d856 : DesubTree := (DR 0)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl st_592 (A0.setP 0 0) d856 = true := rfl
private def d844_l0 : List DesubTree := d856 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS1Tbl st_592 A0 0 F 0 d844_l0 = true := checkDesubChildren_cons_of d856_ok d844_l1_ok
private def d844 : DesubTree := BP 0 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS1Tbl st_592 A0 d844 = true := checkDesubTree_branchP_of rfl d844_l0_ok
private theorem st_592_ok : ∃ st mv, certSigmaS1Tbl.get 592 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_592) (mv := MD d844) rfl (checkSigmaMove_desub_of rfl d844_ok)

private def st_593 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F])] 7)
private def d857_tl : List DesubTree := []
private theorem d857_tl_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 11 d857_tl = true := rfl
private def d858_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d858_tl_ok : checkDesubChildren certSigmaS1Tbl st_593 (A0.setS 0 10) 1 F 3 d858_tl = true := rfl
private def d859_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d859_tl_ok : checkDesubChildren certSigmaS1Tbl st_593 ((A0.setS 0 10).setP 1 2) 1 T 0 d859_tl = true := rfl
private def d859 : DesubTree := BS 1 d859_tl
private theorem d859_ok : checkDesubTree certSigmaS1Tbl st_593 ((A0.setS 0 10).setP 1 2) d859 = true := checkDesubTree_branchS_of rfl d859_tl_ok
private def d858_l2 : List DesubTree := d859 :: d858_tl
private theorem d858_l2_ok : checkDesubChildren certSigmaS1Tbl st_593 (A0.setS 0 10) 1 F 2 d858_l2 = true := checkDesubChildren_cons_of d859_ok d858_tl_ok
private def d860 : DesubTree := (DG 2 1)
private theorem d860_ok : checkDesubTree certSigmaS1Tbl st_593 ((A0.setS 0 10).setP 1 1) d860 = true := rfl
private def d858_l1 : List DesubTree := d860 :: d858_l2
private theorem d858_l1_ok : checkDesubChildren certSigmaS1Tbl st_593 (A0.setS 0 10) 1 F 1 d858_l1 = true := checkDesubChildren_cons_of d860_ok d858_l2_ok
private def d861 : DesubTree := (DG 2 1)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl st_593 ((A0.setS 0 10).setP 1 0) d861 = true := rfl
private def d858_l0 : List DesubTree := d861 :: d858_l1
private theorem d858_l0_ok : checkDesubChildren certSigmaS1Tbl st_593 (A0.setS 0 10) 1 F 0 d858_l0 = true := checkDesubChildren_cons_of d861_ok d858_l1_ok
private def d858 : DesubTree := BP 1 d858_l0
private theorem d858_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 10) d858 = true := checkDesubTree_branchP_of rfl d858_l0_ok
private def d857_l10 : List DesubTree := d858 :: d857_tl
private theorem d857_l10_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 10 d857_l10 = true := checkDesubChildren_cons_of d858_ok d857_tl_ok
private def d862 : DesubTree := (DL 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 9) d862 = true := rfl
private def d857_l9 : List DesubTree := d862 :: d857_l10
private theorem d857_l9_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 9 d857_l9 = true := checkDesubChildren_cons_of d862_ok d857_l10_ok
private def d863 : DesubTree := (DL 0)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 8) d863 = true := rfl
private def d857_l8 : List DesubTree := d863 :: d857_l9
private theorem d857_l8_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 8 d857_l8 = true := checkDesubChildren_cons_of d863_ok d857_l9_ok
private def d864 : DesubTree := (DL 0)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 7) d864 = true := rfl
private def d857_l7 : List DesubTree := d864 :: d857_l8
private theorem d857_l7_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 7 d857_l7 = true := checkDesubChildren_cons_of d864_ok d857_l8_ok
private def d865 : DesubTree := (DL 0)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 6) d865 = true := rfl
private def d857_l6 : List DesubTree := d865 :: d857_l7
private theorem d857_l6_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 6 d857_l6 = true := checkDesubChildren_cons_of d865_ok d857_l7_ok
private def d866 : DesubTree := (DL 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 5) d866 = true := rfl
private def d857_l5 : List DesubTree := d866 :: d857_l6
private theorem d857_l5_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 5 d857_l5 = true := checkDesubChildren_cons_of d866_ok d857_l6_ok
private def d867 : DesubTree := (DL 0)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 4) d867 = true := rfl
private def d857_l4 : List DesubTree := d867 :: d857_l5
private theorem d857_l4_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 4 d857_l4 = true := checkDesubChildren_cons_of d867_ok d857_l5_ok
private def d868 : DesubTree := (DL 0)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 3) d868 = true := rfl
private def d857_l3 : List DesubTree := d868 :: d857_l4
private theorem d857_l3_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 3 d857_l3 = true := checkDesubChildren_cons_of d868_ok d857_l4_ok
private def d869 : DesubTree := (DL 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 2) d869 = true := rfl
private def d857_l2 : List DesubTree := d869 :: d857_l3
private theorem d857_l2_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 2 d857_l2 = true := checkDesubChildren_cons_of d869_ok d857_l3_ok
private def d870 : DesubTree := (DL 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 1) d870 = true := rfl
private def d857_l1 : List DesubTree := d870 :: d857_l2
private theorem d857_l1_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 1 d857_l1 = true := checkDesubChildren_cons_of d870_ok d857_l2_ok
private def d871 : DesubTree := (DL 0)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl st_593 (A0.setS 0 0) d871 = true := rfl
private def d857_l0 : List DesubTree := d871 :: d857_l1
private theorem d857_l0_ok : checkDesubChildren certSigmaS1Tbl st_593 A0 0 T 0 d857_l0 = true := checkDesubChildren_cons_of d871_ok d857_l1_ok
private def d857 : DesubTree := BS 0 d857_l0
private theorem d857_ok : checkDesubTree certSigmaS1Tbl st_593 A0 d857 = true := checkDesubTree_branchS_of rfl d857_l0_ok
private theorem st_593_ok : ∃ st mv, certSigmaS1Tbl.get 593 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_593) (mv := MD d857) rfl (checkSigmaMove_desub_of rfl d857_ok)

private def st_594 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d872_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d872_tl_ok : checkDesubChildren certSigmaS1Tbl st_594 A0 0 T 0 d872_tl = true := rfl
private def d872 : DesubTree := BS 0 d872_tl
private theorem d872_ok : checkDesubTree certSigmaS1Tbl st_594 A0 d872 = true := checkDesubTree_branchS_of rfl d872_tl_ok
private theorem st_594_ok : ∃ st mv, certSigmaS1Tbl.get 594 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_594) (mv := MD d872) rfl (checkSigmaMove_desub_of rfl d872_ok)

private def st_595 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 3)
private def d873_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d873_tl_ok : checkDesubChildren certSigmaS1Tbl st_595 A0 0 T 0 d873_tl = true := rfl
private def d873 : DesubTree := BS 0 d873_tl
private theorem d873_ok : checkDesubTree certSigmaS1Tbl st_595 A0 d873 = true := checkDesubTree_branchS_of rfl d873_tl_ok
private theorem st_595_ok : ∃ st mv, certSigmaS1Tbl.get 595 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_595) (mv := MD d873) rfl (checkSigmaMove_desub_of rfl d873_ok)

private def st_596 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F])] 7)
private def d874_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d874_tl_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 5 d874_tl = true := rfl
private def d875_tl : List DesubTree := [(DG 2 0)]
private theorem d875_tl_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 10 d875_tl = true := rfl
private def d876_tl : List DesubTree := [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d876_tl_ok : checkDesubChildren certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 9) 1 F 0 d876_tl = true := rfl
private def d876 : DesubTree := BP 1 d876_tl
private theorem d876_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 9) d876 = true := checkDesubTree_branchP_of rfl d876_tl_ok
private def d875_l9 : List DesubTree := d876 :: d875_tl
private theorem d875_l9_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 9 d875_l9 = true := checkDesubChildren_cons_of d876_ok d875_tl_ok
private def d877 : DesubTree := (DG 2 0)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 8) d877 = true := rfl
private def d875_l8 : List DesubTree := d877 :: d875_l9
private theorem d875_l8_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 8 d875_l8 = true := checkDesubChildren_cons_of d877_ok d875_l9_ok
private def d878 : DesubTree := (DG 2 0)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 7) d878 = true := rfl
private def d875_l7 : List DesubTree := d878 :: d875_l8
private theorem d875_l7_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 7 d875_l7 = true := checkDesubChildren_cons_of d878_ok d875_l8_ok
private def d879 : DesubTree := (DG 2 0)
private theorem d879_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 6) d879 = true := rfl
private def d875_l6 : List DesubTree := d879 :: d875_l7
private theorem d875_l6_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 6 d875_l6 = true := checkDesubChildren_cons_of d879_ok d875_l7_ok
private def d880 : DesubTree := (DG 2 0)
private theorem d880_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 5) d880 = true := rfl
private def d875_l5 : List DesubTree := d880 :: d875_l6
private theorem d875_l5_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 5 d875_l5 = true := checkDesubChildren_cons_of d880_ok d875_l6_ok
private def d881 : DesubTree := (DG 2 0)
private theorem d881_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 4) d881 = true := rfl
private def d875_l4 : List DesubTree := d881 :: d875_l5
private theorem d875_l4_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 4 d875_l4 = true := checkDesubChildren_cons_of d881_ok d875_l5_ok
private def d882 : DesubTree := (DG 2 0)
private theorem d882_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 3) d882 = true := rfl
private def d875_l3 : List DesubTree := d882 :: d875_l4
private theorem d875_l3_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 3 d875_l3 = true := checkDesubChildren_cons_of d882_ok d875_l4_ok
private def d883 : DesubTree := (DG 2 0)
private theorem d883_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 2) d883 = true := rfl
private def d875_l2 : List DesubTree := d883 :: d875_l3
private theorem d875_l2_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 2 d875_l2 = true := checkDesubChildren_cons_of d883_ok d875_l3_ok
private def d884 : DesubTree := (DG 2 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 1) d884 = true := rfl
private def d875_l1 : List DesubTree := d884 :: d875_l2
private theorem d875_l1_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 1 d875_l1 = true := checkDesubChildren_cons_of d884_ok d875_l2_ok
private def d885 : DesubTree := (DG 2 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl st_596 ((A0.setP 0 4).setS 1 0) d885 = true := rfl
private def d875_l0 : List DesubTree := d885 :: d875_l1
private theorem d875_l0_ok : checkDesubChildren certSigmaS1Tbl st_596 (A0.setP 0 4) 1 T 0 d875_l0 = true := checkDesubChildren_cons_of d885_ok d875_l1_ok
private def d875 : DesubTree := BS 1 d875_l0
private theorem d875_ok : checkDesubTree certSigmaS1Tbl st_596 (A0.setP 0 4) d875 = true := checkDesubTree_branchS_of rfl d875_l0_ok
private def d874_l4 : List DesubTree := d875 :: d874_tl
private theorem d874_l4_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 4 d874_l4 = true := checkDesubChildren_cons_of d875_ok d874_tl_ok
private def d886 : DesubTree := (DR 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl st_596 (A0.setP 0 3) d886 = true := rfl
private def d874_l3 : List DesubTree := d886 :: d874_l4
private theorem d874_l3_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 3 d874_l3 = true := checkDesubChildren_cons_of d886_ok d874_l4_ok
private def d887 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d887_ok : checkDesubTree certSigmaS1Tbl st_596 (A0.setP 0 2) d887 = true := rfl
private def d874_l2 : List DesubTree := d887 :: d874_l3
private theorem d874_l2_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 2 d874_l2 = true := checkDesubChildren_cons_of d887_ok d874_l3_ok
private def d888 : DesubTree := (DR 0)
private theorem d888_ok : checkDesubTree certSigmaS1Tbl st_596 (A0.setP 0 1) d888 = true := rfl
private def d874_l1 : List DesubTree := d888 :: d874_l2
private theorem d874_l1_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 1 d874_l1 = true := checkDesubChildren_cons_of d888_ok d874_l2_ok
private def d889 : DesubTree := (DR 0)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl st_596 (A0.setP 0 0) d889 = true := rfl
private def d874_l0 : List DesubTree := d889 :: d874_l1
private theorem d874_l0_ok : checkDesubChildren certSigmaS1Tbl st_596 A0 0 F 0 d874_l0 = true := checkDesubChildren_cons_of d889_ok d874_l1_ok
private def d874 : DesubTree := BP 0 d874_l0
private theorem d874_ok : checkDesubTree certSigmaS1Tbl st_596 A0 d874 = true := checkDesubTree_branchP_of rfl d874_l0_ok
private theorem st_596_ok : ∃ st mv, certSigmaS1Tbl.get 596 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_596) (mv := MD d874) rfl (checkSigmaMove_desub_of rfl d874_ok)

private def st_597 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F])] 7)
private def d890_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d890_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 A0 0 F 3 d890_tl = true := rfl
private def d891_tl : List DesubTree := []
private theorem d891_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 11 d891_tl = true := rfl
private def d892_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d892_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 10) 1 F 3 d892_tl = true := rfl
private def d893_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d893_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 9 d893_tl = true := rfl
private def d894 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d894_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 8) d894 = true := rfl
private def d893_l8 : List DesubTree := d894 :: d893_tl
private theorem d893_l8_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 8 d893_l8 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d895 : DesubTree := (DL 0)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 7) d895 = true := rfl
private def d893_l7 : List DesubTree := d895 :: d893_l8
private theorem d893_l7_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 7 d893_l7 = true := checkDesubChildren_cons_of d895_ok d893_l8_ok
private def d896 : DesubTree := (DL 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 6) d896 = true := rfl
private def d893_l6 : List DesubTree := d896 :: d893_l7
private theorem d893_l6_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 6 d893_l6 = true := checkDesubChildren_cons_of d896_ok d893_l7_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 5) d897 = true := rfl
private def d893_l5 : List DesubTree := d897 :: d893_l6
private theorem d893_l5_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 5 d893_l5 = true := checkDesubChildren_cons_of d897_ok d893_l6_ok
private def d898 : DesubTree := (DL 0)
private theorem d898_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 4) d898 = true := rfl
private def d893_l4 : List DesubTree := d898 :: d893_l5
private theorem d893_l4_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 4 d893_l4 = true := checkDesubChildren_cons_of d898_ok d893_l5_ok
private def d899 : DesubTree := (DL 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 3) d899 = true := rfl
private def d893_l3 : List DesubTree := d899 :: d893_l4
private theorem d893_l3_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 3 d893_l3 = true := checkDesubChildren_cons_of d899_ok d893_l4_ok
private def d900 : DesubTree := (DL 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 2) d900 = true := rfl
private def d893_l2 : List DesubTree := d900 :: d893_l3
private theorem d893_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 2 d893_l2 = true := checkDesubChildren_cons_of d900_ok d893_l3_ok
private def d901 : DesubTree := (DL 0)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 1) d901 = true := rfl
private def d893_l1 : List DesubTree := d901 :: d893_l2
private theorem d893_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 1 d893_l1 = true := checkDesubChildren_cons_of d901_ok d893_l2_ok
private def d902 : DesubTree := (DL 0)
private theorem d902_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 10).setP 1 2).setS 0 0) d902 = true := rfl
private def d893_l0 : List DesubTree := d902 :: d893_l1
private theorem d893_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) 0 T 0 d893_l0 = true := checkDesubChildren_cons_of d902_ok d893_l1_ok
private def d893 : DesubTree := BS 0 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 2) d893 = true := checkDesubTree_branchS_of rfl d893_l0_ok
private def d892_l2 : List DesubTree := d893 :: d892_tl
private theorem d892_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 10) 1 F 2 d892_l2 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d903 : DesubTree := (DR 4)
private theorem d903_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 1) d903 = true := rfl
private def d892_l1 : List DesubTree := d903 :: d892_l2
private theorem d892_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 10) 1 F 1 d892_l1 = true := checkDesubChildren_cons_of d903_ok d892_l2_ok
private def d904 : DesubTree := (DR 4)
private theorem d904_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 10).setP 1 0) d904 = true := rfl
private def d892_l0 : List DesubTree := d904 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 10) 1 F 0 d892_l0 = true := checkDesubChildren_cons_of d904_ok d892_l1_ok
private def d892 : DesubTree := BP 1 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 10) d892 = true := checkDesubTree_branchP_of rfl d892_l0_ok
private def d891_l10 : List DesubTree := d892 :: d891_tl
private theorem d891_l10_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 10 d891_l10 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d905 : DesubTree := (DG 2 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 9) d905 = true := rfl
private def d891_l9 : List DesubTree := d905 :: d891_l10
private theorem d891_l9_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 9 d891_l9 = true := checkDesubChildren_cons_of d905_ok d891_l10_ok
private def d906_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d906_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 8) 1 F 3 d906_tl = true := rfl
private def d907_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d907_tl_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 9 d907_tl = true := rfl
private def d908 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d908_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 8) d908 = true := rfl
private def d907_l8 : List DesubTree := d908 :: d907_tl
private theorem d907_l8_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 8 d907_l8 = true := checkDesubChildren_cons_of d908_ok d907_tl_ok
private def d909 : DesubTree := (DL 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 7) d909 = true := rfl
private def d907_l7 : List DesubTree := d909 :: d907_l8
private theorem d907_l7_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 7 d907_l7 = true := checkDesubChildren_cons_of d909_ok d907_l8_ok
private def d910 : DesubTree := (DL 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 6) d910 = true := rfl
private def d907_l6 : List DesubTree := d910 :: d907_l7
private theorem d907_l6_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 6 d907_l6 = true := checkDesubChildren_cons_of d910_ok d907_l7_ok
private def d911 : DesubTree := (DL 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 5) d911 = true := rfl
private def d907_l5 : List DesubTree := d911 :: d907_l6
private theorem d907_l5_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 5 d907_l5 = true := checkDesubChildren_cons_of d911_ok d907_l6_ok
private def d912 : DesubTree := (DL 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 4) d912 = true := rfl
private def d907_l4 : List DesubTree := d912 :: d907_l5
private theorem d907_l4_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 4 d907_l4 = true := checkDesubChildren_cons_of d912_ok d907_l5_ok
private def d913 : DesubTree := (DL 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 3) d913 = true := rfl
private def d907_l3 : List DesubTree := d913 :: d907_l4
private theorem d907_l3_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 3 d907_l3 = true := checkDesubChildren_cons_of d913_ok d907_l4_ok
private def d914 : DesubTree := (DL 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 2) d914 = true := rfl
private def d907_l2 : List DesubTree := d914 :: d907_l3
private theorem d907_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 2 d907_l2 = true := checkDesubChildren_cons_of d914_ok d907_l3_ok
private def d915 : DesubTree := (DL 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 1) d915 = true := rfl
private def d907_l1 : List DesubTree := d915 :: d907_l2
private theorem d907_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 1 d907_l1 = true := checkDesubChildren_cons_of d915_ok d907_l2_ok
private def d916 : DesubTree := (DL 0)
private theorem d916_ok : checkDesubTree certSigmaS1Tbl st_597 ((((A0.setP 0 2).setS 1 8).setP 1 2).setS 0 0) d916 = true := rfl
private def d907_l0 : List DesubTree := d916 :: d907_l1
private theorem d907_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) 0 T 0 d907_l0 = true := checkDesubChildren_cons_of d916_ok d907_l1_ok
private def d907 : DesubTree := BS 0 d907_l0
private theorem d907_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 2) d907 = true := checkDesubTree_branchS_of rfl d907_l0_ok
private def d906_l2 : List DesubTree := d907 :: d906_tl
private theorem d906_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 8) 1 F 2 d906_l2 = true := checkDesubChildren_cons_of d907_ok d906_tl_ok
private def d917 : DesubTree := (DR 4)
private theorem d917_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 1) d917 = true := rfl
private def d906_l1 : List DesubTree := d917 :: d906_l2
private theorem d906_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 8) 1 F 1 d906_l1 = true := checkDesubChildren_cons_of d917_ok d906_l2_ok
private def d918 : DesubTree := (DR 4)
private theorem d918_ok : checkDesubTree certSigmaS1Tbl st_597 (((A0.setP 0 2).setS 1 8).setP 1 0) d918 = true := rfl
private def d906_l0 : List DesubTree := d918 :: d906_l1
private theorem d906_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 8) 1 F 0 d906_l0 = true := checkDesubChildren_cons_of d918_ok d906_l1_ok
private def d906 : DesubTree := BP 1 d906_l0
private theorem d906_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 8) d906 = true := checkDesubTree_branchP_of rfl d906_l0_ok
private def d891_l8 : List DesubTree := d906 :: d891_l9
private theorem d891_l8_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 8 d891_l8 = true := checkDesubChildren_cons_of d906_ok d891_l9_ok
private def d919 : DesubTree := (DG 2 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 7) d919 = true := rfl
private def d891_l7 : List DesubTree := d919 :: d891_l8
private theorem d891_l7_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 7 d891_l7 = true := checkDesubChildren_cons_of d919_ok d891_l8_ok
private def d920 : DesubTree := (DG 2 0)
private theorem d920_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 6) d920 = true := rfl
private def d891_l6 : List DesubTree := d920 :: d891_l7
private theorem d891_l6_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 6 d891_l6 = true := checkDesubChildren_cons_of d920_ok d891_l7_ok
private def d921 : DesubTree := (DG 2 0)
private theorem d921_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 5) d921 = true := rfl
private def d891_l5 : List DesubTree := d921 :: d891_l6
private theorem d891_l5_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 5 d891_l5 = true := checkDesubChildren_cons_of d921_ok d891_l6_ok
private def d922 : DesubTree := (DG 2 0)
private theorem d922_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 4) d922 = true := rfl
private def d891_l4 : List DesubTree := d922 :: d891_l5
private theorem d891_l4_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 4 d891_l4 = true := checkDesubChildren_cons_of d922_ok d891_l5_ok
private def d923 : DesubTree := (DG 2 0)
private theorem d923_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 3) d923 = true := rfl
private def d891_l3 : List DesubTree := d923 :: d891_l4
private theorem d891_l3_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 3 d891_l3 = true := checkDesubChildren_cons_of d923_ok d891_l4_ok
private def d924 : DesubTree := (DG 2 0)
private theorem d924_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 2) d924 = true := rfl
private def d891_l2 : List DesubTree := d924 :: d891_l3
private theorem d891_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 2 d891_l2 = true := checkDesubChildren_cons_of d924_ok d891_l3_ok
private def d925 : DesubTree := (DG 2 0)
private theorem d925_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 1) d925 = true := rfl
private def d891_l1 : List DesubTree := d925 :: d891_l2
private theorem d891_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 1 d891_l1 = true := checkDesubChildren_cons_of d925_ok d891_l2_ok
private def d926 : DesubTree := (DG 2 0)
private theorem d926_ok : checkDesubTree certSigmaS1Tbl st_597 ((A0.setP 0 2).setS 1 0) d926 = true := rfl
private def d891_l0 : List DesubTree := d926 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 (A0.setP 0 2) 1 T 0 d891_l0 = true := checkDesubChildren_cons_of d926_ok d891_l1_ok
private def d891 : DesubTree := BS 1 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS1Tbl st_597 (A0.setP 0 2) d891 = true := checkDesubTree_branchS_of rfl d891_l0_ok
private def d890_l2 : List DesubTree := d891 :: d890_tl
private theorem d890_l2_ok : checkDesubChildren certSigmaS1Tbl st_597 A0 0 F 2 d890_l2 = true := checkDesubChildren_cons_of d891_ok d890_tl_ok
private def d927 : DesubTree := (DR 0)
private theorem d927_ok : checkDesubTree certSigmaS1Tbl st_597 (A0.setP 0 1) d927 = true := rfl
private def d890_l1 : List DesubTree := d927 :: d890_l2
private theorem d890_l1_ok : checkDesubChildren certSigmaS1Tbl st_597 A0 0 F 1 d890_l1 = true := checkDesubChildren_cons_of d927_ok d890_l2_ok
private def d928 : DesubTree := (DR 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl st_597 (A0.setP 0 0) d928 = true := rfl
private def d890_l0 : List DesubTree := d928 :: d890_l1
private theorem d890_l0_ok : checkDesubChildren certSigmaS1Tbl st_597 A0 0 F 0 d890_l0 = true := checkDesubChildren_cons_of d928_ok d890_l1_ok
private def d890 : DesubTree := BP 0 d890_l0
private theorem d890_ok : checkDesubTree certSigmaS1Tbl st_597 A0 d890 = true := checkDesubTree_branchP_of rfl d890_l0_ok
private theorem st_597_ok : ∃ st mv, certSigmaS1Tbl.get 597 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_597) (mv := MD d890) rfl (checkSigmaMove_desub_of rfl d890_ok)

private def st_598 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d929_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d929_tl_ok : checkDesubChildren certSigmaS1Tbl st_598 A0 0 F 3 d929_tl = true := rfl
private def d930_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d930_tl_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 9 d930_tl = true := rfl
private def d931 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d931_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 8) d931 = true := rfl
private def d930_l8 : List DesubTree := d931 :: d930_tl
private theorem d930_l8_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 8 d930_l8 = true := checkDesubChildren_cons_of d931_ok d930_tl_ok
private def d932 : DesubTree := (DL 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 7) d932 = true := rfl
private def d930_l7 : List DesubTree := d932 :: d930_l8
private theorem d930_l7_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 7 d930_l7 = true := checkDesubChildren_cons_of d932_ok d930_l8_ok
private def d933 : DesubTree := (DL 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 6) d933 = true := rfl
private def d930_l6 : List DesubTree := d933 :: d930_l7
private theorem d930_l6_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 6 d930_l6 = true := checkDesubChildren_cons_of d933_ok d930_l7_ok
private def d934 : DesubTree := (DL 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 5) d934 = true := rfl
private def d930_l5 : List DesubTree := d934 :: d930_l6
private theorem d930_l5_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 5 d930_l5 = true := checkDesubChildren_cons_of d934_ok d930_l6_ok
private def d935 : DesubTree := (DL 0)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 4) d935 = true := rfl
private def d930_l4 : List DesubTree := d935 :: d930_l5
private theorem d930_l4_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 4 d930_l4 = true := checkDesubChildren_cons_of d935_ok d930_l5_ok
private def d936 : DesubTree := (DL 0)
private theorem d936_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 3) d936 = true := rfl
private def d930_l3 : List DesubTree := d936 :: d930_l4
private theorem d930_l3_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 3 d930_l3 = true := checkDesubChildren_cons_of d936_ok d930_l4_ok
private def d937 : DesubTree := (DL 0)
private theorem d937_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 2) d937 = true := rfl
private def d930_l2 : List DesubTree := d937 :: d930_l3
private theorem d930_l2_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 2 d930_l2 = true := checkDesubChildren_cons_of d937_ok d930_l3_ok
private def d938 : DesubTree := (DL 0)
private theorem d938_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 1) d938 = true := rfl
private def d930_l1 : List DesubTree := d938 :: d930_l2
private theorem d930_l1_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 1 d930_l1 = true := checkDesubChildren_cons_of d938_ok d930_l2_ok
private def d939 : DesubTree := (DL 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl st_598 ((A0.setP 0 2).setS 0 0) d939 = true := rfl
private def d930_l0 : List DesubTree := d939 :: d930_l1
private theorem d930_l0_ok : checkDesubChildren certSigmaS1Tbl st_598 (A0.setP 0 2) 0 T 0 d930_l0 = true := checkDesubChildren_cons_of d939_ok d930_l1_ok
private def d930 : DesubTree := BS 0 d930_l0
private theorem d930_ok : checkDesubTree certSigmaS1Tbl st_598 (A0.setP 0 2) d930 = true := checkDesubTree_branchS_of rfl d930_l0_ok
private def d929_l2 : List DesubTree := d930 :: d929_tl
private theorem d929_l2_ok : checkDesubChildren certSigmaS1Tbl st_598 A0 0 F 2 d929_l2 = true := checkDesubChildren_cons_of d930_ok d929_tl_ok
private def d940 : DesubTree := (DR 0)
private theorem d940_ok : checkDesubTree certSigmaS1Tbl st_598 (A0.setP 0 1) d940 = true := rfl
private def d929_l1 : List DesubTree := d940 :: d929_l2
private theorem d929_l1_ok : checkDesubChildren certSigmaS1Tbl st_598 A0 0 F 1 d929_l1 = true := checkDesubChildren_cons_of d940_ok d929_l2_ok
private def d941 : DesubTree := (DR 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl st_598 (A0.setP 0 0) d941 = true := rfl
private def d929_l0 : List DesubTree := d941 :: d929_l1
private theorem d929_l0_ok : checkDesubChildren certSigmaS1Tbl st_598 A0 0 F 0 d929_l0 = true := checkDesubChildren_cons_of d941_ok d929_l1_ok
private def d929 : DesubTree := BP 0 d929_l0
private theorem d929_ok : checkDesubTree certSigmaS1Tbl st_598 A0 d929 = true := checkDesubTree_branchP_of rfl d929_l0_ok
private theorem st_598_ok : ∃ st mv, certSigmaS1Tbl.get 598 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_598) (mv := MD d929) rfl (checkSigmaMove_desub_of rfl d929_ok)

private def st_599 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d942_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d942_tl_ok : checkDesubChildren certSigmaS1Tbl st_599 A0 0 F 0 d942_tl = true := rfl
private def d942 : DesubTree := BP 0 d942_tl
private theorem d942_ok : checkDesubTree certSigmaS1Tbl st_599 A0 d942 = true := checkDesubTree_branchP_of rfl d942_tl_ok
private theorem st_599_ok : ∃ st mv, certSigmaS1Tbl.get 599 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_599) (mv := MD d942) rfl (checkSigmaMove_desub_of rfl d942_ok)

private def st_600 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 0)
private def h945 : HereWit := (DF 0)
private theorem h945_ok : checkHereWit certSigmaS1Tbl st_600 0 [F] h945 = true := rfl
private def t946 : ShortTree := (PR 0 1)
private theorem t946_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F] t946 = true := rfl
private def h948 : HereWit := (HS (SW 696 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h948_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F] h948 = true := rfl
private def h950 : HereWit := (HS (SW 697 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h950_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,F] h950 = true := rfl
private def h952 : HereWit := (DF 0)
private theorem h952_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,F,T,F] h952 = true := rfl
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,F,T,F] t953 = true := rfl
private def h955 : HereWit := (DF 0)
private theorem h955_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,F,T,F] h955 = true := rfl
private def t956 : ShortTree := (PR 0 1)
private theorem t956_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,F,T,F] t956 = true := rfl
private def t957 : ShortTree := (SN (some (HS (SW 698 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 699 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 700 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 701 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 702 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (HS (SW 703 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF))) (PR 0 1)) PF)
private theorem t957_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,F,T,F] t957 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t957
private theorem t954_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,F,T,F] t954 = true := checkShortTree_node_of h955_ok t956_ok t957_ok
private def t951 : ShortTree := SN (some h952) t953 t954
private theorem t951_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,F] t951 = true := checkShortTree_node_of h952_ok t953_ok t954_ok
private def t958 : ShortTree := PF
private theorem t958_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,F] t958 = true := rfl
private def t949 : ShortTree := SN (some h950) t951 t958
private theorem t949_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F] t949 = true := checkShortTree_node_of h950_ok t951_ok t958_ok
private def h960 : HereWit := (HS (SW 704 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h960_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,T,F] h960 = true := rfl
private def h962 : HereWit := (HS (SW 705 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h962_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,T,F] h962 = true := rfl
private def h964 : HereWit := (DF 0)
private theorem h964_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,F,T,T,F] h964 = true := rfl
private def t965 : ShortTree := PF
private theorem t965_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,F,T,T,F] t965 = true := rfl
private def h967 : HereWit := (HS (SW 706 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h967_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,F,T,T,F] h967 = true := rfl
private def t968 : ShortTree := (SN (some (HS (SW 707 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 708 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 709 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) PF))) PF)
private theorem t968_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,F,T,T,F] t968 = true := rfl
private def t969 : ShortTree := (SN (some (HS (SW 710 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 711 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 712 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (HS (SW 713 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)) PF)
private theorem t969_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,F,T,T,F] t969 = true := rfl
private def t966 : ShortTree := SN (some h967) t968 t969
private theorem t966_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,F,T,T,F] t966 = true := checkShortTree_node_of h967_ok t968_ok t969_ok
private def t963 : ShortTree := SN (some h964) t965 t966
private theorem t963_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,T,F] t963 = true := checkShortTree_node_of h964_ok t965_ok t966_ok
private def h971 : HereWit := (HS (SW 714 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h971_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,T,T,F] h971 = true := rfl
private def h973 : HereWit := (HS (SW 715 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h973_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,F,T,T,F] h973 = true := rfl
private def t974 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 716 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 717 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 718 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) (SN (some (HS (SW 719 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 720 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 721 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF)))
private theorem t974_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,F,T,T,F] t974 = true := rfl
private def t975 : ShortTree := PF
private theorem t975_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,F,T,T,F] t975 = true := rfl
private def t972 : ShortTree := SN (some h973) t974 t975
private theorem t972_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,T,T,F] t972 = true := checkShortTree_node_of h973_ok t974_ok t975_ok
private def t976 : ShortTree := PF
private theorem t976_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,T,T,F] t976 = true := rfl
private def t970 : ShortTree := SN (some h971) t972 t976
private theorem t970_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,T,F] t970 = true := checkShortTree_node_of h971_ok t972_ok t976_ok
private def t961 : ShortTree := SN (some h962) t963 t970
private theorem t961_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,T,F] t961 = true := checkShortTree_node_of h962_ok t963_ok t970_ok
private def t977 : ShortTree := PF
private theorem t977_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,T,F] t977 = true := rfl
private def t959 : ShortTree := SN (some h960) t961 t977
private theorem t959_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F] t959 = true := checkShortTree_node_of h960_ok t961_ok t977_ok
private def t947 : ShortTree := SN (some h948) t949 t959
private theorem t947_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F] t947 = true := checkShortTree_node_of h948_ok t949_ok t959_ok
private def t944 : ShortTree := SN (some h945) t946 t947
private theorem t944_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F] t944 = true := checkShortTree_node_of h945_ok t946_ok t947_ok
private def h979 : HereWit := (HS (SW 722 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h979_ok : checkHereWit certSigmaS1Tbl st_600 0 [T] h979 = true := rfl
private def h981 : HereWit := (HS (SW 723 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h981_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T] h981 = true := rfl
private def h983 : HereWit := (DF 0)
private theorem h983_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,F,T] h983 = true := rfl
private def t984 : ShortTree := PF
private theorem t984_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,F,T] t984 = true := rfl
private def h986 : HereWit := (HS (SW 724 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h986_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,F,T] h986 = true := rfl
private def t987 : ShortTree := (SN (some (HS (SW 725 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 726 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 727 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 728 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 729 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 730 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF))) PF)
private theorem t987_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,F,T] t987 = true := rfl
private def h989 : HereWit := (HS (SW 731 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h989_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,T,F,F,T] h989 = true := rfl
private def h991 : HereWit := (HS (SW 732 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h991_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,T,F,F,T] h991 = true := rfl
private def t992 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 733 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 734 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 735 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) (SN (some (HS (SW 736 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 737 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 738 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF)))
private theorem t992_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,T,F,F,T] t992 = true := rfl
private def t993 : ShortTree := (SN (some (HS (SW 739 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 740 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 741 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 742 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)
private theorem t993_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,T,F,F,T] t993 = true := rfl
private def t990 : ShortTree := SN (some h991) t992 t993
private theorem t990_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,T,F,F,T] t990 = true := checkShortTree_node_of h991_ok t992_ok t993_ok
private def t994 : ShortTree := PF
private theorem t994_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,T,F,F,T] t994 = true := rfl
private def t988 : ShortTree := SN (some h989) t990 t994
private theorem t988_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,F,T] t988 = true := checkShortTree_node_of h989_ok t990_ok t994_ok
private def t985 : ShortTree := SN (some h986) t987 t988
private theorem t985_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,F,T] t985 = true := checkShortTree_node_of h986_ok t987_ok t988_ok
private def t982 : ShortTree := SN (some h983) t984 t985
private theorem t982_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T] t982 = true := checkShortTree_node_of h983_ok t984_ok t985_ok
private def t995 : ShortTree := (PR 0 1)
private theorem t995_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T] t995 = true := rfl
private def t980 : ShortTree := SN (some h981) t982 t995
private theorem t980_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T] t980 = true := checkShortTree_node_of h981_ok t982_ok t995_ok
private def h997 : HereWit := (HS (SW 743 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h997_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,T] h997 = true := rfl
private def h999 : HereWit := (HS (SW 744 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h999_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,T] h999 = true := rfl
private def h1001 : HereWit := (DF 0)
private theorem h1001_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,F,T,T] h1001 = true := rfl
private def t1002 : ShortTree := PF
private theorem t1002_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,F,T,T] t1002 = true := rfl
private def h1004 : HereWit := (HS (SW 745 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1004_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,F,T,T] h1004 = true := rfl
private def t1005 : ShortTree := (SN (some (HS (SW 746 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 747 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 748 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t1005_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,F,T,T] t1005 = true := rfl
private def t1006 : ShortTree := (SN (some (HS (SW 749 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 750 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 751 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 752 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 753 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 754 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF)) PF)
private theorem t1006_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,F,T,T] t1006 = true := rfl
private def t1003 : ShortTree := SN (some h1004) t1005 t1006
private theorem t1003_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,F,T,T] t1003 = true := checkShortTree_node_of h1004_ok t1005_ok t1006_ok
private def t1000 : ShortTree := SN (some h1001) t1002 t1003
private theorem t1000_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,T] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1003_ok
private def h1008 : HereWit := (HS (SW 755 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1008_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,T,T] h1008 = true := rfl
private def h1010 : HereWit := (HS (SW 756 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1010_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,T,F,T,T] h1010 = true := rfl
private def h1012 : HereWit := (DF 0)
private theorem h1012_ok : checkHereWit certSigmaS1Tbl st_600 0 [F,F,T,F,T,T] h1012 = true := rfl
private def t1013 : ShortTree := PF
private theorem t1013_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,F,T,F,T,T] t1013 = true := rfl
private def h1015 : HereWit := (HS (SW 757 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1015_ok : checkHereWit certSigmaS1Tbl st_600 0 [T,F,F,T,F,T,T] h1015 = true := rfl
private def t1016 : ShortTree := (SN (some (HS (SW 758 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 759 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 760 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF))) PF)
private theorem t1016_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,F,T,F,T,T] t1016 = true := rfl
private def t1017 : ShortTree := (SN (some (HS (SW 761 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 762 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 763 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) PF)) PF)
private theorem t1017_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,F,T,F,T,T] t1017 = true := rfl
private def t1014 : ShortTree := SN (some h1015) t1016 t1017
private theorem t1014_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,F,T,F,T,T] t1014 = true := checkShortTree_node_of h1015_ok t1016_ok t1017_ok
private def t1011 : ShortTree := SN (some h1012) t1013 t1014
private theorem t1011_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,F,T,F,T,T] t1011 = true := checkShortTree_node_of h1012_ok t1013_ok t1014_ok
private def t1018 : ShortTree := PF
private theorem t1018_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,F,T,T] t1018 = true := rfl
private def t1009 : ShortTree := SN (some h1010) t1011 t1018
private theorem t1009_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,F,T,T] t1009 = true := checkShortTree_node_of h1010_ok t1011_ok t1018_ok
private def t1019 : ShortTree := PF
private theorem t1019_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,F,T,T] t1019 = true := rfl
private def t1007 : ShortTree := SN (some h1008) t1009 t1019
private theorem t1007_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,F,T,T] t1007 = true := checkShortTree_node_of h1008_ok t1009_ok t1019_ok
private def t998 : ShortTree := SN (some h999) t1000 t1007
private theorem t998_ok : checkShortTree certSigmaS1Tbl st_600 0 F [F,T,T] t998 = true := checkShortTree_node_of h999_ok t1000_ok t1007_ok
private def t1020 : ShortTree := PF
private theorem t1020_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T,T] t1020 = true := rfl
private def t996 : ShortTree := SN (some h997) t998 t1020
private theorem t996_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T,T] t996 = true := checkShortTree_node_of h997_ok t998_ok t1020_ok
private def t978 : ShortTree := SN (some h979) t980 t996
private theorem t978_ok : checkShortTree certSigmaS1Tbl st_600 0 F [T] t978 = true := checkShortTree_node_of h979_ok t980_ok t996_ok
private def t943 : ShortTree := SN none t944 t978
private theorem t943_ok : checkShortTree certSigmaS1Tbl st_600 0 F [] t943 = true := checkShortTree_node_of rfl t944_ok t978_ok
private theorem st_600_ok : ∃ st mv, certSigmaS1Tbl.get 600 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_600) (mv := MF 0 F (LS (SW 695 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t943) rfl (checkSigmaMove_freeze_of rfl rfl t943_ok)

private def st_601 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 0)
private def t1022 : ShortTree := (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 765 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 766 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 767 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 2)) (PR 2 1) (PR 0 1)) PF))) PF) (PR 2 1)))
private theorem t1022_ok : checkShortTree certSigmaS1Tbl st_601 0 F [F] t1022 = true := rfl
private def h1024 : HereWit := (HS (SW 768 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h1024_ok : checkHereWit certSigmaS1Tbl st_601 0 [T] h1024 = true := rfl
private def h1026 : HereWit := (HS (SW 769 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h1026_ok : checkHereWit certSigmaS1Tbl st_601 0 [F,T] h1026 = true := rfl
private def h1028 : HereWit := (DF 0)
private theorem h1028_ok : checkHereWit certSigmaS1Tbl st_601 0 [F,F,T] h1028 = true := rfl
private def t1029 : ShortTree := PF
private theorem t1029_ok : checkShortTree certSigmaS1Tbl st_601 0 F [F,F,F,T] t1029 = true := rfl
private def h1031 : HereWit := (HS (SW 770 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h1031_ok : checkHereWit certSigmaS1Tbl st_601 0 [T,F,F,T] h1031 = true := rfl
private def t1032 : ShortTree := (SN (some (HS (SW 771 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 772 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 773 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SL (HS (SW 774 1 2 3 0 [0,3,4,5,1,2,7,8,6]))))) PF) PF))) PF)
private theorem t1032_ok : checkShortTree certSigmaS1Tbl st_601 0 F [F,T,F,F,T] t1032 = true := rfl
private def t1033 : ShortTree := (SN (some (HS (SW 775 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 2)) (PR 2 1) (SN (some (HS (SW 776 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 777 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 778 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 779 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t1033_ok : checkShortTree certSigmaS1Tbl st_601 0 F [T,T,F,F,T] t1033 = true := rfl
private def t1030 : ShortTree := SN (some h1031) t1032 t1033
private theorem t1030_ok : checkShortTree certSigmaS1Tbl st_601 0 F [T,F,F,T] t1030 = true := checkShortTree_node_of h1031_ok t1032_ok t1033_ok
private def t1027 : ShortTree := SN (some h1028) t1029 t1030
private theorem t1027_ok : checkShortTree certSigmaS1Tbl st_601 0 F [F,F,T] t1027 = true := checkShortTree_node_of h1028_ok t1029_ok t1030_ok
private def t1034 : ShortTree := (PR 0 1)
private theorem t1034_ok : checkShortTree certSigmaS1Tbl st_601 0 F [T,F,T] t1034 = true := rfl
private def t1025 : ShortTree := SN (some h1026) t1027 t1034
private theorem t1025_ok : checkShortTree certSigmaS1Tbl st_601 0 F [F,T] t1025 = true := checkShortTree_node_of h1026_ok t1027_ok t1034_ok
private def t1035 : ShortTree := (PR 2 1)
private theorem t1035_ok : checkShortTree certSigmaS1Tbl st_601 0 F [T,T] t1035 = true := rfl
private def t1023 : ShortTree := SN (some h1024) t1025 t1035
private theorem t1023_ok : checkShortTree certSigmaS1Tbl st_601 0 F [T] t1023 = true := checkShortTree_node_of h1024_ok t1025_ok t1035_ok
private def t1021 : ShortTree := SN none t1022 t1023
private theorem t1021_ok : checkShortTree certSigmaS1Tbl st_601 0 F [] t1021 = true := checkShortTree_node_of rfl t1022_ok t1023_ok
private theorem st_601_ok : ∃ st mv, certSigmaS1Tbl.get 601 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_601) (mv := MF 0 F (LS (SW 764 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t1021) rfl (checkSigmaMove_freeze_of rfl rfl t1021_ok)

private def st_602 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t1037 : ShortTree := (SN (some (HS (SW 781 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PR 1 2) (SN (some (DF 5)) (SN (some (DF 1)) (SN (some (HS (SW 782 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (HS (SW 783 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 5 1) (PR 1 2)) PF))) PF) (PR 5 1)))
private theorem t1037_ok : checkShortTree certSigmaS1Tbl st_602 2 F [F] t1037 = true := rfl
private def h1039 : HereWit := (DF 5)
private theorem h1039_ok : checkHereWit certSigmaS1Tbl st_602 2 [T] h1039 = true := rfl
private def h1041 : HereWit := (DF 1)
private theorem h1041_ok : checkHereWit certSigmaS1Tbl st_602 2 [F,T] h1041 = true := rfl
private def h1043 : HereWit := (HS (SW 784 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h1043_ok : checkHereWit certSigmaS1Tbl st_602 2 [F,F,T] h1043 = true := rfl
private def t1044 : ShortTree := PF
private theorem t1044_ok : checkShortTree certSigmaS1Tbl st_602 2 F [F,F,F,T] t1044 = true := rfl
private def h1046 : HereWit := (HS (SW 785 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h1046_ok : checkHereWit certSigmaS1Tbl st_602 2 [T,F,F,T] h1046 = true := rfl
private def t1047 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 786 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (HS (SW 787 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 788 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (HS (SW 789 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PR 5 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t1047_ok : checkShortTree certSigmaS1Tbl st_602 2 F [F,T,F,F,T] t1047 = true := rfl
private def t1048 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 790 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PR 5 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 791 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 792 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t1048_ok : checkShortTree certSigmaS1Tbl st_602 2 F [T,T,F,F,T] t1048 = true := rfl
private def t1045 : ShortTree := SN (some h1046) t1047 t1048
private theorem t1045_ok : checkShortTree certSigmaS1Tbl st_602 2 F [T,F,F,T] t1045 = true := checkShortTree_node_of h1046_ok t1047_ok t1048_ok
private def t1042 : ShortTree := SN (some h1043) t1044 t1045
private theorem t1042_ok : checkShortTree certSigmaS1Tbl st_602 2 F [F,F,T] t1042 = true := checkShortTree_node_of h1043_ok t1044_ok t1045_ok
private def t1049 : ShortTree := (PR 1 2)
private theorem t1049_ok : checkShortTree certSigmaS1Tbl st_602 2 F [T,F,T] t1049 = true := rfl
private def t1040 : ShortTree := SN (some h1041) t1042 t1049
private theorem t1040_ok : checkShortTree certSigmaS1Tbl st_602 2 F [F,T] t1040 = true := checkShortTree_node_of h1041_ok t1042_ok t1049_ok
private def t1050 : ShortTree := (PR 5 1)
private theorem t1050_ok : checkShortTree certSigmaS1Tbl st_602 2 F [T,T] t1050 = true := rfl
private def t1038 : ShortTree := SN (some h1039) t1040 t1050
private theorem t1038_ok : checkShortTree certSigmaS1Tbl st_602 2 F [T] t1038 = true := checkShortTree_node_of h1039_ok t1040_ok t1050_ok
private def t1036 : ShortTree := SN none t1037 t1038
private theorem t1036_ok : checkShortTree certSigmaS1Tbl st_602 2 F [] t1036 = true := checkShortTree_node_of rfl t1037_ok t1038_ok
private theorem st_602_ok : ∃ st mv, certSigmaS1Tbl.get 602 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_602) (mv := MF 2 F (LS (SW 780 2 0 1 3 [3,4,5,1,0,2,8,6,7])) t1036) rfl (checkSigmaMove_freeze_of rfl rfl t1036_ok)

private def st_603 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 0)
private def t1052 : ShortTree := (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 794 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 795 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 796 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 2)) (PR 2 1) (PR 0 1)) PF))) PF) (PR 2 1)))
private theorem t1052_ok : checkShortTree certSigmaS1Tbl st_603 0 F [F] t1052 = true := rfl
private def h1054 : HereWit := (HS (SW 797 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1054_ok : checkHereWit certSigmaS1Tbl st_603 0 [T] h1054 = true := rfl
private def h1056 : HereWit := (HS (SW 798 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1056_ok : checkHereWit certSigmaS1Tbl st_603 0 [F,T] h1056 = true := rfl
private def h1058 : HereWit := (DF 0)
private theorem h1058_ok : checkHereWit certSigmaS1Tbl st_603 0 [F,F,T] h1058 = true := rfl
private def t1059 : ShortTree := PF
private theorem t1059_ok : checkShortTree certSigmaS1Tbl st_603 0 F [F,F,F,T] t1059 = true := rfl
private def h1061 : HereWit := (HS (SW 799 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1061_ok : checkHereWit certSigmaS1Tbl st_603 0 [T,F,F,T] h1061 = true := rfl
private def t1062 : ShortTree := (SN (some (HS (SW 800 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 801 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 802 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SL (HS (SW 803 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF))) PF)
private theorem t1062_ok : checkShortTree certSigmaS1Tbl st_603 0 F [F,T,F,F,T] t1062 = true := rfl
private def t1063 : ShortTree := (SN (some (HS (SW 804 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 2)) (PR 2 1) (SN (some (HS (SW 805 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 806 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 807 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 808 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t1063_ok : checkShortTree certSigmaS1Tbl st_603 0 F [T,T,F,F,T] t1063 = true := rfl
private def t1060 : ShortTree := SN (some h1061) t1062 t1063
private theorem t1060_ok : checkShortTree certSigmaS1Tbl st_603 0 F [T,F,F,T] t1060 = true := checkShortTree_node_of h1061_ok t1062_ok t1063_ok
private def t1057 : ShortTree := SN (some h1058) t1059 t1060
private theorem t1057_ok : checkShortTree certSigmaS1Tbl st_603 0 F [F,F,T] t1057 = true := checkShortTree_node_of h1058_ok t1059_ok t1060_ok
private def t1064 : ShortTree := (PR 0 1)
private theorem t1064_ok : checkShortTree certSigmaS1Tbl st_603 0 F [T,F,T] t1064 = true := rfl
private def t1055 : ShortTree := SN (some h1056) t1057 t1064
private theorem t1055_ok : checkShortTree certSigmaS1Tbl st_603 0 F [F,T] t1055 = true := checkShortTree_node_of h1056_ok t1057_ok t1064_ok
private def t1065 : ShortTree := (PR 2 1)
private theorem t1065_ok : checkShortTree certSigmaS1Tbl st_603 0 F [T,T] t1065 = true := rfl
private def t1053 : ShortTree := SN (some h1054) t1055 t1065
private theorem t1053_ok : checkShortTree certSigmaS1Tbl st_603 0 F [T] t1053 = true := checkShortTree_node_of h1054_ok t1055_ok t1065_ok
private def t1051 : ShortTree := SN none t1052 t1053
private theorem t1051_ok : checkShortTree certSigmaS1Tbl st_603 0 F [] t1051 = true := checkShortTree_node_of rfl t1052_ok t1053_ok
private theorem st_603_ok : ∃ st mv, certSigmaS1Tbl.get 603 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_603) (mv := MF 0 F (LS (SW 793 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t1051) rfl (checkSigmaMove_freeze_of rfl rfl t1051_ok)

private def st_604 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 0)
private def t1067 : ShortTree := (SN (some (HS (SW 810 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PR 1 2) (SN (some (DF 8)) (SN (some (DF 1)) (SN (some (HS (SW 811 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 812 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 8 1) (PR 1 2)) PF))) PF) (PR 8 1)))
private theorem t1067_ok : checkShortTree certSigmaS1Tbl st_604 2 F [F] t1067 = true := rfl
private def h1069 : HereWit := (DF 8)
private theorem h1069_ok : checkHereWit certSigmaS1Tbl st_604 2 [T] h1069 = true := rfl
private def h1071 : HereWit := (DF 1)
private theorem h1071_ok : checkHereWit certSigmaS1Tbl st_604 2 [F,T] h1071 = true := rfl
private def h1073 : HereWit := (HS (SW 813 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h1073_ok : checkHereWit certSigmaS1Tbl st_604 2 [F,F,T] h1073 = true := rfl
private def t1074 : ShortTree := PF
private theorem t1074_ok : checkShortTree certSigmaS1Tbl st_604 2 F [F,F,F,T] t1074 = true := rfl
private def h1076 : HereWit := (HS (SW 814 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h1076_ok : checkHereWit certSigmaS1Tbl st_604 2 [T,F,F,T] h1076 = true := rfl
private def t1077 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 815 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 816 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 817 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 818 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PR 8 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t1077_ok : checkShortTree certSigmaS1Tbl st_604 2 F [F,T,F,F,T] t1077 = true := rfl
private def t1078 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 819 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PR 8 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 820 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 821 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t1078_ok : checkShortTree certSigmaS1Tbl st_604 2 F [T,T,F,F,T] t1078 = true := rfl
private def t1075 : ShortTree := SN (some h1076) t1077 t1078
private theorem t1075_ok : checkShortTree certSigmaS1Tbl st_604 2 F [T,F,F,T] t1075 = true := checkShortTree_node_of h1076_ok t1077_ok t1078_ok
private def t1072 : ShortTree := SN (some h1073) t1074 t1075
private theorem t1072_ok : checkShortTree certSigmaS1Tbl st_604 2 F [F,F,T] t1072 = true := checkShortTree_node_of h1073_ok t1074_ok t1075_ok
private def t1079 : ShortTree := (PR 1 2)
private theorem t1079_ok : checkShortTree certSigmaS1Tbl st_604 2 F [T,F,T] t1079 = true := rfl
private def t1070 : ShortTree := SN (some h1071) t1072 t1079
private theorem t1070_ok : checkShortTree certSigmaS1Tbl st_604 2 F [F,T] t1070 = true := checkShortTree_node_of h1071_ok t1072_ok t1079_ok
private def t1080 : ShortTree := (PR 8 1)
private theorem t1080_ok : checkShortTree certSigmaS1Tbl st_604 2 F [T,T] t1080 = true := rfl
private def t1068 : ShortTree := SN (some h1069) t1070 t1080
private theorem t1068_ok : checkShortTree certSigmaS1Tbl st_604 2 F [T] t1068 = true := checkShortTree_node_of h1069_ok t1070_ok t1080_ok
private def t1066 : ShortTree := SN none t1067 t1068
private theorem t1066_ok : checkShortTree certSigmaS1Tbl st_604 2 F [] t1066 = true := checkShortTree_node_of rfl t1067_ok t1068_ok
private theorem st_604_ok : ∃ st mv, certSigmaS1Tbl.get 604 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_604) (mv := MF 2 F (LS (SW 809 2 0 1 3 [6,7,8,1,0,2,4,3,5])) t1066) rfl (checkSigmaMove_freeze_of rfl rfl t1066_ok)

private def st_605 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 0)
private def t1082 : ShortTree := (SN (some (HS (SW 823 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (HS (SW 824 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 825 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t1082_ok : checkShortTree certSigmaS1Tbl st_605 0 F [F] t1082 = true := rfl
private def h1084 : HereWit := (DF 1)
private theorem h1084_ok : checkHereWit certSigmaS1Tbl st_605 0 [T] h1084 = true := rfl
private def h1086 : HereWit := (DF 0)
private theorem h1086_ok : checkHereWit certSigmaS1Tbl st_605 0 [F,T] h1086 = true := rfl
private def h1088 : HereWit := (HS (SW 826 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1088_ok : checkHereWit certSigmaS1Tbl st_605 0 [F,F,T] h1088 = true := rfl
private def t1089 : ShortTree := PF
private theorem t1089_ok : checkShortTree certSigmaS1Tbl st_605 0 F [F,F,F,T] t1089 = true := rfl
private def h1091 : HereWit := (HS (SW 827 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h1091_ok : checkHereWit certSigmaS1Tbl st_605 0 [T,F,F,T] h1091 = true := rfl
private def t1092 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 828 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 829 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 830 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 831 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t1092_ok : checkShortTree certSigmaS1Tbl st_605 0 F [F,T,F,F,T] t1092 = true := rfl
private def t1093 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 832 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 833 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 834 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) (PR 0 1))) PF) PF)) PF)
private theorem t1093_ok : checkShortTree certSigmaS1Tbl st_605 0 F [T,T,F,F,T] t1093 = true := rfl
private def t1090 : ShortTree := SN (some h1091) t1092 t1093
private theorem t1090_ok : checkShortTree certSigmaS1Tbl st_605 0 F [T,F,F,T] t1090 = true := checkShortTree_node_of h1091_ok t1092_ok t1093_ok
private def t1087 : ShortTree := SN (some h1088) t1089 t1090
private theorem t1087_ok : checkShortTree certSigmaS1Tbl st_605 0 F [F,F,T] t1087 = true := checkShortTree_node_of h1088_ok t1089_ok t1090_ok
private def t1094 : ShortTree := (PR 0 1)
private theorem t1094_ok : checkShortTree certSigmaS1Tbl st_605 0 F [T,F,T] t1094 = true := rfl
private def t1085 : ShortTree := SN (some h1086) t1087 t1094
private theorem t1085_ok : checkShortTree certSigmaS1Tbl st_605 0 F [F,T] t1085 = true := checkShortTree_node_of h1086_ok t1087_ok t1094_ok
private def t1095 : ShortTree := (PR 1 1)
private theorem t1095_ok : checkShortTree certSigmaS1Tbl st_605 0 F [T,T] t1095 = true := rfl
private def t1083 : ShortTree := SN (some h1084) t1085 t1095
private theorem t1083_ok : checkShortTree certSigmaS1Tbl st_605 0 F [T] t1083 = true := checkShortTree_node_of h1084_ok t1085_ok t1095_ok
private def t1081 : ShortTree := SN none t1082 t1083
private theorem t1081_ok : checkShortTree certSigmaS1Tbl st_605 0 F [] t1081 = true := checkShortTree_node_of rfl t1082_ok t1083_ok
private theorem st_605_ok : ∃ st mv, certSigmaS1Tbl.get 605 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_605) (mv := MF 0 F (LS (SW 822 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t1081) rfl (checkSigmaMove_freeze_of rfl rfl t1081_ok)

theorem sigmaS1P7_ok :
    ∀ i, 544 ≤ i → i < 606 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 575
  · 
    by_cases h1 : i < 559
    · 
      by_cases h2 : i < 551
      · 
        by_cases h3 : i < 547
        · 
          by_cases h4 : i < 545
          · exact (by omega : 544 = i) ▸ st_544_ok
          · 
            by_cases h5 : i < 546
            · exact (by omega : 545 = i) ▸ st_545_ok
            · exact (by omega : 546 = i) ▸ st_546_ok
        · 
          by_cases h6 : i < 549
          · 
            by_cases h7 : i < 548
            · exact (by omega : 547 = i) ▸ st_547_ok
            · exact (by omega : 548 = i) ▸ st_548_ok
          · 
            by_cases h8 : i < 550
            · exact (by omega : 549 = i) ▸ st_549_ok
            · exact (by omega : 550 = i) ▸ st_550_ok
      · 
        by_cases h9 : i < 555
        · 
          by_cases h10 : i < 553
          · 
            by_cases h11 : i < 552
            · exact (by omega : 551 = i) ▸ st_551_ok
            · exact (by omega : 552 = i) ▸ st_552_ok
          · 
            by_cases h12 : i < 554
            · exact (by omega : 553 = i) ▸ st_553_ok
            · exact (by omega : 554 = i) ▸ st_554_ok
        · 
          by_cases h13 : i < 557
          · 
            by_cases h14 : i < 556
            · exact (by omega : 555 = i) ▸ st_555_ok
            · exact (by omega : 556 = i) ▸ st_556_ok
          · 
            by_cases h15 : i < 558
            · exact (by omega : 557 = i) ▸ st_557_ok
            · exact (by omega : 558 = i) ▸ st_558_ok
    · 
      by_cases h16 : i < 567
      · 
        by_cases h17 : i < 563
        · 
          by_cases h18 : i < 561
          · 
            by_cases h19 : i < 560
            · exact (by omega : 559 = i) ▸ st_559_ok
            · exact (by omega : 560 = i) ▸ st_560_ok
          · 
            by_cases h20 : i < 562
            · exact (by omega : 561 = i) ▸ st_561_ok
            · exact (by omega : 562 = i) ▸ st_562_ok
        · 
          by_cases h21 : i < 565
          · 
            by_cases h22 : i < 564
            · exact (by omega : 563 = i) ▸ st_563_ok
            · exact (by omega : 564 = i) ▸ st_564_ok
          · 
            by_cases h23 : i < 566
            · exact (by omega : 565 = i) ▸ st_565_ok
            · exact (by omega : 566 = i) ▸ st_566_ok
      · 
        by_cases h24 : i < 571
        · 
          by_cases h25 : i < 569
          · 
            by_cases h26 : i < 568
            · exact (by omega : 567 = i) ▸ st_567_ok
            · exact (by omega : 568 = i) ▸ st_568_ok
          · 
            by_cases h27 : i < 570
            · exact (by omega : 569 = i) ▸ st_569_ok
            · exact (by omega : 570 = i) ▸ st_570_ok
        · 
          by_cases h28 : i < 573
          · 
            by_cases h29 : i < 572
            · exact (by omega : 571 = i) ▸ st_571_ok
            · exact (by omega : 572 = i) ▸ st_572_ok
          · 
            by_cases h30 : i < 574
            · exact (by omega : 573 = i) ▸ st_573_ok
            · exact (by omega : 574 = i) ▸ st_574_ok
  · 
    by_cases h31 : i < 590
    · 
      by_cases h32 : i < 582
      · 
        by_cases h33 : i < 578
        · 
          by_cases h34 : i < 576
          · exact (by omega : 575 = i) ▸ st_575_ok
          · 
            by_cases h35 : i < 577
            · exact (by omega : 576 = i) ▸ st_576_ok
            · exact (by omega : 577 = i) ▸ st_577_ok
        · 
          by_cases h36 : i < 580
          · 
            by_cases h37 : i < 579
            · exact (by omega : 578 = i) ▸ st_578_ok
            · exact (by omega : 579 = i) ▸ st_579_ok
          · 
            by_cases h38 : i < 581
            · exact (by omega : 580 = i) ▸ st_580_ok
            · exact (by omega : 581 = i) ▸ st_581_ok
      · 
        by_cases h39 : i < 586
        · 
          by_cases h40 : i < 584
          · 
            by_cases h41 : i < 583
            · exact (by omega : 582 = i) ▸ st_582_ok
            · exact (by omega : 583 = i) ▸ st_583_ok
          · 
            by_cases h42 : i < 585
            · exact (by omega : 584 = i) ▸ st_584_ok
            · exact (by omega : 585 = i) ▸ st_585_ok
        · 
          by_cases h43 : i < 588
          · 
            by_cases h44 : i < 587
            · exact (by omega : 586 = i) ▸ st_586_ok
            · exact (by omega : 587 = i) ▸ st_587_ok
          · 
            by_cases h45 : i < 589
            · exact (by omega : 588 = i) ▸ st_588_ok
            · exact (by omega : 589 = i) ▸ st_589_ok
    · 
      by_cases h46 : i < 598
      · 
        by_cases h47 : i < 594
        · 
          by_cases h48 : i < 592
          · 
            by_cases h49 : i < 591
            · exact (by omega : 590 = i) ▸ st_590_ok
            · exact (by omega : 591 = i) ▸ st_591_ok
          · 
            by_cases h50 : i < 593
            · exact (by omega : 592 = i) ▸ st_592_ok
            · exact (by omega : 593 = i) ▸ st_593_ok
        · 
          by_cases h51 : i < 596
          · 
            by_cases h52 : i < 595
            · exact (by omega : 594 = i) ▸ st_594_ok
            · exact (by omega : 595 = i) ▸ st_595_ok
          · 
            by_cases h53 : i < 597
            · exact (by omega : 596 = i) ▸ st_596_ok
            · exact (by omega : 597 = i) ▸ st_597_ok
      · 
        by_cases h54 : i < 602
        · 
          by_cases h55 : i < 600
          · 
            by_cases h56 : i < 599
            · exact (by omega : 598 = i) ▸ st_598_ok
            · exact (by omega : 599 = i) ▸ st_599_ok
          · 
            by_cases h57 : i < 601
            · exact (by omega : 600 = i) ▸ st_600_ok
            · exact (by omega : 601 = i) ▸ st_601_ok
        · 
          by_cases h58 : i < 604
          · 
            by_cases h59 : i < 603
            · exact (by omega : 602 = i) ▸ st_602_ok
            · exact (by omega : 603 = i) ▸ st_603_ok
          · 
            by_cases h60 : i < 605
            · exact (by omega : 604 = i) ▸ st_604_ok
            · exact (by omega : 605 = i) ▸ st_605_ok

end SigmaS1P7

end XYXAvoid
