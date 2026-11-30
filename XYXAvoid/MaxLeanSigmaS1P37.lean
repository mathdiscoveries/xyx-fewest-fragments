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
# Pure-Kernel `W_sigma` Verification Part 37 for `S1` (states 2591..2679)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P37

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

private def st_2591 : SState := (SS [(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d0_tl : List DesubTree := []
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 9 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 8) 1 T 1 d1_tl = true := rfl
private def d2_tl : List DesubTree := []
private theorem d2_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 9 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 1 d3_tl = true := rfl
private def d4 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2714 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2715 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d4_ok : checkDesubTree certSigmaS1Tbl st_2591 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) d4 = true := rfl
private def d3_l0 : List DesubTree := d4 :: d3_tl
private theorem d3_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 0 d3_l0 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d3 : DesubTree := BS 0 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 8) d3 = true := checkDesubTree_branchS_of rfl d3_l0_ok
private def d2_l8 : List DesubTree := d3 :: d2_tl
private theorem d2_l8_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 8 d2_l8 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d5 : DesubTree := (DG 5 1)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 7) d5 = true := rfl
private def d2_l7 : List DesubTree := d5 :: d2_l8
private theorem d2_l7_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 7 d2_l7 = true := checkDesubChildren_cons_of d5_ok d2_l8_ok
private def d6 : DesubTree := (DG 5 1)
private theorem d6_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 6) d6 = true := rfl
private def d2_l6 : List DesubTree := d6 :: d2_l7
private theorem d2_l6_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 6 d2_l6 = true := checkDesubChildren_cons_of d6_ok d2_l7_ok
private def d7_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d7_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 1 d7_tl = true := rfl
private def d8 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2713 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2714 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d8_ok : checkDesubTree certSigmaS1Tbl st_2591 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) d8 = true := rfl
private def d7_l0 : List DesubTree := d8 :: d7_tl
private theorem d7_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 0 d7_l0 = true := checkDesubChildren_cons_of d8_ok d7_tl_ok
private def d7 : DesubTree := BS 0 d7_l0
private theorem d7_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 5) d7 = true := checkDesubTree_branchS_of rfl d7_l0_ok
private def d2_l5 : List DesubTree := d7 :: d2_l6
private theorem d2_l5_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 5 d2_l5 = true := checkDesubChildren_cons_of d7_ok d2_l6_ok
private def d9 : DesubTree := (DG 5 1)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 4) d9 = true := rfl
private def d2_l4 : List DesubTree := d9 :: d2_l5
private theorem d2_l4_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 4 d2_l4 = true := checkDesubChildren_cons_of d9_ok d2_l5_ok
private def d10 : DesubTree := (DG 5 1)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 3) d10 = true := rfl
private def d2_l3 : List DesubTree := d10 :: d2_l4
private theorem d2_l3_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 3 d2_l3 = true := checkDesubChildren_cons_of d10_ok d2_l4_ok
private def d11 : DesubTree := (DG 5 1)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 2) d11 = true := rfl
private def d2_l2 : List DesubTree := d11 :: d2_l3
private theorem d2_l2_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 2 d2_l2 = true := checkDesubChildren_cons_of d11_ok d2_l3_ok
private def d12 : DesubTree := (DG 5 1)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 1) d12 = true := rfl
private def d2_l1 : List DesubTree := d12 :: d2_l2
private theorem d2_l1_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 1 d2_l1 = true := checkDesubChildren_cons_of d12_ok d2_l2_ok
private def d13 : DesubTree := (DG 5 1)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 8).setS 1 0).setP 2 0) d13 = true := rfl
private def d2_l0 : List DesubTree := d13 :: d2_l1
private theorem d2_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) 2 F 0 d2_l0 = true := checkDesubChildren_cons_of d13_ok d2_l1_ok
private def d2 : DesubTree := BP 2 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 8).setS 1 0) d2 = true := checkDesubTree_branchP_of rfl d2_l0_ok
private def d1_l0 : List DesubTree := d2 :: d1_tl
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 8) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 8) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l8 : List DesubTree := d1 :: d0_tl
private theorem d0_l8_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 8 d0_l8 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d14 : DesubTree := (DR 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 7) d14 = true := rfl
private def d0_l7 : List DesubTree := d14 :: d0_l8
private theorem d0_l7_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 7 d0_l7 = true := checkDesubChildren_cons_of d14_ok d0_l8_ok
private def d15 : DesubTree := (DR 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 6) d15 = true := rfl
private def d0_l6 : List DesubTree := d15 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d15_ok d0_l7_ok
private def d16_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 5) 1 T 1 d16_tl = true := rfl
private def d17_tl : List DesubTree := []
private theorem d17_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 9 d17_tl = true := rfl
private def d18_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 1 d18_tl = true := rfl
private def d19 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2713 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2714 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d19_ok : checkDesubTree certSigmaS1Tbl st_2591 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) d19 = true := rfl
private def d18_l0 : List DesubTree := d19 :: d18_tl
private theorem d18_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 0 d18_l0 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d18 : DesubTree := BS 0 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 8) d18 = true := checkDesubTree_branchS_of rfl d18_l0_ok
private def d17_l8 : List DesubTree := d18 :: d17_tl
private theorem d17_l8_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 8 d17_l8 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d20 : DesubTree := (DG 5 1)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 7) d20 = true := rfl
private def d17_l7 : List DesubTree := d20 :: d17_l8
private theorem d17_l7_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 7 d17_l7 = true := checkDesubChildren_cons_of d20_ok d17_l8_ok
private def d21 : DesubTree := (DG 5 1)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 6) d21 = true := rfl
private def d17_l6 : List DesubTree := d21 :: d17_l7
private theorem d17_l6_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 6 d17_l6 = true := checkDesubChildren_cons_of d21_ok d17_l7_ok
private def d22_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d22_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 1 d22_tl = true := rfl
private def d23 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2712 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2713 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl st_2591 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) d23 = true := rfl
private def d22_l0 : List DesubTree := d23 :: d22_tl
private theorem d22_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 0 d22_l0 = true := checkDesubChildren_cons_of d23_ok d22_tl_ok
private def d22 : DesubTree := BS 0 d22_l0
private theorem d22_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 5) d22 = true := checkDesubTree_branchS_of rfl d22_l0_ok
private def d17_l5 : List DesubTree := d22 :: d17_l6
private theorem d17_l5_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 5 d17_l5 = true := checkDesubChildren_cons_of d22_ok d17_l6_ok
private def d24 : DesubTree := (DG 5 1)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 4) d24 = true := rfl
private def d17_l4 : List DesubTree := d24 :: d17_l5
private theorem d17_l4_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 4 d17_l4 = true := checkDesubChildren_cons_of d24_ok d17_l5_ok
private def d25 : DesubTree := (DG 5 1)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 3) d25 = true := rfl
private def d17_l3 : List DesubTree := d25 :: d17_l4
private theorem d17_l3_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 3 d17_l3 = true := checkDesubChildren_cons_of d25_ok d17_l4_ok
private def d26 : DesubTree := (DG 5 1)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 2) d26 = true := rfl
private def d17_l2 : List DesubTree := d26 :: d17_l3
private theorem d17_l2_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 2 d17_l2 = true := checkDesubChildren_cons_of d26_ok d17_l3_ok
private def d27 : DesubTree := (DG 5 1)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 1) d27 = true := rfl
private def d17_l1 : List DesubTree := d27 :: d17_l2
private theorem d17_l1_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 1 d17_l1 = true := checkDesubChildren_cons_of d27_ok d17_l2_ok
private def d28 : DesubTree := (DG 5 1)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl st_2591 (((A0.setP 0 5).setS 1 0).setP 2 0) d28 = true := rfl
private def d17_l0 : List DesubTree := d28 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) 2 F 0 d17_l0 = true := checkDesubChildren_cons_of d28_ok d17_l1_ok
private def d17 : DesubTree := BP 2 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 5).setS 1 0) d17 = true := checkDesubTree_branchP_of rfl d17_l0_ok
private def d16_l0 : List DesubTree := d17 :: d16_tl
private theorem d16_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 5) 1 T 0 d16_l0 = true := checkDesubChildren_cons_of d17_ok d16_tl_ok
private def d16 : DesubTree := BS 1 d16_l0
private theorem d16_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 5) d16 = true := checkDesubTree_branchS_of rfl d16_l0_ok
private def d0_l5 : List DesubTree := d16 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d16_ok d0_l6_ok
private def d29 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d29_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 4) d29 = true := rfl
private def d0_l4 : List DesubTree := d29 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d29_ok d0_l5_ok
private def d30 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d30_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 3) d30 = true := rfl
private def d0_l3 : List DesubTree := d30 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d30_ok d0_l4_ok
private def d31_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 5 d31_tl = true := rfl
private def d32 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d32_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 2).setS 1 4) d32 = true := rfl
private def d31_l4 : List DesubTree := d32 :: d31_tl
private theorem d31_l4_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 4 d31_l4 = true := checkDesubChildren_cons_of d32_ok d31_tl_ok
private def d33 : DesubTree := (DG 1 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 2).setS 1 3) d33 = true := rfl
private def d31_l3 : List DesubTree := d33 :: d31_l4
private theorem d31_l3_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 3 d31_l3 = true := checkDesubChildren_cons_of d33_ok d31_l4_ok
private def d34 : DesubTree := (DG 1 0)
private theorem d34_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 2).setS 1 2) d34 = true := rfl
private def d31_l2 : List DesubTree := d34 :: d31_l3
private theorem d31_l2_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 2 d31_l2 = true := checkDesubChildren_cons_of d34_ok d31_l3_ok
private def d35 : DesubTree := (DG 1 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 2).setS 1 1) d35 = true := rfl
private def d31_l1 : List DesubTree := d35 :: d31_l2
private theorem d31_l1_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 1 d31_l1 = true := checkDesubChildren_cons_of d35_ok d31_l2_ok
private def d36 : DesubTree := (DG 1 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl st_2591 ((A0.setP 0 2).setS 1 0) d36 = true := rfl
private def d31_l0 : List DesubTree := d36 :: d31_l1
private theorem d31_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 (A0.setP 0 2) 1 T 0 d31_l0 = true := checkDesubChildren_cons_of d36_ok d31_l1_ok
private def d31 : DesubTree := BS 1 d31_l0
private theorem d31_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 2) d31 = true := checkDesubTree_branchS_of rfl d31_l0_ok
private def d0_l2 : List DesubTree := d31 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d31_ok d0_l3_ok
private def d37 : DesubTree := (DR 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 1) d37 = true := rfl
private def d0_l1 : List DesubTree := d37 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d37_ok d0_l2_ok
private def d38 : DesubTree := (DR 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl st_2591 (A0.setP 0 0) d38 = true := rfl
private def d0_l0 : List DesubTree := d38 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl st_2591 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d38_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl st_2591 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_2591_ok : ∃ st mv, certSigmaS1Tbl.get 2591 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2591) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_2592 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d39_tl : List DesubTree := []
private theorem d39_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 9 d39_tl = true := rfl
private def d40_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d40_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 8) 1 T 1 d40_tl = true := rfl
private def d41_tl : List DesubTree := []
private theorem d41_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 9 d41_tl = true := rfl
private def d42_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d42_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 1 d42_tl = true := rfl
private def d43 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 636 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 637 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d43_ok : checkDesubTree certSigmaS1Tbl st_2592 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) d43 = true := rfl
private def d42_l0 : List DesubTree := d43 :: d42_tl
private theorem d42_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 0 d42_l0 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d42 : DesubTree := BS 0 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 8) d42 = true := checkDesubTree_branchS_of rfl d42_l0_ok
private def d41_l8 : List DesubTree := d42 :: d41_tl
private theorem d41_l8_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 8 d41_l8 = true := checkDesubChildren_cons_of d42_ok d41_tl_ok
private def d44 : DesubTree := (DG 5 1)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 7) d44 = true := rfl
private def d41_l7 : List DesubTree := d44 :: d41_l8
private theorem d41_l7_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 7 d41_l7 = true := checkDesubChildren_cons_of d44_ok d41_l8_ok
private def d45 : DesubTree := (DG 5 1)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 6) d45 = true := rfl
private def d41_l6 : List DesubTree := d45 :: d41_l7
private theorem d41_l6_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 6 d41_l6 = true := checkDesubChildren_cons_of d45_ok d41_l7_ok
private def d46_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d46_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 1 d46_tl = true := rfl
private def d47 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 635 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 636 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d47_ok : checkDesubTree certSigmaS1Tbl st_2592 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) d47 = true := rfl
private def d46_l0 : List DesubTree := d47 :: d46_tl
private theorem d46_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 0 d46_l0 = true := checkDesubChildren_cons_of d47_ok d46_tl_ok
private def d46 : DesubTree := BS 0 d46_l0
private theorem d46_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 5) d46 = true := checkDesubTree_branchS_of rfl d46_l0_ok
private def d41_l5 : List DesubTree := d46 :: d41_l6
private theorem d41_l5_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 5 d41_l5 = true := checkDesubChildren_cons_of d46_ok d41_l6_ok
private def d48 : DesubTree := (DG 5 1)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 4) d48 = true := rfl
private def d41_l4 : List DesubTree := d48 :: d41_l5
private theorem d41_l4_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 4 d41_l4 = true := checkDesubChildren_cons_of d48_ok d41_l5_ok
private def d49 : DesubTree := (DG 5 1)
private theorem d49_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 3) d49 = true := rfl
private def d41_l3 : List DesubTree := d49 :: d41_l4
private theorem d41_l3_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 3 d41_l3 = true := checkDesubChildren_cons_of d49_ok d41_l4_ok
private def d50 : DesubTree := (DG 5 1)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 2) d50 = true := rfl
private def d41_l2 : List DesubTree := d50 :: d41_l3
private theorem d41_l2_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 2 d41_l2 = true := checkDesubChildren_cons_of d50_ok d41_l3_ok
private def d51 : DesubTree := (DG 5 1)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 1) d51 = true := rfl
private def d41_l1 : List DesubTree := d51 :: d41_l2
private theorem d41_l1_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 1 d41_l1 = true := checkDesubChildren_cons_of d51_ok d41_l2_ok
private def d52 : DesubTree := (DG 5 1)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 8).setS 1 0).setP 2 0) d52 = true := rfl
private def d41_l0 : List DesubTree := d52 :: d41_l1
private theorem d41_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) 2 F 0 d41_l0 = true := checkDesubChildren_cons_of d52_ok d41_l1_ok
private def d41 : DesubTree := BP 2 d41_l0
private theorem d41_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 8).setS 1 0) d41 = true := checkDesubTree_branchP_of rfl d41_l0_ok
private def d40_l0 : List DesubTree := d41 :: d40_tl
private theorem d40_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 8) 1 T 0 d40_l0 = true := checkDesubChildren_cons_of d41_ok d40_tl_ok
private def d40 : DesubTree := BS 1 d40_l0
private theorem d40_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 8) d40 = true := checkDesubTree_branchS_of rfl d40_l0_ok
private def d39_l8 : List DesubTree := d40 :: d39_tl
private theorem d39_l8_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 8 d39_l8 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d53 : DesubTree := (DR 0)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 7) d53 = true := rfl
private def d39_l7 : List DesubTree := d53 :: d39_l8
private theorem d39_l7_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 7 d39_l7 = true := checkDesubChildren_cons_of d53_ok d39_l8_ok
private def d54 : DesubTree := (DR 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 6) d54 = true := rfl
private def d39_l6 : List DesubTree := d54 :: d39_l7
private theorem d39_l6_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 6 d39_l6 = true := checkDesubChildren_cons_of d54_ok d39_l7_ok
private def d55_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d55_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 5) 1 T 1 d55_tl = true := rfl
private def d56_tl : List DesubTree := []
private theorem d56_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 9 d56_tl = true := rfl
private def d57_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d57_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 1 d57_tl = true := rfl
private def d58 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 635 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 636 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d58_ok : checkDesubTree certSigmaS1Tbl st_2592 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) d58 = true := rfl
private def d57_l0 : List DesubTree := d58 :: d57_tl
private theorem d57_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 0 d57_l0 = true := checkDesubChildren_cons_of d58_ok d57_tl_ok
private def d57 : DesubTree := BS 0 d57_l0
private theorem d57_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 8) d57 = true := checkDesubTree_branchS_of rfl d57_l0_ok
private def d56_l8 : List DesubTree := d57 :: d56_tl
private theorem d56_l8_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 8 d56_l8 = true := checkDesubChildren_cons_of d57_ok d56_tl_ok
private def d59 : DesubTree := (DG 5 1)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 7) d59 = true := rfl
private def d56_l7 : List DesubTree := d59 :: d56_l8
private theorem d56_l7_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 7 d56_l7 = true := checkDesubChildren_cons_of d59_ok d56_l8_ok
private def d60 : DesubTree := (DG 5 1)
private theorem d60_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 6) d60 = true := rfl
private def d56_l6 : List DesubTree := d60 :: d56_l7
private theorem d56_l6_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 6 d56_l6 = true := checkDesubChildren_cons_of d60_ok d56_l7_ok
private def d61_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 1 d61_tl = true := rfl
private def d62 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 634 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 635 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl st_2592 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) d62 = true := rfl
private def d61_l0 : List DesubTree := d62 :: d61_tl
private theorem d61_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 0 d61_l0 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d61 : DesubTree := BS 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 5) d61 = true := checkDesubTree_branchS_of rfl d61_l0_ok
private def d56_l5 : List DesubTree := d61 :: d56_l6
private theorem d56_l5_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 5 d56_l5 = true := checkDesubChildren_cons_of d61_ok d56_l6_ok
private def d63 : DesubTree := (DG 5 1)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 4) d63 = true := rfl
private def d56_l4 : List DesubTree := d63 :: d56_l5
private theorem d56_l4_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 4 d56_l4 = true := checkDesubChildren_cons_of d63_ok d56_l5_ok
private def d64 : DesubTree := (DG 5 1)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 3) d64 = true := rfl
private def d56_l3 : List DesubTree := d64 :: d56_l4
private theorem d56_l3_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 3 d56_l3 = true := checkDesubChildren_cons_of d64_ok d56_l4_ok
private def d65 : DesubTree := (DG 5 1)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 2) d65 = true := rfl
private def d56_l2 : List DesubTree := d65 :: d56_l3
private theorem d56_l2_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 2 d56_l2 = true := checkDesubChildren_cons_of d65_ok d56_l3_ok
private def d66 : DesubTree := (DG 5 1)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 1) d66 = true := rfl
private def d56_l1 : List DesubTree := d66 :: d56_l2
private theorem d56_l1_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 1 d56_l1 = true := checkDesubChildren_cons_of d66_ok d56_l2_ok
private def d67 : DesubTree := (DG 5 1)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl st_2592 (((A0.setP 0 5).setS 1 0).setP 2 0) d67 = true := rfl
private def d56_l0 : List DesubTree := d67 :: d56_l1
private theorem d56_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) 2 F 0 d56_l0 = true := checkDesubChildren_cons_of d67_ok d56_l1_ok
private def d56 : DesubTree := BP 2 d56_l0
private theorem d56_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 5).setS 1 0) d56 = true := checkDesubTree_branchP_of rfl d56_l0_ok
private def d55_l0 : List DesubTree := d56 :: d55_tl
private theorem d55_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 5) 1 T 0 d55_l0 = true := checkDesubChildren_cons_of d56_ok d55_tl_ok
private def d55 : DesubTree := BS 1 d55_l0
private theorem d55_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 5) d55 = true := checkDesubTree_branchS_of rfl d55_l0_ok
private def d39_l5 : List DesubTree := d55 :: d39_l6
private theorem d39_l5_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 5 d39_l5 = true := checkDesubChildren_cons_of d55_ok d39_l6_ok
private def d68 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 4) d68 = true := rfl
private def d39_l4 : List DesubTree := d68 :: d39_l5
private theorem d39_l4_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 4 d39_l4 = true := checkDesubChildren_cons_of d68_ok d39_l5_ok
private def d69 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d69_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 3) d69 = true := rfl
private def d39_l3 : List DesubTree := d69 :: d39_l4
private theorem d39_l3_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 3 d39_l3 = true := checkDesubChildren_cons_of d69_ok d39_l4_ok
private def d70_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d70_tl_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 5 d70_tl = true := rfl
private def d71 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d71_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 2).setS 1 4) d71 = true := rfl
private def d70_l4 : List DesubTree := d71 :: d70_tl
private theorem d70_l4_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 4 d70_l4 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d72 : DesubTree := (DG 1 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 2).setS 1 3) d72 = true := rfl
private def d70_l3 : List DesubTree := d72 :: d70_l4
private theorem d70_l3_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 3 d70_l3 = true := checkDesubChildren_cons_of d72_ok d70_l4_ok
private def d73 : DesubTree := (DG 1 0)
private theorem d73_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 2).setS 1 2) d73 = true := rfl
private def d70_l2 : List DesubTree := d73 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 2 d70_l2 = true := checkDesubChildren_cons_of d73_ok d70_l3_ok
private def d74 : DesubTree := (DG 1 0)
private theorem d74_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 2).setS 1 1) d74 = true := rfl
private def d70_l1 : List DesubTree := d74 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 1 d70_l1 = true := checkDesubChildren_cons_of d74_ok d70_l2_ok
private def d75 : DesubTree := (DG 1 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl st_2592 ((A0.setP 0 2).setS 1 0) d75 = true := rfl
private def d70_l0 : List DesubTree := d75 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 (A0.setP 0 2) 1 T 0 d70_l0 = true := checkDesubChildren_cons_of d75_ok d70_l1_ok
private def d70 : DesubTree := BS 1 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 2) d70 = true := checkDesubTree_branchS_of rfl d70_l0_ok
private def d39_l2 : List DesubTree := d70 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 2 d39_l2 = true := checkDesubChildren_cons_of d70_ok d39_l3_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 1) d76 = true := rfl
private def d39_l1 : List DesubTree := d76 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 1 d39_l1 = true := checkDesubChildren_cons_of d76_ok d39_l2_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl st_2592 (A0.setP 0 0) d77 = true := rfl
private def d39_l0 : List DesubTree := d77 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS1Tbl st_2592 A0 0 F 0 d39_l0 = true := checkDesubChildren_cons_of d77_ok d39_l1_ok
private def d39 : DesubTree := BP 0 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS1Tbl st_2592 A0 d39 = true := checkDesubTree_branchP_of rfl d39_l0_ok
private theorem st_2592_ok : ∃ st mv, certSigmaS1Tbl.get 2592 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2592) (mv := MD d39) rfl (checkSigmaMove_desub_of rfl d39_ok)

private def st_2593 : SState := (SS [(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 7)
private def d78_tl : List DesubTree := []
private theorem d78_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 9 d78_tl = true := rfl
private def d79_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d79_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 8) 1 T 1 d79_tl = true := rfl
private def d80_tl : List DesubTree := []
private theorem d80_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 9 d80_tl = true := rfl
private def d81_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 1 d81_tl = true := rfl
private def d82 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2718 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2719 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d82_ok : checkDesubTree certSigmaS1Tbl st_2593 ((((A0.setP 0 8).setS 1 0).setP 2 8).setS 0 0) d82 = true := rfl
private def d81_l0 : List DesubTree := d82 :: d81_tl
private theorem d81_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 8) 0 T 0 d81_l0 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d81 : DesubTree := BS 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 8) d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private def d80_l8 : List DesubTree := d81 :: d80_tl
private theorem d80_l8_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 8 d80_l8 = true := checkDesubChildren_cons_of d81_ok d80_tl_ok
private def d83 : DesubTree := (DG 5 1)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 7) d83 = true := rfl
private def d80_l7 : List DesubTree := d83 :: d80_l8
private theorem d80_l7_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 7 d80_l7 = true := checkDesubChildren_cons_of d83_ok d80_l8_ok
private def d84 : DesubTree := (DG 5 1)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 6) d84 = true := rfl
private def d80_l6 : List DesubTree := d84 :: d80_l7
private theorem d80_l6_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 6 d80_l6 = true := checkDesubChildren_cons_of d84_ok d80_l7_ok
private def d85_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d85_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 1 d85_tl = true := rfl
private def d86 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2717 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2718 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d86_ok : checkDesubTree certSigmaS1Tbl st_2593 ((((A0.setP 0 8).setS 1 0).setP 2 5).setS 0 0) d86 = true := rfl
private def d85_l0 : List DesubTree := d86 :: d85_tl
private theorem d85_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 5) 0 T 0 d85_l0 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d85 : DesubTree := BS 0 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 5) d85 = true := checkDesubTree_branchS_of rfl d85_l0_ok
private def d80_l5 : List DesubTree := d85 :: d80_l6
private theorem d80_l5_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 5 d80_l5 = true := checkDesubChildren_cons_of d85_ok d80_l6_ok
private def d87 : DesubTree := (DG 5 1)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 4) d87 = true := rfl
private def d80_l4 : List DesubTree := d87 :: d80_l5
private theorem d80_l4_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 4 d80_l4 = true := checkDesubChildren_cons_of d87_ok d80_l5_ok
private def d88 : DesubTree := (DG 5 1)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 3) d88 = true := rfl
private def d80_l3 : List DesubTree := d88 :: d80_l4
private theorem d80_l3_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 3 d80_l3 = true := checkDesubChildren_cons_of d88_ok d80_l4_ok
private def d89 : DesubTree := (DG 5 1)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 2) d89 = true := rfl
private def d80_l2 : List DesubTree := d89 :: d80_l3
private theorem d80_l2_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 2 d80_l2 = true := checkDesubChildren_cons_of d89_ok d80_l3_ok
private def d90 : DesubTree := (DG 5 1)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 1) d90 = true := rfl
private def d80_l1 : List DesubTree := d90 :: d80_l2
private theorem d80_l1_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 1 d80_l1 = true := checkDesubChildren_cons_of d90_ok d80_l2_ok
private def d91 : DesubTree := (DG 5 1)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 8).setS 1 0).setP 2 0) d91 = true := rfl
private def d80_l0 : List DesubTree := d91 :: d80_l1
private theorem d80_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) 2 F 0 d80_l0 = true := checkDesubChildren_cons_of d91_ok d80_l1_ok
private def d80 : DesubTree := BP 2 d80_l0
private theorem d80_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 8).setS 1 0) d80 = true := checkDesubTree_branchP_of rfl d80_l0_ok
private def d79_l0 : List DesubTree := d80 :: d79_tl
private theorem d79_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 8) 1 T 0 d79_l0 = true := checkDesubChildren_cons_of d80_ok d79_tl_ok
private def d79 : DesubTree := BS 1 d79_l0
private theorem d79_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 8) d79 = true := checkDesubTree_branchS_of rfl d79_l0_ok
private def d78_l8 : List DesubTree := d79 :: d78_tl
private theorem d78_l8_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 8 d78_l8 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d92 : DesubTree := (DR 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 7) d92 = true := rfl
private def d78_l7 : List DesubTree := d92 :: d78_l8
private theorem d78_l7_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 7 d78_l7 = true := checkDesubChildren_cons_of d92_ok d78_l8_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 6) d93 = true := rfl
private def d78_l6 : List DesubTree := d93 :: d78_l7
private theorem d78_l6_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 6 d78_l6 = true := checkDesubChildren_cons_of d93_ok d78_l7_ok
private def d94_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d94_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 5) 1 T 1 d94_tl = true := rfl
private def d95_tl : List DesubTree := []
private theorem d95_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 9 d95_tl = true := rfl
private def d96_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 1 d96_tl = true := rfl
private def d97 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2717 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2718 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d97_ok : checkDesubTree certSigmaS1Tbl st_2593 ((((A0.setP 0 5).setS 1 0).setP 2 8).setS 0 0) d97 = true := rfl
private def d96_l0 : List DesubTree := d97 :: d96_tl
private theorem d96_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 8) 0 T 0 d96_l0 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d96 : DesubTree := BS 0 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 8) d96 = true := checkDesubTree_branchS_of rfl d96_l0_ok
private def d95_l8 : List DesubTree := d96 :: d95_tl
private theorem d95_l8_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 8 d95_l8 = true := checkDesubChildren_cons_of d96_ok d95_tl_ok
private def d98 : DesubTree := (DG 5 1)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 7) d98 = true := rfl
private def d95_l7 : List DesubTree := d98 :: d95_l8
private theorem d95_l7_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 7 d95_l7 = true := checkDesubChildren_cons_of d98_ok d95_l8_ok
private def d99 : DesubTree := (DG 5 1)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 6) d99 = true := rfl
private def d95_l6 : List DesubTree := d99 :: d95_l7
private theorem d95_l6_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 6 d95_l6 = true := checkDesubChildren_cons_of d99_ok d95_l7_ok
private def d100_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d100_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 1 d100_tl = true := rfl
private def d101 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2716 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 2 [(DN (SW 2717 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d101_ok : checkDesubTree certSigmaS1Tbl st_2593 ((((A0.setP 0 5).setS 1 0).setP 2 5).setS 0 0) d101 = true := rfl
private def d100_l0 : List DesubTree := d101 :: d100_tl
private theorem d100_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 5) 0 T 0 d100_l0 = true := checkDesubChildren_cons_of d101_ok d100_tl_ok
private def d100 : DesubTree := BS 0 d100_l0
private theorem d100_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 5) d100 = true := checkDesubTree_branchS_of rfl d100_l0_ok
private def d95_l5 : List DesubTree := d100 :: d95_l6
private theorem d95_l5_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 5 d95_l5 = true := checkDesubChildren_cons_of d100_ok d95_l6_ok
private def d102 : DesubTree := (DG 5 1)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 4) d102 = true := rfl
private def d95_l4 : List DesubTree := d102 :: d95_l5
private theorem d95_l4_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 4 d95_l4 = true := checkDesubChildren_cons_of d102_ok d95_l5_ok
private def d103 : DesubTree := (DG 5 1)
private theorem d103_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 3) d103 = true := rfl
private def d95_l3 : List DesubTree := d103 :: d95_l4
private theorem d95_l3_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 3 d95_l3 = true := checkDesubChildren_cons_of d103_ok d95_l4_ok
private def d104 : DesubTree := (DG 5 1)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 2) d104 = true := rfl
private def d95_l2 : List DesubTree := d104 :: d95_l3
private theorem d95_l2_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 2 d95_l2 = true := checkDesubChildren_cons_of d104_ok d95_l3_ok
private def d105 : DesubTree := (DG 5 1)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 1) d105 = true := rfl
private def d95_l1 : List DesubTree := d105 :: d95_l2
private theorem d95_l1_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 1 d95_l1 = true := checkDesubChildren_cons_of d105_ok d95_l2_ok
private def d106 : DesubTree := (DG 5 1)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl st_2593 (((A0.setP 0 5).setS 1 0).setP 2 0) d106 = true := rfl
private def d95_l0 : List DesubTree := d106 :: d95_l1
private theorem d95_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) 2 F 0 d95_l0 = true := checkDesubChildren_cons_of d106_ok d95_l1_ok
private def d95 : DesubTree := BP 2 d95_l0
private theorem d95_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 5).setS 1 0) d95 = true := checkDesubTree_branchP_of rfl d95_l0_ok
private def d94_l0 : List DesubTree := d95 :: d94_tl
private theorem d94_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 5) 1 T 0 d94_l0 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d94 : DesubTree := BS 1 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 5) d94 = true := checkDesubTree_branchS_of rfl d94_l0_ok
private def d78_l5 : List DesubTree := d94 :: d78_l6
private theorem d78_l5_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 5 d78_l5 = true := checkDesubChildren_cons_of d94_ok d78_l6_ok
private def d107 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d107_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 4) d107 = true := rfl
private def d78_l4 : List DesubTree := d107 :: d78_l5
private theorem d78_l4_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 4 d78_l4 = true := checkDesubChildren_cons_of d107_ok d78_l5_ok
private def d108 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d108_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 3) d108 = true := rfl
private def d78_l3 : List DesubTree := d108 :: d78_l4
private theorem d78_l3_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 3 d78_l3 = true := checkDesubChildren_cons_of d108_ok d78_l4_ok
private def d109_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d109_tl_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 5 d109_tl = true := rfl
private def d110 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 2).setS 1 4) d110 = true := rfl
private def d109_l4 : List DesubTree := d110 :: d109_tl
private theorem d109_l4_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 4 d109_l4 = true := checkDesubChildren_cons_of d110_ok d109_tl_ok
private def d111 : DesubTree := (DG 1 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 2).setS 1 3) d111 = true := rfl
private def d109_l3 : List DesubTree := d111 :: d109_l4
private theorem d109_l3_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 3 d109_l3 = true := checkDesubChildren_cons_of d111_ok d109_l4_ok
private def d112 : DesubTree := (DG 1 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 2).setS 1 2) d112 = true := rfl
private def d109_l2 : List DesubTree := d112 :: d109_l3
private theorem d109_l2_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 2 d109_l2 = true := checkDesubChildren_cons_of d112_ok d109_l3_ok
private def d113 : DesubTree := (DG 1 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 2).setS 1 1) d113 = true := rfl
private def d109_l1 : List DesubTree := d113 :: d109_l2
private theorem d109_l1_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 1 d109_l1 = true := checkDesubChildren_cons_of d113_ok d109_l2_ok
private def d114 : DesubTree := (DG 1 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl st_2593 ((A0.setP 0 2).setS 1 0) d114 = true := rfl
private def d109_l0 : List DesubTree := d114 :: d109_l1
private theorem d109_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 (A0.setP 0 2) 1 T 0 d109_l0 = true := checkDesubChildren_cons_of d114_ok d109_l1_ok
private def d109 : DesubTree := BS 1 d109_l0
private theorem d109_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 2) d109 = true := checkDesubTree_branchS_of rfl d109_l0_ok
private def d78_l2 : List DesubTree := d109 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 2 d78_l2 = true := checkDesubChildren_cons_of d109_ok d78_l3_ok
private def d115 : DesubTree := (DR 0)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 1) d115 = true := rfl
private def d78_l1 : List DesubTree := d115 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 1 d78_l1 = true := checkDesubChildren_cons_of d115_ok d78_l2_ok
private def d116 : DesubTree := (DR 0)
private theorem d116_ok : checkDesubTree certSigmaS1Tbl st_2593 (A0.setP 0 0) d116 = true := rfl
private def d78_l0 : List DesubTree := d116 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS1Tbl st_2593 A0 0 F 0 d78_l0 = true := checkDesubChildren_cons_of d116_ok d78_l1_ok
private def d78 : DesubTree := BP 0 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS1Tbl st_2593 A0 d78 = true := checkDesubTree_branchP_of rfl d78_l0_ok
private theorem st_2593_ok : ∃ st mv, certSigmaS1Tbl.get 2593 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2593) (mv := MD d78) rfl (checkSigmaMove_desub_of rfl d78_ok)

private def st_2594 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 7)
private def d117_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 6 d117_tl = true := rfl
private def d118 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d118_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 5) d118 = true := rfl
private def d117_l5 : List DesubTree := d118 :: d117_tl
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 5 d117_l5 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d119_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 4) d119 = true := rfl
private def d117_l4 : List DesubTree := d119 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 4 d117_l4 = true := checkDesubChildren_cons_of d119_ok d117_l5_ok
private def d120 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d120_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 3) d120 = true := rfl
private def d117_l3 : List DesubTree := d120 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 3 d117_l3 = true := checkDesubChildren_cons_of d120_ok d117_l4_ok
private def d121_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d121_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 8 d121_tl = true := rfl
private def d122_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 7) 2 F 3 d122_tl = true := rfl
private def d123_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 622 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 623 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d123_tl = true := rfl
private def d124 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 622 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d124_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d124 = true := rfl
private def d123_l4 : List DesubTree := d124 :: d123_tl
private theorem d123_l4_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d123_l4 = true := checkDesubChildren_cons_of d124_ok d123_tl_ok
private def d125 : DesubTree := (DG 0 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d125 = true := rfl
private def d123_l3 : List DesubTree := d125 :: d123_l4
private theorem d123_l3_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d123_l3 = true := checkDesubChildren_cons_of d125_ok d123_l4_ok
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d126 = true := rfl
private def d123_l2 : List DesubTree := d126 :: d123_l3
private theorem d123_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d123_l2 = true := checkDesubChildren_cons_of d126_ok d123_l3_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d127 = true := rfl
private def d123_l1 : List DesubTree := d127 :: d123_l2
private theorem d123_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d123_l1 = true := checkDesubChildren_cons_of d127_ok d123_l2_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d128 = true := rfl
private def d123_l0 : List DesubTree := d128 :: d123_l1
private theorem d123_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d123_l0 = true := checkDesubChildren_cons_of d128_ok d123_l1_ok
private def d123 : DesubTree := BS 0 d123_l0
private theorem d123_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 2) d123 = true := checkDesubTree_branchS_of rfl d123_l0_ok
private def d122_l2 : List DesubTree := d123 :: d122_tl
private theorem d122_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 7) 2 F 2 d122_l2 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d129 : DesubTree := (DG 5 1)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 1) d129 = true := rfl
private def d122_l1 : List DesubTree := d129 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 7) 2 F 1 d122_l1 = true := checkDesubChildren_cons_of d129_ok d122_l2_ok
private def d130 : DesubTree := (DG 5 1)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 7).setP 2 0) d130 = true := rfl
private def d122_l0 : List DesubTree := d130 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 7) 2 F 0 d122_l0 = true := checkDesubChildren_cons_of d130_ok d122_l1_ok
private def d122 : DesubTree := BP 2 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 7) d122 = true := checkDesubTree_branchP_of rfl d122_l0_ok
private def d121_l7 : List DesubTree := d122 :: d121_tl
private theorem d121_l7_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 7 d121_l7 = true := checkDesubChildren_cons_of d122_ok d121_tl_ok
private def d131 : DesubTree := (DG 1 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 6) d131 = true := rfl
private def d121_l6 : List DesubTree := d131 :: d121_l7
private theorem d121_l6_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 6 d121_l6 = true := checkDesubChildren_cons_of d131_ok d121_l7_ok
private def d132 : DesubTree := (DG 1 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 5) d132 = true := rfl
private def d121_l5 : List DesubTree := d132 :: d121_l6
private theorem d121_l5_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 5 d121_l5 = true := checkDesubChildren_cons_of d132_ok d121_l6_ok
private def d133_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 4) 2 F 3 d133_tl = true := rfl
private def d134_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 621 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 622 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d134_tl_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d134_tl = true := rfl
private def d135 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 620 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 621 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d135_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d135 = true := rfl
private def d134_l4 : List DesubTree := d135 :: d134_tl
private theorem d134_l4_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d134_l4 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d136 : DesubTree := (DG 0 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d136 = true := rfl
private def d134_l3 : List DesubTree := d136 :: d134_l4
private theorem d134_l3_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d134_l3 = true := checkDesubChildren_cons_of d136_ok d134_l4_ok
private def d137 : DesubTree := (DG 0 0)
private theorem d137_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d137 = true := rfl
private def d134_l2 : List DesubTree := d137 :: d134_l3
private theorem d134_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d134_l2 = true := checkDesubChildren_cons_of d137_ok d134_l3_ok
private def d138 : DesubTree := (DG 0 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d138 = true := rfl
private def d134_l1 : List DesubTree := d138 :: d134_l2
private theorem d134_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d134_l1 = true := checkDesubChildren_cons_of d138_ok d134_l2_ok
private def d139 : DesubTree := (DG 0 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl st_2594 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d139 = true := rfl
private def d134_l0 : List DesubTree := d139 :: d134_l1
private theorem d134_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d134_l0 = true := checkDesubChildren_cons_of d139_ok d134_l1_ok
private def d134 : DesubTree := BS 0 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 2) d134 = true := checkDesubTree_branchS_of rfl d134_l0_ok
private def d133_l2 : List DesubTree := d134 :: d133_tl
private theorem d133_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 4) 2 F 2 d133_l2 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d140 : DesubTree := (DG 5 1)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 1) d140 = true := rfl
private def d133_l1 : List DesubTree := d140 :: d133_l2
private theorem d133_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 4) 2 F 1 d133_l1 = true := checkDesubChildren_cons_of d140_ok d133_l2_ok
private def d141 : DesubTree := (DG 5 1)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl st_2594 (((A0.setP 0 2).setS 1 4).setP 2 0) d141 = true := rfl
private def d133_l0 : List DesubTree := d141 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 4) 2 F 0 d133_l0 = true := checkDesubChildren_cons_of d141_ok d133_l1_ok
private def d133 : DesubTree := BP 2 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 4) d133 = true := checkDesubTree_branchP_of rfl d133_l0_ok
private def d121_l4 : List DesubTree := d133 :: d121_l5
private theorem d121_l4_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 4 d121_l4 = true := checkDesubChildren_cons_of d133_ok d121_l5_ok
private def d142 : DesubTree := (DG 1 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 3) d142 = true := rfl
private def d121_l3 : List DesubTree := d142 :: d121_l4
private theorem d121_l3_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 3 d121_l3 = true := checkDesubChildren_cons_of d142_ok d121_l4_ok
private def d143 : DesubTree := (DG 1 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 2) d143 = true := rfl
private def d121_l2 : List DesubTree := d143 :: d121_l3
private theorem d121_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 2 d121_l2 = true := checkDesubChildren_cons_of d143_ok d121_l3_ok
private def d144 : DesubTree := (DG 1 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 1) d144 = true := rfl
private def d121_l1 : List DesubTree := d144 :: d121_l2
private theorem d121_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 1 d121_l1 = true := checkDesubChildren_cons_of d144_ok d121_l2_ok
private def d145 : DesubTree := (DG 1 0)
private theorem d145_ok : checkDesubTree certSigmaS1Tbl st_2594 ((A0.setP 0 2).setS 1 0) d145 = true := rfl
private def d121_l0 : List DesubTree := d145 :: d121_l1
private theorem d121_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 (A0.setP 0 2) 1 T 0 d121_l0 = true := checkDesubChildren_cons_of d145_ok d121_l1_ok
private def d121 : DesubTree := BS 1 d121_l0
private theorem d121_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 2) d121 = true := checkDesubTree_branchS_of rfl d121_l0_ok
private def d117_l2 : List DesubTree := d121 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 2 d117_l2 = true := checkDesubChildren_cons_of d121_ok d117_l3_ok
private def d146 : DesubTree := (DR 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 1) d146 = true := rfl
private def d117_l1 : List DesubTree := d146 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 1 d117_l1 = true := checkDesubChildren_cons_of d146_ok d117_l2_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl st_2594 (A0.setP 0 0) d147 = true := rfl
private def d117_l0 : List DesubTree := d147 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl st_2594 A0 0 F 0 d117_l0 = true := checkDesubChildren_cons_of d147_ok d117_l1_ok
private def d117 : DesubTree := BP 0 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl st_2594 A0 d117 = true := checkDesubTree_branchP_of rfl d117_l0_ok
private theorem st_2594_ok : ∃ st mv, certSigmaS1Tbl.get 2594 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2594) (mv := MD d117) rfl (checkSigmaMove_desub_of rfl d117_ok)

private def st_2595 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d148_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d148_tl_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 6 d148_tl = true := rfl
private def d149 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d149_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 5) d149 = true := rfl
private def d148_l5 : List DesubTree := d149 :: d148_tl
private theorem d148_l5_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 5 d148_l5 = true := checkDesubChildren_cons_of d149_ok d148_tl_ok
private def d150 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d150_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 4) d150 = true := rfl
private def d148_l4 : List DesubTree := d150 :: d148_l5
private theorem d148_l4_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 4 d148_l4 = true := checkDesubChildren_cons_of d150_ok d148_l5_ok
private def d151 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d151_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 3) d151 = true := rfl
private def d148_l3 : List DesubTree := d151 :: d148_l4
private theorem d148_l3_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 3 d148_l3 = true := checkDesubChildren_cons_of d151_ok d148_l4_ok
private def d152_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 8 d152_tl = true := rfl
private def d153_tl : List DesubTree := [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 8 0),(DG 2 0),(DG 2 0),(DN (SW 624 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 7) 2 F 0 d153_tl = true := rfl
private def d153 : DesubTree := BP 2 d153_tl
private theorem d153_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 7) d153 = true := checkDesubTree_branchP_of rfl d153_tl_ok
private def d152_l7 : List DesubTree := d153 :: d152_tl
private theorem d152_l7_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 7 d152_l7 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (DG 1 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 6) d154 = true := rfl
private def d152_l6 : List DesubTree := d154 :: d152_l7
private theorem d152_l6_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 6 d152_l6 = true := checkDesubChildren_cons_of d154_ok d152_l7_ok
private def d155 : DesubTree := (DG 1 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 5) d155 = true := rfl
private def d152_l5 : List DesubTree := d155 :: d152_l6
private theorem d152_l5_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 5 d152_l5 = true := checkDesubChildren_cons_of d155_ok d152_l6_ok
private def d156 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 4 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d156_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 4) d156 = true := rfl
private def d152_l4 : List DesubTree := d156 :: d152_l5
private theorem d152_l4_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 4 d152_l4 = true := checkDesubChildren_cons_of d156_ok d152_l5_ok
private def d157 : DesubTree := (DG 1 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 3) d157 = true := rfl
private def d152_l3 : List DesubTree := d157 :: d152_l4
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 3 d152_l3 = true := checkDesubChildren_cons_of d157_ok d152_l4_ok
private def d158 : DesubTree := (DG 1 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 2) d158 = true := rfl
private def d152_l2 : List DesubTree := d158 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 2 d152_l2 = true := checkDesubChildren_cons_of d158_ok d152_l3_ok
private def d159 : DesubTree := (DG 1 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 1) d159 = true := rfl
private def d152_l1 : List DesubTree := d159 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 1 d152_l1 = true := checkDesubChildren_cons_of d159_ok d152_l2_ok
private def d160 : DesubTree := (DG 1 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl st_2595 ((A0.setP 0 2).setS 1 0) d160 = true := rfl
private def d152_l0 : List DesubTree := d160 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl st_2595 (A0.setP 0 2) 1 T 0 d152_l0 = true := checkDesubChildren_cons_of d160_ok d152_l1_ok
private def d152 : DesubTree := BS 1 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 2) d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private def d148_l2 : List DesubTree := d152 :: d148_l3
private theorem d148_l2_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 2 d148_l2 = true := checkDesubChildren_cons_of d152_ok d148_l3_ok
private def d161 : DesubTree := (DR 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 1) d161 = true := rfl
private def d148_l1 : List DesubTree := d161 :: d148_l2
private theorem d148_l1_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 1 d148_l1 = true := checkDesubChildren_cons_of d161_ok d148_l2_ok
private def d162 : DesubTree := (DR 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl st_2595 (A0.setP 0 0) d162 = true := rfl
private def d148_l0 : List DesubTree := d162 :: d148_l1
private theorem d148_l0_ok : checkDesubChildren certSigmaS1Tbl st_2595 A0 0 F 0 d148_l0 = true := checkDesubChildren_cons_of d162_ok d148_l1_ok
private def d148 : DesubTree := BP 0 d148_l0
private theorem d148_ok : checkDesubTree certSigmaS1Tbl st_2595 A0 d148 = true := checkDesubTree_branchP_of rfl d148_l0_ok
private theorem st_2595_ok : ∃ st mv, certSigmaS1Tbl.get 2595 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2595) (mv := MD d148) rfl (checkSigmaMove_desub_of rfl d148_ok)

private def st_2596 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d163_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d163_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 6 d163_tl = true := rfl
private def d164 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d164_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 5) d164 = true := rfl
private def d163_l5 : List DesubTree := d164 :: d163_tl
private theorem d163_l5_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 5 d163_l5 = true := checkDesubChildren_cons_of d164_ok d163_tl_ok
private def d165 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d165_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 4) d165 = true := rfl
private def d163_l4 : List DesubTree := d165 :: d163_l5
private theorem d163_l4_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 4 d163_l4 = true := checkDesubChildren_cons_of d165_ok d163_l5_ok
private def d166 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d166_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 3) d166 = true := rfl
private def d163_l3 : List DesubTree := d166 :: d163_l4
private theorem d163_l3_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 3 d163_l3 = true := checkDesubChildren_cons_of d166_ok d163_l4_ok
private def d167_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 8 d167_tl = true := rfl
private def d168_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d168_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 7) 2 F 3 d168_tl = true := rfl
private def d169_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2666 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 2667 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d169_tl = true := rfl
private def d170 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 2666 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d170_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d170 = true := rfl
private def d169_l4 : List DesubTree := d170 :: d169_tl
private theorem d169_l4_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d169_l4 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d171 : DesubTree := (DG 0 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d171 = true := rfl
private def d169_l3 : List DesubTree := d171 :: d169_l4
private theorem d169_l3_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d169_l3 = true := checkDesubChildren_cons_of d171_ok d169_l4_ok
private def d172 : DesubTree := (DG 0 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d172 = true := rfl
private def d169_l2 : List DesubTree := d172 :: d169_l3
private theorem d169_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d169_l2 = true := checkDesubChildren_cons_of d172_ok d169_l3_ok
private def d173 : DesubTree := (DG 0 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d173 = true := rfl
private def d169_l1 : List DesubTree := d173 :: d169_l2
private theorem d169_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d169_l1 = true := checkDesubChildren_cons_of d173_ok d169_l2_ok
private def d174 : DesubTree := (DG 0 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d174 = true := rfl
private def d169_l0 : List DesubTree := d174 :: d169_l1
private theorem d169_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d169_l0 = true := checkDesubChildren_cons_of d174_ok d169_l1_ok
private def d169 : DesubTree := BS 0 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 2) d169 = true := checkDesubTree_branchS_of rfl d169_l0_ok
private def d168_l2 : List DesubTree := d169 :: d168_tl
private theorem d168_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 7) 2 F 2 d168_l2 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d175 : DesubTree := (DG 5 1)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 1) d175 = true := rfl
private def d168_l1 : List DesubTree := d175 :: d168_l2
private theorem d168_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 7) 2 F 1 d168_l1 = true := checkDesubChildren_cons_of d175_ok d168_l2_ok
private def d176 : DesubTree := (DG 5 1)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 7).setP 2 0) d176 = true := rfl
private def d168_l0 : List DesubTree := d176 :: d168_l1
private theorem d168_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 7) 2 F 0 d168_l0 = true := checkDesubChildren_cons_of d176_ok d168_l1_ok
private def d168 : DesubTree := BP 2 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 7) d168 = true := checkDesubTree_branchP_of rfl d168_l0_ok
private def d167_l7 : List DesubTree := d168 :: d167_tl
private theorem d167_l7_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 7 d167_l7 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d177 : DesubTree := (DG 1 0)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 6) d177 = true := rfl
private def d167_l6 : List DesubTree := d177 :: d167_l7
private theorem d167_l6_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 6 d167_l6 = true := checkDesubChildren_cons_of d177_ok d167_l7_ok
private def d178 : DesubTree := (DG 1 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 5) d178 = true := rfl
private def d167_l5 : List DesubTree := d178 :: d167_l6
private theorem d167_l5_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 5 d167_l5 = true := checkDesubChildren_cons_of d178_ok d167_l6_ok
private def d179_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d179_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 4) 2 F 3 d179_tl = true := rfl
private def d180_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2665 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 2666 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d180_tl_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d180_tl = true := rfl
private def d181 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 2665 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d181_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d181 = true := rfl
private def d180_l4 : List DesubTree := d181 :: d180_tl
private theorem d180_l4_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d180_l4 = true := checkDesubChildren_cons_of d181_ok d180_tl_ok
private def d182 : DesubTree := (DG 0 0)
private theorem d182_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d182 = true := rfl
private def d180_l3 : List DesubTree := d182 :: d180_l4
private theorem d180_l3_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d180_l3 = true := checkDesubChildren_cons_of d182_ok d180_l4_ok
private def d183 : DesubTree := (DG 0 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d183 = true := rfl
private def d180_l2 : List DesubTree := d183 :: d180_l3
private theorem d180_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d180_l2 = true := checkDesubChildren_cons_of d183_ok d180_l3_ok
private def d184 : DesubTree := (DG 0 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d184 = true := rfl
private def d180_l1 : List DesubTree := d184 :: d180_l2
private theorem d180_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d180_l1 = true := checkDesubChildren_cons_of d184_ok d180_l2_ok
private def d185 : DesubTree := (DG 0 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl st_2596 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d185 = true := rfl
private def d180_l0 : List DesubTree := d185 :: d180_l1
private theorem d180_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d180_l0 = true := checkDesubChildren_cons_of d185_ok d180_l1_ok
private def d180 : DesubTree := BS 0 d180_l0
private theorem d180_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 2) d180 = true := checkDesubTree_branchS_of rfl d180_l0_ok
private def d179_l2 : List DesubTree := d180 :: d179_tl
private theorem d179_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 4) 2 F 2 d179_l2 = true := checkDesubChildren_cons_of d180_ok d179_tl_ok
private def d186 : DesubTree := (DG 5 1)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 1) d186 = true := rfl
private def d179_l1 : List DesubTree := d186 :: d179_l2
private theorem d179_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 4) 2 F 1 d179_l1 = true := checkDesubChildren_cons_of d186_ok d179_l2_ok
private def d187 : DesubTree := (DG 5 1)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl st_2596 (((A0.setP 0 2).setS 1 4).setP 2 0) d187 = true := rfl
private def d179_l0 : List DesubTree := d187 :: d179_l1
private theorem d179_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 4) 2 F 0 d179_l0 = true := checkDesubChildren_cons_of d187_ok d179_l1_ok
private def d179 : DesubTree := BP 2 d179_l0
private theorem d179_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 4) d179 = true := checkDesubTree_branchP_of rfl d179_l0_ok
private def d167_l4 : List DesubTree := d179 :: d167_l5
private theorem d167_l4_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 4 d167_l4 = true := checkDesubChildren_cons_of d179_ok d167_l5_ok
private def d188 : DesubTree := (DG 1 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 3) d188 = true := rfl
private def d167_l3 : List DesubTree := d188 :: d167_l4
private theorem d167_l3_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 3 d167_l3 = true := checkDesubChildren_cons_of d188_ok d167_l4_ok
private def d189 : DesubTree := (DG 1 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 2) d189 = true := rfl
private def d167_l2 : List DesubTree := d189 :: d167_l3
private theorem d167_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 2 d167_l2 = true := checkDesubChildren_cons_of d189_ok d167_l3_ok
private def d190 : DesubTree := (DG 1 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 1) d190 = true := rfl
private def d167_l1 : List DesubTree := d190 :: d167_l2
private theorem d167_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 1 d167_l1 = true := checkDesubChildren_cons_of d190_ok d167_l2_ok
private def d191 : DesubTree := (DG 1 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl st_2596 ((A0.setP 0 2).setS 1 0) d191 = true := rfl
private def d167_l0 : List DesubTree := d191 :: d167_l1
private theorem d167_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 (A0.setP 0 2) 1 T 0 d167_l0 = true := checkDesubChildren_cons_of d191_ok d167_l1_ok
private def d167 : DesubTree := BS 1 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 2) d167 = true := checkDesubTree_branchS_of rfl d167_l0_ok
private def d163_l2 : List DesubTree := d167 :: d163_l3
private theorem d163_l2_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 2 d163_l2 = true := checkDesubChildren_cons_of d167_ok d163_l3_ok
private def d192 : DesubTree := (DR 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 1) d192 = true := rfl
private def d163_l1 : List DesubTree := d192 :: d163_l2
private theorem d163_l1_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 1 d163_l1 = true := checkDesubChildren_cons_of d192_ok d163_l2_ok
private def d193 : DesubTree := (DR 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl st_2596 (A0.setP 0 0) d193 = true := rfl
private def d163_l0 : List DesubTree := d193 :: d163_l1
private theorem d163_l0_ok : checkDesubChildren certSigmaS1Tbl st_2596 A0 0 F 0 d163_l0 = true := checkDesubChildren_cons_of d193_ok d163_l1_ok
private def d163 : DesubTree := BP 0 d163_l0
private theorem d163_ok : checkDesubTree certSigmaS1Tbl st_2596 A0 d163 = true := checkDesubTree_branchP_of rfl d163_l0_ok
private theorem st_2596_ok : ∃ st mv, certSigmaS1Tbl.get 2596 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2596) (mv := MD d163) rfl (checkSigmaMove_desub_of rfl d163_ok)

private def st_2597 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d194_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d194_tl_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 6 d194_tl = true := rfl
private def d195 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d195_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 5) d195 = true := rfl
private def d194_l5 : List DesubTree := d195 :: d194_tl
private theorem d194_l5_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 5 d194_l5 = true := checkDesubChildren_cons_of d195_ok d194_tl_ok
private def d196_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d196_tl_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 7 d196_tl = true := rfl
private def d197_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 629 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 6) 2 F 0 d197_tl = true := rfl
private def d197 : DesubTree := BP 2 d197_tl
private theorem d197_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 6) d197 = true := checkDesubTree_branchP_of rfl d197_tl_ok
private def d196_l6 : List DesubTree := d197 :: d196_tl
private theorem d196_l6_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 6 d196_l6 = true := checkDesubChildren_cons_of d197_ok d196_tl_ok
private def d198 : DesubTree := (DG 1 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 5) d198 = true := rfl
private def d196_l5 : List DesubTree := d198 :: d196_l6
private theorem d196_l5_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 5 d196_l5 = true := checkDesubChildren_cons_of d198_ok d196_l6_ok
private def d199 : DesubTree := (DG 1 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 4) d199 = true := rfl
private def d196_l4 : List DesubTree := d199 :: d196_l5
private theorem d196_l4_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 4 d196_l4 = true := checkDesubChildren_cons_of d199_ok d196_l5_ok
private def d200 : DesubTree := (DG 1 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 3) d200 = true := rfl
private def d196_l3 : List DesubTree := d200 :: d196_l4
private theorem d196_l3_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 3 d196_l3 = true := checkDesubChildren_cons_of d200_ok d196_l4_ok
private def d201 : DesubTree := (DG 1 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 2) d201 = true := rfl
private def d196_l2 : List DesubTree := d201 :: d196_l3
private theorem d196_l2_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 2 d196_l2 = true := checkDesubChildren_cons_of d201_ok d196_l3_ok
private def d202 : DesubTree := (DG 1 0)
private theorem d202_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 1) d202 = true := rfl
private def d196_l1 : List DesubTree := d202 :: d196_l2
private theorem d196_l1_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 1 d196_l1 = true := checkDesubChildren_cons_of d202_ok d196_l2_ok
private def d203 : DesubTree := (DG 1 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 4).setS 1 0) d203 = true := rfl
private def d196_l0 : List DesubTree := d203 :: d196_l1
private theorem d196_l0_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 4) 1 T 0 d196_l0 = true := checkDesubChildren_cons_of d203_ok d196_l1_ok
private def d196 : DesubTree := BS 1 d196_l0
private theorem d196_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 4) d196 = true := checkDesubTree_branchS_of rfl d196_l0_ok
private def d194_l4 : List DesubTree := d196 :: d194_l5
private theorem d194_l4_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 4 d194_l4 = true := checkDesubChildren_cons_of d196_ok d194_l5_ok
private def d204 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d204_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 3) d204 = true := rfl
private def d194_l3 : List DesubTree := d204 :: d194_l4
private theorem d194_l3_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 3 d194_l3 = true := checkDesubChildren_cons_of d204_ok d194_l4_ok
private def d205_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d205_tl_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 5 d205_tl = true := rfl
private def d206 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d206_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 2).setS 1 4) d206 = true := rfl
private def d205_l4 : List DesubTree := d206 :: d205_tl
private theorem d205_l4_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 4 d205_l4 = true := checkDesubChildren_cons_of d206_ok d205_tl_ok
private def d207 : DesubTree := (DG 1 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 2).setS 1 3) d207 = true := rfl
private def d205_l3 : List DesubTree := d207 :: d205_l4
private theorem d205_l3_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 3 d205_l3 = true := checkDesubChildren_cons_of d207_ok d205_l4_ok
private def d208 : DesubTree := (DG 1 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 2).setS 1 2) d208 = true := rfl
private def d205_l2 : List DesubTree := d208 :: d205_l3
private theorem d205_l2_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 2 d205_l2 = true := checkDesubChildren_cons_of d208_ok d205_l3_ok
private def d209 : DesubTree := (DG 1 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 2).setS 1 1) d209 = true := rfl
private def d205_l1 : List DesubTree := d209 :: d205_l2
private theorem d205_l1_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 1 d205_l1 = true := checkDesubChildren_cons_of d209_ok d205_l2_ok
private def d210 : DesubTree := (DG 1 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl st_2597 ((A0.setP 0 2).setS 1 0) d210 = true := rfl
private def d205_l0 : List DesubTree := d210 :: d205_l1
private theorem d205_l0_ok : checkDesubChildren certSigmaS1Tbl st_2597 (A0.setP 0 2) 1 T 0 d205_l0 = true := checkDesubChildren_cons_of d210_ok d205_l1_ok
private def d205 : DesubTree := BS 1 d205_l0
private theorem d205_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 2) d205 = true := checkDesubTree_branchS_of rfl d205_l0_ok
private def d194_l2 : List DesubTree := d205 :: d194_l3
private theorem d194_l2_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 2 d194_l2 = true := checkDesubChildren_cons_of d205_ok d194_l3_ok
private def d211 : DesubTree := (DR 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 1) d211 = true := rfl
private def d194_l1 : List DesubTree := d211 :: d194_l2
private theorem d194_l1_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 1 d194_l1 = true := checkDesubChildren_cons_of d211_ok d194_l2_ok
private def d212 : DesubTree := (DR 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl st_2597 (A0.setP 0 0) d212 = true := rfl
private def d194_l0 : List DesubTree := d212 :: d194_l1
private theorem d194_l0_ok : checkDesubChildren certSigmaS1Tbl st_2597 A0 0 F 0 d194_l0 = true := checkDesubChildren_cons_of d212_ok d194_l1_ok
private def d194 : DesubTree := BP 0 d194_l0
private theorem d194_ok : checkDesubTree certSigmaS1Tbl st_2597 A0 d194 = true := checkDesubTree_branchP_of rfl d194_l0_ok
private theorem st_2597_ok : ∃ st mv, certSigmaS1Tbl.get 2597 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2597) (mv := MD d194) rfl (checkSigmaMove_desub_of rfl d194_ok)

private def st_2598 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d213_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d213_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 6 d213_tl = true := rfl
private def d214 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d214_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 5) d214 = true := rfl
private def d213_l5 : List DesubTree := d214 :: d213_tl
private theorem d213_l5_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 5 d213_l5 = true := checkDesubChildren_cons_of d214_ok d213_tl_ok
private def d215 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d215_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 4) d215 = true := rfl
private def d213_l4 : List DesubTree := d215 :: d213_l5
private theorem d213_l4_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 4 d213_l4 = true := checkDesubChildren_cons_of d215_ok d213_l5_ok
private def d216 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d216_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 3) d216 = true := rfl
private def d213_l3 : List DesubTree := d216 :: d213_l4
private theorem d213_l3_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 3 d213_l3 = true := checkDesubChildren_cons_of d216_ok d213_l4_ok
private def d217_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d217_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 8 d217_tl = true := rfl
private def d218_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 7) 2 F 3 d218_tl = true := rfl
private def d219_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 627 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 628 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d219_tl = true := rfl
private def d220 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 627 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d220_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d220 = true := rfl
private def d219_l4 : List DesubTree := d220 :: d219_tl
private theorem d219_l4_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d219_l4 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d221 : DesubTree := (DG 0 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d221 = true := rfl
private def d219_l3 : List DesubTree := d221 :: d219_l4
private theorem d219_l3_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d219_l3 = true := checkDesubChildren_cons_of d221_ok d219_l4_ok
private def d222 : DesubTree := (DG 0 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d222 = true := rfl
private def d219_l2 : List DesubTree := d222 :: d219_l3
private theorem d219_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d219_l2 = true := checkDesubChildren_cons_of d222_ok d219_l3_ok
private def d223 : DesubTree := (DG 0 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d223 = true := rfl
private def d219_l1 : List DesubTree := d223 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d219_l1 = true := checkDesubChildren_cons_of d223_ok d219_l2_ok
private def d224 : DesubTree := (DG 0 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d224 = true := rfl
private def d219_l0 : List DesubTree := d224 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d219_l0 = true := checkDesubChildren_cons_of d224_ok d219_l1_ok
private def d219 : DesubTree := BS 0 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 2) d219 = true := checkDesubTree_branchS_of rfl d219_l0_ok
private def d218_l2 : List DesubTree := d219 :: d218_tl
private theorem d218_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 7) 2 F 2 d218_l2 = true := checkDesubChildren_cons_of d219_ok d218_tl_ok
private def d225 : DesubTree := (DG 5 1)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 1) d225 = true := rfl
private def d218_l1 : List DesubTree := d225 :: d218_l2
private theorem d218_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 7) 2 F 1 d218_l1 = true := checkDesubChildren_cons_of d225_ok d218_l2_ok
private def d226 : DesubTree := (DG 5 1)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 7).setP 2 0) d226 = true := rfl
private def d218_l0 : List DesubTree := d226 :: d218_l1
private theorem d218_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 7) 2 F 0 d218_l0 = true := checkDesubChildren_cons_of d226_ok d218_l1_ok
private def d218 : DesubTree := BP 2 d218_l0
private theorem d218_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 7) d218 = true := checkDesubTree_branchP_of rfl d218_l0_ok
private def d217_l7 : List DesubTree := d218 :: d217_tl
private theorem d217_l7_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 7 d217_l7 = true := checkDesubChildren_cons_of d218_ok d217_tl_ok
private def d227 : DesubTree := (DG 1 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 6) d227 = true := rfl
private def d217_l6 : List DesubTree := d227 :: d217_l7
private theorem d217_l6_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 6 d217_l6 = true := checkDesubChildren_cons_of d227_ok d217_l7_ok
private def d228 : DesubTree := (DG 1 0)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 5) d228 = true := rfl
private def d217_l5 : List DesubTree := d228 :: d217_l6
private theorem d217_l5_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 5 d217_l5 = true := checkDesubChildren_cons_of d228_ok d217_l6_ok
private def d229_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d229_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 4) 2 F 3 d229_tl = true := rfl
private def d230_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 626 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 627 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d230_tl_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d230_tl = true := rfl
private def d231 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 625 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 626 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d231 = true := rfl
private def d230_l4 : List DesubTree := d231 :: d230_tl
private theorem d230_l4_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d230_l4 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d232 = true := rfl
private def d230_l3 : List DesubTree := d232 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d230_l3 = true := checkDesubChildren_cons_of d232_ok d230_l4_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d233 = true := rfl
private def d230_l2 : List DesubTree := d233 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d230_l2 = true := checkDesubChildren_cons_of d233_ok d230_l3_ok
private def d234 : DesubTree := (DG 0 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d234 = true := rfl
private def d230_l1 : List DesubTree := d234 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d230_l1 = true := checkDesubChildren_cons_of d234_ok d230_l2_ok
private def d235 : DesubTree := (DG 0 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl st_2598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d235 = true := rfl
private def d230_l0 : List DesubTree := d235 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d230_l0 = true := checkDesubChildren_cons_of d235_ok d230_l1_ok
private def d230 : DesubTree := BS 0 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 2) d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def d229_l2 : List DesubTree := d230 :: d229_tl
private theorem d229_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 4) 2 F 2 d229_l2 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d236 : DesubTree := (DG 5 1)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 1) d236 = true := rfl
private def d229_l1 : List DesubTree := d236 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 4) 2 F 1 d229_l1 = true := checkDesubChildren_cons_of d236_ok d229_l2_ok
private def d237 : DesubTree := (DG 5 1)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl st_2598 (((A0.setP 0 2).setS 1 4).setP 2 0) d237 = true := rfl
private def d229_l0 : List DesubTree := d237 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 4) 2 F 0 d229_l0 = true := checkDesubChildren_cons_of d237_ok d229_l1_ok
private def d229 : DesubTree := BP 2 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 4) d229 = true := checkDesubTree_branchP_of rfl d229_l0_ok
private def d217_l4 : List DesubTree := d229 :: d217_l5
private theorem d217_l4_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 4 d217_l4 = true := checkDesubChildren_cons_of d229_ok d217_l5_ok
private def d238 : DesubTree := (DG 1 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 3) d238 = true := rfl
private def d217_l3 : List DesubTree := d238 :: d217_l4
private theorem d217_l3_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 3 d217_l3 = true := checkDesubChildren_cons_of d238_ok d217_l4_ok
private def d239 : DesubTree := (DG 1 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 2) d239 = true := rfl
private def d217_l2 : List DesubTree := d239 :: d217_l3
private theorem d217_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 2 d217_l2 = true := checkDesubChildren_cons_of d239_ok d217_l3_ok
private def d240 : DesubTree := (DG 1 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 1) d240 = true := rfl
private def d217_l1 : List DesubTree := d240 :: d217_l2
private theorem d217_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 1 d217_l1 = true := checkDesubChildren_cons_of d240_ok d217_l2_ok
private def d241 : DesubTree := (DG 1 0)
private theorem d241_ok : checkDesubTree certSigmaS1Tbl st_2598 ((A0.setP 0 2).setS 1 0) d241 = true := rfl
private def d217_l0 : List DesubTree := d241 :: d217_l1
private theorem d217_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 (A0.setP 0 2) 1 T 0 d217_l0 = true := checkDesubChildren_cons_of d241_ok d217_l1_ok
private def d217 : DesubTree := BS 1 d217_l0
private theorem d217_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 2) d217 = true := checkDesubTree_branchS_of rfl d217_l0_ok
private def d213_l2 : List DesubTree := d217 :: d213_l3
private theorem d213_l2_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 2 d213_l2 = true := checkDesubChildren_cons_of d217_ok d213_l3_ok
private def d242 : DesubTree := (DR 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 1) d242 = true := rfl
private def d213_l1 : List DesubTree := d242 :: d213_l2
private theorem d213_l1_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 1 d213_l1 = true := checkDesubChildren_cons_of d242_ok d213_l2_ok
private def d243 : DesubTree := (DR 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl st_2598 (A0.setP 0 0) d243 = true := rfl
private def d213_l0 : List DesubTree := d243 :: d213_l1
private theorem d213_l0_ok : checkDesubChildren certSigmaS1Tbl st_2598 A0 0 F 0 d213_l0 = true := checkDesubChildren_cons_of d243_ok d213_l1_ok
private def d213 : DesubTree := BP 0 d213_l0
private theorem d213_ok : checkDesubTree certSigmaS1Tbl st_2598 A0 d213 = true := checkDesubTree_branchP_of rfl d213_l0_ok
private theorem st_2598_ok : ∃ st mv, certSigmaS1Tbl.get 2598 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2598) (mv := MD d213) rfl (checkSigmaMove_desub_of rfl d213_ok)

private def st_2599 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d244_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d244_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 6 d244_tl = true := rfl
private def d245 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d245_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 5) d245 = true := rfl
private def d244_l5 : List DesubTree := d245 :: d244_tl
private theorem d244_l5_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 5 d244_l5 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d246 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d246_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 4) d246 = true := rfl
private def d244_l4 : List DesubTree := d246 :: d244_l5
private theorem d244_l4_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 4 d244_l4 = true := checkDesubChildren_cons_of d246_ok d244_l5_ok
private def d247 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 3) d247 = true := rfl
private def d244_l3 : List DesubTree := d247 :: d244_l4
private theorem d244_l3_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 3 d244_l3 = true := checkDesubChildren_cons_of d247_ok d244_l4_ok
private def d248_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 8 d248_tl = true := rfl
private def d249_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d249_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 7) 2 F 3 d249_tl = true := rfl
private def d250_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2671 2 0 1 0 [8,6,7,2,0,1,5,3,4])),(DG 2 0),(DG 2 0),(DN (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d250_tl = true := rfl
private def d251 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 0 2 1 0 [0,2,1,6,8,7,3,5,4])),(DG 2 0),(DG 2 0),(DN (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d251_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d251 = true := rfl
private def d250_l4 : List DesubTree := d251 :: d250_tl
private theorem d250_l4_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d250_l4 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d252 : DesubTree := (DG 0 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d252 = true := rfl
private def d250_l3 : List DesubTree := d252 :: d250_l4
private theorem d250_l3_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d250_l3 = true := checkDesubChildren_cons_of d252_ok d250_l4_ok
private def d253 : DesubTree := (DG 0 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d253 = true := rfl
private def d250_l2 : List DesubTree := d253 :: d250_l3
private theorem d250_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d250_l2 = true := checkDesubChildren_cons_of d253_ok d250_l3_ok
private def d254 : DesubTree := (DG 0 0)
private theorem d254_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d254 = true := rfl
private def d250_l1 : List DesubTree := d254 :: d250_l2
private theorem d250_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d250_l1 = true := checkDesubChildren_cons_of d254_ok d250_l2_ok
private def d255 : DesubTree := (DG 0 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d255 = true := rfl
private def d250_l0 : List DesubTree := d255 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d250_l0 = true := checkDesubChildren_cons_of d255_ok d250_l1_ok
private def d250 : DesubTree := BS 0 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 2) d250 = true := checkDesubTree_branchS_of rfl d250_l0_ok
private def d249_l2 : List DesubTree := d250 :: d249_tl
private theorem d249_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 7) 2 F 2 d249_l2 = true := checkDesubChildren_cons_of d250_ok d249_tl_ok
private def d256 : DesubTree := (DG 5 1)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 1) d256 = true := rfl
private def d249_l1 : List DesubTree := d256 :: d249_l2
private theorem d249_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 7) 2 F 1 d249_l1 = true := checkDesubChildren_cons_of d256_ok d249_l2_ok
private def d257 : DesubTree := (DG 5 1)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 7).setP 2 0) d257 = true := rfl
private def d249_l0 : List DesubTree := d257 :: d249_l1
private theorem d249_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 7) 2 F 0 d249_l0 = true := checkDesubChildren_cons_of d257_ok d249_l1_ok
private def d249 : DesubTree := BP 2 d249_l0
private theorem d249_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 7) d249 = true := checkDesubTree_branchP_of rfl d249_l0_ok
private def d248_l7 : List DesubTree := d249 :: d248_tl
private theorem d248_l7_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 7 d248_l7 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d258 : DesubTree := (DG 1 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 6) d258 = true := rfl
private def d248_l6 : List DesubTree := d258 :: d248_l7
private theorem d248_l6_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 6 d248_l6 = true := checkDesubChildren_cons_of d258_ok d248_l7_ok
private def d259 : DesubTree := (DG 1 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 5) d259 = true := rfl
private def d248_l5 : List DesubTree := d259 :: d248_l6
private theorem d248_l5_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 5 d248_l5 = true := checkDesubChildren_cons_of d259_ok d248_l6_ok
private def d260_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 4) 2 F 3 d260_tl = true := rfl
private def d261_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2670 1 2 0 0 [4,5,3,7,8,6,1,2,0])),(DG 2 0),(DG 2 0),(DN (SW 2671 1 0 2 0 [4,3,5,1,0,2,7,6,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d261_tl_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d261_tl = true := rfl
private def d262 : DesubTree := (BP 1 [(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DN (SW 2670 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d262 = true := rfl
private def d261_l4 : List DesubTree := d262 :: d261_tl
private theorem d261_l4_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d261_l4 = true := checkDesubChildren_cons_of d262_ok d261_tl_ok
private def d263 : DesubTree := (DG 0 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d263 = true := rfl
private def d261_l3 : List DesubTree := d263 :: d261_l4
private theorem d261_l3_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d261_l3 = true := checkDesubChildren_cons_of d263_ok d261_l4_ok
private def d264 : DesubTree := (DG 0 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d264 = true := rfl
private def d261_l2 : List DesubTree := d264 :: d261_l3
private theorem d261_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d261_l2 = true := checkDesubChildren_cons_of d264_ok d261_l3_ok
private def d265 : DesubTree := (DG 0 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d265 = true := rfl
private def d261_l1 : List DesubTree := d265 :: d261_l2
private theorem d261_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d261_l1 = true := checkDesubChildren_cons_of d265_ok d261_l2_ok
private def d266 : DesubTree := (DG 0 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl st_2599 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d266 = true := rfl
private def d261_l0 : List DesubTree := d266 :: d261_l1
private theorem d261_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d261_l0 = true := checkDesubChildren_cons_of d266_ok d261_l1_ok
private def d261 : DesubTree := BS 0 d261_l0
private theorem d261_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 2) d261 = true := checkDesubTree_branchS_of rfl d261_l0_ok
private def d260_l2 : List DesubTree := d261 :: d260_tl
private theorem d260_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 4) 2 F 2 d260_l2 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d267 : DesubTree := (DG 5 1)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 1) d267 = true := rfl
private def d260_l1 : List DesubTree := d267 :: d260_l2
private theorem d260_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 4) 2 F 1 d260_l1 = true := checkDesubChildren_cons_of d267_ok d260_l2_ok
private def d268 : DesubTree := (DG 5 1)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl st_2599 (((A0.setP 0 2).setS 1 4).setP 2 0) d268 = true := rfl
private def d260_l0 : List DesubTree := d268 :: d260_l1
private theorem d260_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 4) 2 F 0 d260_l0 = true := checkDesubChildren_cons_of d268_ok d260_l1_ok
private def d260 : DesubTree := BP 2 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 4) d260 = true := checkDesubTree_branchP_of rfl d260_l0_ok
private def d248_l4 : List DesubTree := d260 :: d248_l5
private theorem d248_l4_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 4 d248_l4 = true := checkDesubChildren_cons_of d260_ok d248_l5_ok
private def d269 : DesubTree := (DG 1 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 3) d269 = true := rfl
private def d248_l3 : List DesubTree := d269 :: d248_l4
private theorem d248_l3_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 3 d248_l3 = true := checkDesubChildren_cons_of d269_ok d248_l4_ok
private def d270 : DesubTree := (DG 1 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 2) d270 = true := rfl
private def d248_l2 : List DesubTree := d270 :: d248_l3
private theorem d248_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 2 d248_l2 = true := checkDesubChildren_cons_of d270_ok d248_l3_ok
private def d271 : DesubTree := (DG 1 0)
private theorem d271_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 1) d271 = true := rfl
private def d248_l1 : List DesubTree := d271 :: d248_l2
private theorem d248_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 1 d248_l1 = true := checkDesubChildren_cons_of d271_ok d248_l2_ok
private def d272 : DesubTree := (DG 1 0)
private theorem d272_ok : checkDesubTree certSigmaS1Tbl st_2599 ((A0.setP 0 2).setS 1 0) d272 = true := rfl
private def d248_l0 : List DesubTree := d272 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 (A0.setP 0 2) 1 T 0 d248_l0 = true := checkDesubChildren_cons_of d272_ok d248_l1_ok
private def d248 : DesubTree := BS 1 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 2) d248 = true := checkDesubTree_branchS_of rfl d248_l0_ok
private def d244_l2 : List DesubTree := d248 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 2 d244_l2 = true := checkDesubChildren_cons_of d248_ok d244_l3_ok
private def d273 : DesubTree := (DR 0)
private theorem d273_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 1) d273 = true := rfl
private def d244_l1 : List DesubTree := d273 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 1 d244_l1 = true := checkDesubChildren_cons_of d273_ok d244_l2_ok
private def d274 : DesubTree := (DR 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl st_2599 (A0.setP 0 0) d274 = true := rfl
private def d244_l0 : List DesubTree := d274 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS1Tbl st_2599 A0 0 F 0 d244_l0 = true := checkDesubChildren_cons_of d274_ok d244_l1_ok
private def d244 : DesubTree := BP 0 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS1Tbl st_2599 A0 d244 = true := checkDesubTree_branchP_of rfl d244_l0_ok
private theorem st_2599_ok : ∃ st mv, certSigmaS1Tbl.get 2599 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2599) (mv := MD d244) rfl (checkSigmaMove_desub_of rfl d244_ok)

private def st_2600 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d275_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d275_tl_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 6 d275_tl = true := rfl
private def d276 : DesubTree := (BS 1 [(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d276_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 5) d276 = true := rfl
private def d275_l5 : List DesubTree := d276 :: d275_tl
private theorem d275_l5_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 5 d275_l5 = true := checkDesubChildren_cons_of d276_ok d275_tl_ok
private def d277_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d277_tl_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 7 d277_tl = true := rfl
private def d278_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 2716 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d278_tl_ok : checkDesubChildren certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 6) 2 F 0 d278_tl = true := rfl
private def d278 : DesubTree := BP 2 d278_tl
private theorem d278_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 6) d278 = true := checkDesubTree_branchP_of rfl d278_tl_ok
private def d277_l6 : List DesubTree := d278 :: d277_tl
private theorem d277_l6_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 6 d277_l6 = true := checkDesubChildren_cons_of d278_ok d277_tl_ok
private def d279 : DesubTree := (DG 1 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 5) d279 = true := rfl
private def d277_l5 : List DesubTree := d279 :: d277_l6
private theorem d277_l5_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 5 d277_l5 = true := checkDesubChildren_cons_of d279_ok d277_l6_ok
private def d280 : DesubTree := (DG 1 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 4) d280 = true := rfl
private def d277_l4 : List DesubTree := d280 :: d277_l5
private theorem d277_l4_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 4 d277_l4 = true := checkDesubChildren_cons_of d280_ok d277_l5_ok
private def d281 : DesubTree := (DG 1 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 3) d281 = true := rfl
private def d277_l3 : List DesubTree := d281 :: d277_l4
private theorem d277_l3_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 3 d277_l3 = true := checkDesubChildren_cons_of d281_ok d277_l4_ok
private def d282 : DesubTree := (DG 1 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 2) d282 = true := rfl
private def d277_l2 : List DesubTree := d282 :: d277_l3
private theorem d277_l2_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 2 d277_l2 = true := checkDesubChildren_cons_of d282_ok d277_l3_ok
private def d283 : DesubTree := (DG 1 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 1) d283 = true := rfl
private def d277_l1 : List DesubTree := d283 :: d277_l2
private theorem d277_l1_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 1 d277_l1 = true := checkDesubChildren_cons_of d283_ok d277_l2_ok
private def d284 : DesubTree := (DG 1 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 4).setS 1 0) d284 = true := rfl
private def d277_l0 : List DesubTree := d284 :: d277_l1
private theorem d277_l0_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 4) 1 T 0 d277_l0 = true := checkDesubChildren_cons_of d284_ok d277_l1_ok
private def d277 : DesubTree := BS 1 d277_l0
private theorem d277_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 4) d277 = true := checkDesubTree_branchS_of rfl d277_l0_ok
private def d275_l4 : List DesubTree := d277 :: d275_l5
private theorem d275_l4_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 4 d275_l4 = true := checkDesubChildren_cons_of d277_ok d275_l5_ok
private def d285 : DesubTree := (BS 1 [(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d285_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 3) d285 = true := rfl
private def d275_l3 : List DesubTree := d285 :: d275_l4
private theorem d275_l3_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 3 d275_l3 = true := checkDesubChildren_cons_of d285_ok d275_l4_ok
private def d286_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 5 d286_tl = true := rfl
private def d287 : DesubTree := (BP 2 [(DG 5 1),(DG 5 1),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])
private theorem d287_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 2).setS 1 4) d287 = true := rfl
private def d286_l4 : List DesubTree := d287 :: d286_tl
private theorem d286_l4_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 4 d286_l4 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d288 : DesubTree := (DG 1 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 2).setS 1 3) d288 = true := rfl
private def d286_l3 : List DesubTree := d288 :: d286_l4
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 3 d286_l3 = true := checkDesubChildren_cons_of d288_ok d286_l4_ok
private def d289 : DesubTree := (DG 1 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 2).setS 1 2) d289 = true := rfl
private def d286_l2 : List DesubTree := d289 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 2 d286_l2 = true := checkDesubChildren_cons_of d289_ok d286_l3_ok
private def d290 : DesubTree := (DG 1 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 2).setS 1 1) d290 = true := rfl
private def d286_l1 : List DesubTree := d290 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 1 d286_l1 = true := checkDesubChildren_cons_of d290_ok d286_l2_ok
private def d291 : DesubTree := (DG 1 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl st_2600 ((A0.setP 0 2).setS 1 0) d291 = true := rfl
private def d286_l0 : List DesubTree := d291 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl st_2600 (A0.setP 0 2) 1 T 0 d286_l0 = true := checkDesubChildren_cons_of d291_ok d286_l1_ok
private def d286 : DesubTree := BS 1 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 2) d286 = true := checkDesubTree_branchS_of rfl d286_l0_ok
private def d275_l2 : List DesubTree := d286 :: d275_l3
private theorem d275_l2_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 2 d275_l2 = true := checkDesubChildren_cons_of d286_ok d275_l3_ok
private def d292 : DesubTree := (DR 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 1) d292 = true := rfl
private def d275_l1 : List DesubTree := d292 :: d275_l2
private theorem d275_l1_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 1 d275_l1 = true := checkDesubChildren_cons_of d292_ok d275_l2_ok
private def d293 : DesubTree := (DR 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl st_2600 (A0.setP 0 0) d293 = true := rfl
private def d275_l0 : List DesubTree := d293 :: d275_l1
private theorem d275_l0_ok : checkDesubChildren certSigmaS1Tbl st_2600 A0 0 F 0 d275_l0 = true := checkDesubChildren_cons_of d293_ok d275_l1_ok
private def d275 : DesubTree := BP 0 d275_l0
private theorem d275_ok : checkDesubTree certSigmaS1Tbl st_2600 A0 d275 = true := checkDesubTree_branchP_of rfl d275_l0_ok
private theorem st_2600_ok : ∃ st mv, certSigmaS1Tbl.get 2600 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2600) (mv := MD d275) rfl (checkSigmaMove_desub_of rfl d275_ok)

private def st_2601 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T])] 7)
private def d294_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d294_tl_ok : checkDesubChildren certSigmaS1Tbl st_2601 A0 0 T 2 d294_tl = true := rfl
private def d295_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl st_2601 (A0.setS 0 1) 1 F 4 d295_tl = true := rfl
private def d296_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 638 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS1Tbl st_2601 ((A0.setS 0 1).setP 1 3) 1 T 0 d296_tl = true := rfl
private def d296 : DesubTree := BS 1 d296_tl
private theorem d296_ok : checkDesubTree certSigmaS1Tbl st_2601 ((A0.setS 0 1).setP 1 3) d296 = true := checkDesubTree_branchS_of rfl d296_tl_ok
private def d295_l3 : List DesubTree := d296 :: d295_tl
private theorem d295_l3_ok : checkDesubChildren certSigmaS1Tbl st_2601 (A0.setS 0 1) 1 F 3 d295_l3 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d297 : DesubTree := (DG 2 1)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl st_2601 ((A0.setS 0 1).setP 1 2) d297 = true := rfl
private def d295_l2 : List DesubTree := d297 :: d295_l3
private theorem d295_l2_ok : checkDesubChildren certSigmaS1Tbl st_2601 (A0.setS 0 1) 1 F 2 d295_l2 = true := checkDesubChildren_cons_of d297_ok d295_l3_ok
private def d298 : DesubTree := (DG 2 1)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl st_2601 ((A0.setS 0 1).setP 1 1) d298 = true := rfl
private def d295_l1 : List DesubTree := d298 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS1Tbl st_2601 (A0.setS 0 1) 1 F 1 d295_l1 = true := checkDesubChildren_cons_of d298_ok d295_l2_ok
private def d299 : DesubTree := (DG 2 1)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl st_2601 ((A0.setS 0 1).setP 1 0) d299 = true := rfl
private def d295_l0 : List DesubTree := d299 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl st_2601 (A0.setS 0 1) 1 F 0 d295_l0 = true := checkDesubChildren_cons_of d299_ok d295_l1_ok
private def d295 : DesubTree := BP 1 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl st_2601 (A0.setS 0 1) d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private def d294_l1 : List DesubTree := d295 :: d294_tl
private theorem d294_l1_ok : checkDesubChildren certSigmaS1Tbl st_2601 A0 0 T 1 d294_l1 = true := checkDesubChildren_cons_of d295_ok d294_tl_ok
private def d300 : DesubTree := (DL 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl st_2601 (A0.setS 0 0) d300 = true := rfl
private def d294_l0 : List DesubTree := d300 :: d294_l1
private theorem d294_l0_ok : checkDesubChildren certSigmaS1Tbl st_2601 A0 0 T 0 d294_l0 = true := checkDesubChildren_cons_of d300_ok d294_l1_ok
private def d294 : DesubTree := BS 0 d294_l0
private theorem d294_ok : checkDesubTree certSigmaS1Tbl st_2601 A0 d294 = true := checkDesubTree_branchS_of rfl d294_l0_ok
private theorem st_2601_ok : ∃ st mv, certSigmaS1Tbl.get 2601 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2601) (mv := MD d294) rfl (checkSigmaMove_desub_of rfl d294_ok)

private def st_2602 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T])] 7)
private def d301_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d301_tl_ok : checkDesubChildren certSigmaS1Tbl st_2602 A0 0 T 2 d301_tl = true := rfl
private def d302_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl st_2602 (A0.setS 0 1) 1 F 4 d302_tl = true := rfl
private def d303_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS1Tbl st_2602 ((A0.setS 0 1).setP 1 3) 1 T 0 d303_tl = true := rfl
private def d303 : DesubTree := BS 1 d303_tl
private theorem d303_ok : checkDesubTree certSigmaS1Tbl st_2602 ((A0.setS 0 1).setP 1 3) d303 = true := checkDesubTree_branchS_of rfl d303_tl_ok
private def d302_l3 : List DesubTree := d303 :: d302_tl
private theorem d302_l3_ok : checkDesubChildren certSigmaS1Tbl st_2602 (A0.setS 0 1) 1 F 3 d302_l3 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d304 : DesubTree := (DG 2 1)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl st_2602 ((A0.setS 0 1).setP 1 2) d304 = true := rfl
private def d302_l2 : List DesubTree := d304 :: d302_l3
private theorem d302_l2_ok : checkDesubChildren certSigmaS1Tbl st_2602 (A0.setS 0 1) 1 F 2 d302_l2 = true := checkDesubChildren_cons_of d304_ok d302_l3_ok
private def d305 : DesubTree := (DG 2 1)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl st_2602 ((A0.setS 0 1).setP 1 1) d305 = true := rfl
private def d302_l1 : List DesubTree := d305 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS1Tbl st_2602 (A0.setS 0 1) 1 F 1 d302_l1 = true := checkDesubChildren_cons_of d305_ok d302_l2_ok
private def d306 : DesubTree := (DG 2 1)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl st_2602 ((A0.setS 0 1).setP 1 0) d306 = true := rfl
private def d302_l0 : List DesubTree := d306 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl st_2602 (A0.setS 0 1) 1 F 0 d302_l0 = true := checkDesubChildren_cons_of d306_ok d302_l1_ok
private def d302 : DesubTree := BP 1 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl st_2602 (A0.setS 0 1) d302 = true := checkDesubTree_branchP_of rfl d302_l0_ok
private def d301_l1 : List DesubTree := d302 :: d301_tl
private theorem d301_l1_ok : checkDesubChildren certSigmaS1Tbl st_2602 A0 0 T 1 d301_l1 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl st_2602 (A0.setS 0 0) d307 = true := rfl
private def d301_l0 : List DesubTree := d307 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS1Tbl st_2602 A0 0 T 0 d301_l0 = true := checkDesubChildren_cons_of d307_ok d301_l1_ok
private def d301 : DesubTree := BS 0 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS1Tbl st_2602 A0 d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private theorem st_2602_ok : ∃ st mv, certSigmaS1Tbl.get 2602 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2602) (mv := MD d301) rfl (checkSigmaMove_desub_of rfl d301_ok)

private def st_2603 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T])] 7)
private def d308_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d308_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 A0 0 T 1 d308_tl = true := rfl
private def d309_tl : List DesubTree := []
private theorem d309_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 9 d309_tl = true := rfl
private def d310_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d310_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 8) 1 T 1 d310_tl = true := rfl
private def d311_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 673 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 674 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d311_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d311_tl = true := rfl
private def d312 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d312_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d312 = true := rfl
private def d311_l5 : List DesubTree := d312 :: d311_tl
private theorem d311_l5_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d311_l5 = true := checkDesubChildren_cons_of d312_ok d311_tl_ok
private def d313 : DesubTree := (DR 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d313 = true := rfl
private def d311_l4 : List DesubTree := d313 :: d311_l5
private theorem d311_l4_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d311_l4 = true := checkDesubChildren_cons_of d313_ok d311_l5_ok
private def d314 : DesubTree := (DR 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d314 = true := rfl
private def d311_l3 : List DesubTree := d314 :: d311_l4
private theorem d311_l3_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d311_l3 = true := checkDesubChildren_cons_of d314_ok d311_l4_ok
private def d315 : DesubTree := (DR 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d315 = true := rfl
private def d311_l2 : List DesubTree := d315 :: d311_l3
private theorem d311_l2_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d311_l2 = true := checkDesubChildren_cons_of d315_ok d311_l3_ok
private def d316 : DesubTree := (DR 0)
private theorem d316_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d316 = true := rfl
private def d311_l1 : List DesubTree := d316 :: d311_l2
private theorem d311_l1_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d311_l1 = true := checkDesubChildren_cons_of d316_ok d311_l2_ok
private def d317 : DesubTree := (DR 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d317 = true := rfl
private def d311_l0 : List DesubTree := d317 :: d311_l1
private theorem d311_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d311_l0 = true := checkDesubChildren_cons_of d317_ok d311_l1_ok
private def d311 : DesubTree := BP 0 d311_l0
private theorem d311_ok : checkDesubTree certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 8).setS 1 0) d311 = true := checkDesubTree_branchP_of rfl d311_l0_ok
private def d310_l0 : List DesubTree := d311 :: d310_tl
private theorem d310_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 8) 1 T 0 d310_l0 = true := checkDesubChildren_cons_of d311_ok d310_tl_ok
private def d310 : DesubTree := BS 1 d310_l0
private theorem d310_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 8) d310 = true := checkDesubTree_branchS_of rfl d310_l0_ok
private def d309_l8 : List DesubTree := d310 :: d309_tl
private theorem d309_l8_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 8 d309_l8 = true := checkDesubChildren_cons_of d310_ok d309_tl_ok
private def d318 : DesubTree := (DG 2 1)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 7) d318 = true := rfl
private def d309_l7 : List DesubTree := d318 :: d309_l8
private theorem d309_l7_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 7 d309_l7 = true := checkDesubChildren_cons_of d318_ok d309_l8_ok
private def d319 : DesubTree := (DG 2 1)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 6) d319 = true := rfl
private def d309_l6 : List DesubTree := d319 :: d309_l7
private theorem d309_l6_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 6 d309_l6 = true := checkDesubChildren_cons_of d319_ok d309_l7_ok
private def d320_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d320_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 5) 1 T 1 d320_tl = true := rfl
private def d321_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 671 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 672 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d321_tl_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d321_tl = true := rfl
private def d322 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 670 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d322 = true := rfl
private def d321_l5 : List DesubTree := d322 :: d321_tl
private theorem d321_l5_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d321_l5 = true := checkDesubChildren_cons_of d322_ok d321_tl_ok
private def d323 : DesubTree := (DR 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d323 = true := rfl
private def d321_l4 : List DesubTree := d323 :: d321_l5
private theorem d321_l4_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d321_l4 = true := checkDesubChildren_cons_of d323_ok d321_l5_ok
private def d324 : DesubTree := (DR 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d324 = true := rfl
private def d321_l3 : List DesubTree := d324 :: d321_l4
private theorem d321_l3_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d321_l3 = true := checkDesubChildren_cons_of d324_ok d321_l4_ok
private def d325 : DesubTree := (DR 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d325 = true := rfl
private def d321_l2 : List DesubTree := d325 :: d321_l3
private theorem d321_l2_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d321_l2 = true := checkDesubChildren_cons_of d325_ok d321_l3_ok
private def d326 : DesubTree := (DR 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d326 = true := rfl
private def d321_l1 : List DesubTree := d326 :: d321_l2
private theorem d321_l1_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d321_l1 = true := checkDesubChildren_cons_of d326_ok d321_l2_ok
private def d327 : DesubTree := (DR 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl st_2603 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d327 = true := rfl
private def d321_l0 : List DesubTree := d327 :: d321_l1
private theorem d321_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d321_l0 = true := checkDesubChildren_cons_of d327_ok d321_l1_ok
private def d321 : DesubTree := BP 0 d321_l0
private theorem d321_ok : checkDesubTree certSigmaS1Tbl st_2603 (((A0.setS 0 0).setP 1 5).setS 1 0) d321 = true := checkDesubTree_branchP_of rfl d321_l0_ok
private def d320_l0 : List DesubTree := d321 :: d320_tl
private theorem d320_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 5) 1 T 0 d320_l0 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d320 : DesubTree := BS 1 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 5) d320 = true := checkDesubTree_branchS_of rfl d320_l0_ok
private def d309_l5 : List DesubTree := d320 :: d309_l6
private theorem d309_l5_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 5 d309_l5 = true := checkDesubChildren_cons_of d320_ok d309_l6_ok
private def d328 : DesubTree := (DG 2 1)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 4) d328 = true := rfl
private def d309_l4 : List DesubTree := d328 :: d309_l5
private theorem d309_l4_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 4 d309_l4 = true := checkDesubChildren_cons_of d328_ok d309_l5_ok
private def d329 : DesubTree := (DG 2 1)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 3) d329 = true := rfl
private def d309_l3 : List DesubTree := d329 :: d309_l4
private theorem d309_l3_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 3 d309_l3 = true := checkDesubChildren_cons_of d329_ok d309_l4_ok
private def d330 : DesubTree := (DG 2 1)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 2) d330 = true := rfl
private def d309_l2 : List DesubTree := d330 :: d309_l3
private theorem d309_l2_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 2 d309_l2 = true := checkDesubChildren_cons_of d330_ok d309_l3_ok
private def d331 : DesubTree := (DG 2 1)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 1) d331 = true := rfl
private def d309_l1 : List DesubTree := d331 :: d309_l2
private theorem d309_l1_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 1 d309_l1 = true := checkDesubChildren_cons_of d331_ok d309_l2_ok
private def d332 : DesubTree := (DG 2 1)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl st_2603 ((A0.setS 0 0).setP 1 0) d332 = true := rfl
private def d309_l0 : List DesubTree := d332 :: d309_l1
private theorem d309_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 (A0.setS 0 0) 1 F 0 d309_l0 = true := checkDesubChildren_cons_of d332_ok d309_l1_ok
private def d309 : DesubTree := BP 1 d309_l0
private theorem d309_ok : checkDesubTree certSigmaS1Tbl st_2603 (A0.setS 0 0) d309 = true := checkDesubTree_branchP_of rfl d309_l0_ok
private def d308_l0 : List DesubTree := d309 :: d308_tl
private theorem d308_l0_ok : checkDesubChildren certSigmaS1Tbl st_2603 A0 0 T 0 d308_l0 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d308 : DesubTree := BS 0 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS1Tbl st_2603 A0 d308 = true := checkDesubTree_branchS_of rfl d308_l0_ok
private theorem st_2603_ok : ∃ st mv, certSigmaS1Tbl.get 2603 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2603) (mv := MD d308) rfl (checkSigmaMove_desub_of rfl d308_ok)

private def st_2604 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d333_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d333_tl_ok : checkDesubChildren certSigmaS1Tbl st_2604 A0 0 T 1 d333_tl = true := rfl
private def d334_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2721 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2722 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d334_tl_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 6 d334_tl = true := rfl
private def d335 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2721 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d335_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 5) d335 = true := rfl
private def d334_l5 : List DesubTree := d335 :: d334_tl
private theorem d334_l5_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 5 d334_l5 = true := checkDesubChildren_cons_of d335_ok d334_tl_ok
private def d336 : DesubTree := (DR 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 4) d336 = true := rfl
private def d334_l4 : List DesubTree := d336 :: d334_l5
private theorem d334_l4_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 4 d334_l4 = true := checkDesubChildren_cons_of d336_ok d334_l5_ok
private def d337 : DesubTree := (DR 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 3) d337 = true := rfl
private def d334_l3 : List DesubTree := d337 :: d334_l4
private theorem d334_l3_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 3 d334_l3 = true := checkDesubChildren_cons_of d337_ok d334_l4_ok
private def d338 : DesubTree := (DR 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 2) d338 = true := rfl
private def d334_l2 : List DesubTree := d338 :: d334_l3
private theorem d334_l2_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 2 d334_l2 = true := checkDesubChildren_cons_of d338_ok d334_l3_ok
private def d339 : DesubTree := (DR 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 1) d339 = true := rfl
private def d334_l1 : List DesubTree := d339 :: d334_l2
private theorem d334_l1_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 1 d334_l1 = true := checkDesubChildren_cons_of d339_ok d334_l2_ok
private def d340 : DesubTree := (DR 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl st_2604 ((A0.setS 0 0).setP 0 0) d340 = true := rfl
private def d334_l0 : List DesubTree := d340 :: d334_l1
private theorem d334_l0_ok : checkDesubChildren certSigmaS1Tbl st_2604 (A0.setS 0 0) 0 F 0 d334_l0 = true := checkDesubChildren_cons_of d340_ok d334_l1_ok
private def d334 : DesubTree := BP 0 d334_l0
private theorem d334_ok : checkDesubTree certSigmaS1Tbl st_2604 (A0.setS 0 0) d334 = true := checkDesubTree_branchP_of rfl d334_l0_ok
private def d333_l0 : List DesubTree := d334 :: d333_tl
private theorem d333_l0_ok : checkDesubChildren certSigmaS1Tbl st_2604 A0 0 T 0 d333_l0 = true := checkDesubChildren_cons_of d334_ok d333_tl_ok
private def d333 : DesubTree := BS 0 d333_l0
private theorem d333_ok : checkDesubTree certSigmaS1Tbl st_2604 A0 d333 = true := checkDesubTree_branchS_of rfl d333_l0_ok
private theorem st_2604_ok : ∃ st mv, certSigmaS1Tbl.get 2604 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2604) (mv := MD d333) rfl (checkSigmaMove_desub_of rfl d333_ok)

private def st_2605 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d341_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d341_tl_ok : checkDesubChildren certSigmaS1Tbl st_2605 A0 0 T 1 d341_tl = true := rfl
private def d342_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 676 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 677 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d342_tl_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 6 d342_tl = true := rfl
private def d343 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 676 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d343_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 5) d343 = true := rfl
private def d342_l5 : List DesubTree := d343 :: d342_tl
private theorem d342_l5_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 5 d342_l5 = true := checkDesubChildren_cons_of d343_ok d342_tl_ok
private def d344 : DesubTree := (DR 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 4) d344 = true := rfl
private def d342_l4 : List DesubTree := d344 :: d342_l5
private theorem d342_l4_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 4 d342_l4 = true := checkDesubChildren_cons_of d344_ok d342_l5_ok
private def d345 : DesubTree := (DR 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 3) d345 = true := rfl
private def d342_l3 : List DesubTree := d345 :: d342_l4
private theorem d342_l3_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 3 d342_l3 = true := checkDesubChildren_cons_of d345_ok d342_l4_ok
private def d346 : DesubTree := (DR 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 2) d346 = true := rfl
private def d342_l2 : List DesubTree := d346 :: d342_l3
private theorem d342_l2_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 2 d342_l2 = true := checkDesubChildren_cons_of d346_ok d342_l3_ok
private def d347 : DesubTree := (DR 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 1) d347 = true := rfl
private def d342_l1 : List DesubTree := d347 :: d342_l2
private theorem d342_l1_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 1 d342_l1 = true := checkDesubChildren_cons_of d347_ok d342_l2_ok
private def d348 : DesubTree := (DR 0)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl st_2605 ((A0.setS 0 0).setP 0 0) d348 = true := rfl
private def d342_l0 : List DesubTree := d348 :: d342_l1
private theorem d342_l0_ok : checkDesubChildren certSigmaS1Tbl st_2605 (A0.setS 0 0) 0 F 0 d342_l0 = true := checkDesubChildren_cons_of d348_ok d342_l1_ok
private def d342 : DesubTree := BP 0 d342_l0
private theorem d342_ok : checkDesubTree certSigmaS1Tbl st_2605 (A0.setS 0 0) d342 = true := checkDesubTree_branchP_of rfl d342_l0_ok
private def d341_l0 : List DesubTree := d342 :: d341_tl
private theorem d341_l0_ok : checkDesubChildren certSigmaS1Tbl st_2605 A0 0 T 0 d341_l0 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d341 : DesubTree := BS 0 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS1Tbl st_2605 A0 d341 = true := checkDesubTree_branchS_of rfl d341_l0_ok
private theorem st_2605_ok : ∃ st mv, certSigmaS1Tbl.get 2605 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2605) (mv := MD d341) rfl (checkSigmaMove_desub_of rfl d341_ok)

private def st_2606 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d349_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d349_tl_ok : checkDesubChildren certSigmaS1Tbl st_2606 A0 0 T 1 d349_tl = true := rfl
private def d350_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2724 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2725 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d350_tl_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 6 d350_tl = true := rfl
private def d351 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2724 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d351_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 5) d351 = true := rfl
private def d350_l5 : List DesubTree := d351 :: d350_tl
private theorem d350_l5_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 5 d350_l5 = true := checkDesubChildren_cons_of d351_ok d350_tl_ok
private def d352 : DesubTree := (DR 0)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 4) d352 = true := rfl
private def d350_l4 : List DesubTree := d352 :: d350_l5
private theorem d350_l4_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 4 d350_l4 = true := checkDesubChildren_cons_of d352_ok d350_l5_ok
private def d353 : DesubTree := (DR 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 3) d353 = true := rfl
private def d350_l3 : List DesubTree := d353 :: d350_l4
private theorem d350_l3_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 3 d350_l3 = true := checkDesubChildren_cons_of d353_ok d350_l4_ok
private def d354 : DesubTree := (DR 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 2) d354 = true := rfl
private def d350_l2 : List DesubTree := d354 :: d350_l3
private theorem d350_l2_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 2 d350_l2 = true := checkDesubChildren_cons_of d354_ok d350_l3_ok
private def d355 : DesubTree := (DR 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 1) d355 = true := rfl
private def d350_l1 : List DesubTree := d355 :: d350_l2
private theorem d350_l1_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 1 d350_l1 = true := checkDesubChildren_cons_of d355_ok d350_l2_ok
private def d356 : DesubTree := (DR 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl st_2606 ((A0.setS 0 0).setP 0 0) d356 = true := rfl
private def d350_l0 : List DesubTree := d356 :: d350_l1
private theorem d350_l0_ok : checkDesubChildren certSigmaS1Tbl st_2606 (A0.setS 0 0) 0 F 0 d350_l0 = true := checkDesubChildren_cons_of d356_ok d350_l1_ok
private def d350 : DesubTree := BP 0 d350_l0
private theorem d350_ok : checkDesubTree certSigmaS1Tbl st_2606 (A0.setS 0 0) d350 = true := checkDesubTree_branchP_of rfl d350_l0_ok
private def d349_l0 : List DesubTree := d350 :: d349_tl
private theorem d349_l0_ok : checkDesubChildren certSigmaS1Tbl st_2606 A0 0 T 0 d349_l0 = true := checkDesubChildren_cons_of d350_ok d349_tl_ok
private def d349 : DesubTree := BS 0 d349_l0
private theorem d349_ok : checkDesubTree certSigmaS1Tbl st_2606 A0 d349 = true := checkDesubTree_branchS_of rfl d349_l0_ok
private theorem st_2606_ok : ∃ st mv, certSigmaS1Tbl.get 2606 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2606) (mv := MD d349) rfl (checkSigmaMove_desub_of rfl d349_ok)

private def st_2607 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 3)
private def d357_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d357_tl_ok : checkDesubChildren certSigmaS1Tbl st_2607 A0 0 T 1 d357_tl = true := rfl
private def d358_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1274 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 1278 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d358_tl_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 6 d358_tl = true := rfl
private def d359 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2726 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1270 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d359_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 5) d359 = true := rfl
private def d358_l5 : List DesubTree := d359 :: d358_tl
private theorem d358_l5_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 5 d358_l5 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d360 : DesubTree := (DR 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 4) d360 = true := rfl
private def d358_l4 : List DesubTree := d360 :: d358_l5
private theorem d358_l4_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 4 d358_l4 = true := checkDesubChildren_cons_of d360_ok d358_l5_ok
private def d361 : DesubTree := (DR 0)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 3) d361 = true := rfl
private def d358_l3 : List DesubTree := d361 :: d358_l4
private theorem d358_l3_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 3 d358_l3 = true := checkDesubChildren_cons_of d361_ok d358_l4_ok
private def d362 : DesubTree := (DR 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 2) d362 = true := rfl
private def d358_l2 : List DesubTree := d362 :: d358_l3
private theorem d358_l2_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 2 d358_l2 = true := checkDesubChildren_cons_of d362_ok d358_l3_ok
private def d363 : DesubTree := (DR 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 1) d363 = true := rfl
private def d358_l1 : List DesubTree := d363 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 1 d358_l1 = true := checkDesubChildren_cons_of d363_ok d358_l2_ok
private def d364 : DesubTree := (DR 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl st_2607 ((A0.setS 0 0).setP 0 0) d364 = true := rfl
private def d358_l0 : List DesubTree := d364 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS1Tbl st_2607 (A0.setS 0 0) 0 F 0 d358_l0 = true := checkDesubChildren_cons_of d364_ok d358_l1_ok
private def d358 : DesubTree := BP 0 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS1Tbl st_2607 (A0.setS 0 0) d358 = true := checkDesubTree_branchP_of rfl d358_l0_ok
private def d357_l0 : List DesubTree := d358 :: d357_tl
private theorem d357_l0_ok : checkDesubChildren certSigmaS1Tbl st_2607 A0 0 T 0 d357_l0 = true := checkDesubChildren_cons_of d358_ok d357_tl_ok
private def d357 : DesubTree := BS 0 d357_l0
private theorem d357_ok : checkDesubTree certSigmaS1Tbl st_2607 A0 d357 = true := checkDesubTree_branchS_of rfl d357_l0_ok
private theorem st_2607_ok : ∃ st mv, certSigmaS1Tbl.get 2607 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2607) (mv := MD d357) rfl (checkSigmaMove_desub_of rfl d357_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2727 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2728 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2729 0 0 0 0 [0,1,2])),(DR 0),(DR 0),(DN (SW 1925 0 0 0 0 [0,1,2]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 2608 sl0 = true := rfl

private def st_2610 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 3)
private def d365_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS1Tbl st_2610 A0 0 T 1 d365_tl = true := rfl
private def d366_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 680 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 681 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d366_tl_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 6 d366_tl = true := rfl
private def d367 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 678 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 679 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d367_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 5) d367 = true := rfl
private def d366_l5 : List DesubTree := d367 :: d366_tl
private theorem d366_l5_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 5 d366_l5 = true := checkDesubChildren_cons_of d367_ok d366_tl_ok
private def d368 : DesubTree := (DR 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 4) d368 = true := rfl
private def d366_l4 : List DesubTree := d368 :: d366_l5
private theorem d366_l4_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 4 d366_l4 = true := checkDesubChildren_cons_of d368_ok d366_l5_ok
private def d369 : DesubTree := (DR 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 3) d369 = true := rfl
private def d366_l3 : List DesubTree := d369 :: d366_l4
private theorem d366_l3_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 3 d366_l3 = true := checkDesubChildren_cons_of d369_ok d366_l4_ok
private def d370 : DesubTree := (DR 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 2) d370 = true := rfl
private def d366_l2 : List DesubTree := d370 :: d366_l3
private theorem d366_l2_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 2 d366_l2 = true := checkDesubChildren_cons_of d370_ok d366_l3_ok
private def d371 : DesubTree := (DR 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 1) d371 = true := rfl
private def d366_l1 : List DesubTree := d371 :: d366_l2
private theorem d366_l1_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 1 d366_l1 = true := checkDesubChildren_cons_of d371_ok d366_l2_ok
private def d372 : DesubTree := (DR 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl st_2610 ((A0.setS 0 0).setP 0 0) d372 = true := rfl
private def d366_l0 : List DesubTree := d372 :: d366_l1
private theorem d366_l0_ok : checkDesubChildren certSigmaS1Tbl st_2610 (A0.setS 0 0) 0 F 0 d366_l0 = true := checkDesubChildren_cons_of d372_ok d366_l1_ok
private def d366 : DesubTree := BP 0 d366_l0
private theorem d366_ok : checkDesubTree certSigmaS1Tbl st_2610 (A0.setS 0 0) d366 = true := checkDesubTree_branchP_of rfl d366_l0_ok
private def d365_l0 : List DesubTree := d366 :: d365_tl
private theorem d365_l0_ok : checkDesubChildren certSigmaS1Tbl st_2610 A0 0 T 0 d365_l0 = true := checkDesubChildren_cons_of d366_ok d365_tl_ok
private def d365 : DesubTree := BS 0 d365_l0
private theorem d365_ok : checkDesubTree certSigmaS1Tbl st_2610 A0 d365 = true := checkDesubTree_branchS_of rfl d365_l0_ok
private theorem st_2610_ok : ∃ st mv, certSigmaS1Tbl.get 2610 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2610) (mv := MD d365) rfl (checkSigmaMove_desub_of rfl d365_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2730 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2731 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 2611 sl1 = true := rfl

private def st_2612 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def d373_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d373_tl_ok : checkDesubChildren certSigmaS1Tbl st_2612 A0 0 T 1 d373_tl = true := rfl
private def d374_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1266 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 2732 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d374_tl_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 6 d374_tl = true := rfl
private def d375 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1254 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1262 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 5) d375 = true := rfl
private def d374_l5 : List DesubTree := d375 :: d374_tl
private theorem d374_l5_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 5 d374_l5 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d376 : DesubTree := (DR 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 4) d376 = true := rfl
private def d374_l4 : List DesubTree := d376 :: d374_l5
private theorem d374_l4_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 4 d374_l4 = true := checkDesubChildren_cons_of d376_ok d374_l5_ok
private def d377 : DesubTree := (DR 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 3) d377 = true := rfl
private def d374_l3 : List DesubTree := d377 :: d374_l4
private theorem d374_l3_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 3 d374_l3 = true := checkDesubChildren_cons_of d377_ok d374_l4_ok
private def d378 : DesubTree := (DR 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 2) d378 = true := rfl
private def d374_l2 : List DesubTree := d378 :: d374_l3
private theorem d374_l2_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 2 d374_l2 = true := checkDesubChildren_cons_of d378_ok d374_l3_ok
private def d379 : DesubTree := (DR 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 1) d379 = true := rfl
private def d374_l1 : List DesubTree := d379 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 1 d374_l1 = true := checkDesubChildren_cons_of d379_ok d374_l2_ok
private def d380 : DesubTree := (DR 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl st_2612 ((A0.setS 0 0).setP 0 0) d380 = true := rfl
private def d374_l0 : List DesubTree := d380 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS1Tbl st_2612 (A0.setS 0 0) 0 F 0 d374_l0 = true := checkDesubChildren_cons_of d380_ok d374_l1_ok
private def d374 : DesubTree := BP 0 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS1Tbl st_2612 (A0.setS 0 0) d374 = true := checkDesubTree_branchP_of rfl d374_l0_ok
private def d373_l0 : List DesubTree := d374 :: d373_tl
private theorem d373_l0_ok : checkDesubChildren certSigmaS1Tbl st_2612 A0 0 T 0 d373_l0 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d373 : DesubTree := BS 0 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS1Tbl st_2612 A0 d373 = true := checkDesubTree_branchS_of rfl d373_l0_ok
private theorem st_2612_ok : ∃ st mv, certSigmaS1Tbl.get 2612 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2612) (mv := MD d373) rfl (checkSigmaMove_desub_of rfl d373_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1281 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2733 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2734 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2735 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 2613 sl2 = true := rfl

private def st_2615 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T])] 7)
private def d381_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d381_tl_ok : checkDesubChildren certSigmaS1Tbl st_2615 A0 0 T 1 d381_tl = true := rfl
private def d382_tl : List DesubTree := []
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 9 d382_tl = true := rfl
private def d383_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DN (SW 2758 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 8) 1 T 0 d383_tl = true := rfl
private def d383 : DesubTree := BS 1 d383_tl
private theorem d383_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 8) d383 = true := checkDesubTree_branchS_of rfl d383_tl_ok
private def d382_l8 : List DesubTree := d383 :: d382_tl
private theorem d382_l8_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 8 d382_l8 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d384 : DesubTree := (DG 2 1)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 7) d384 = true := rfl
private def d382_l7 : List DesubTree := d384 :: d382_l8
private theorem d382_l7_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 7 d382_l7 = true := checkDesubChildren_cons_of d384_ok d382_l8_ok
private def d385 : DesubTree := (DG 2 1)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 6) d385 = true := rfl
private def d382_l6 : List DesubTree := d385 :: d382_l7
private theorem d382_l6_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 6 d382_l6 = true := checkDesubChildren_cons_of d385_ok d382_l7_ok
private def d386 : DesubTree := (DR 4)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 5) d386 = true := rfl
private def d382_l5 : List DesubTree := d386 :: d382_l6
private theorem d382_l5_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 5 d382_l5 = true := checkDesubChildren_cons_of d386_ok d382_l6_ok
private def d387 : DesubTree := (DG 2 1)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 4) d387 = true := rfl
private def d382_l4 : List DesubTree := d387 :: d382_l5
private theorem d382_l4_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 4 d382_l4 = true := checkDesubChildren_cons_of d387_ok d382_l5_ok
private def d388 : DesubTree := (DG 2 1)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 3) d388 = true := rfl
private def d382_l3 : List DesubTree := d388 :: d382_l4
private theorem d382_l3_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 3 d382_l3 = true := checkDesubChildren_cons_of d388_ok d382_l4_ok
private def d389 : DesubTree := (DG 2 1)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 2) d389 = true := rfl
private def d382_l2 : List DesubTree := d389 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 2 d382_l2 = true := checkDesubChildren_cons_of d389_ok d382_l3_ok
private def d390 : DesubTree := (DG 2 1)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 1) d390 = true := rfl
private def d382_l1 : List DesubTree := d390 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 1 d382_l1 = true := checkDesubChildren_cons_of d390_ok d382_l2_ok
private def d391 : DesubTree := (DG 2 1)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl st_2615 ((A0.setS 0 0).setP 1 0) d391 = true := rfl
private def d382_l0 : List DesubTree := d391 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl st_2615 (A0.setS 0 0) 1 F 0 d382_l0 = true := checkDesubChildren_cons_of d391_ok d382_l1_ok
private def d382 : DesubTree := BP 1 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl st_2615 (A0.setS 0 0) d382 = true := checkDesubTree_branchP_of rfl d382_l0_ok
private def d381_l0 : List DesubTree := d382 :: d381_tl
private theorem d381_l0_ok : checkDesubChildren certSigmaS1Tbl st_2615 A0 0 T 0 d381_l0 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d381 : DesubTree := BS 0 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS1Tbl st_2615 A0 d381 = true := checkDesubTree_branchS_of rfl d381_l0_ok
private theorem st_2615_ok : ∃ st mv, certSigmaS1Tbl.get 2615 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2615) (mv := MD d381) rfl (checkSigmaMove_desub_of rfl d381_ok)

private def st_2616 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d392_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(DN (SW 2759 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS1Tbl st_2616 A0 0 T 0 d392_tl = true := rfl
private def d392 : DesubTree := BS 0 d392_tl
private theorem d392_ok : checkDesubTree certSigmaS1Tbl st_2616 A0 d392 = true := checkDesubTree_branchS_of rfl d392_tl_ok
private theorem st_2616_ok : ∃ st mv, certSigmaS1Tbl.get 2616 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2616) (mv := MD d392) rfl (checkSigmaMove_desub_of rfl d392_ok)

private def st_2617 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 3)
private def d393_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 2760 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS1Tbl st_2617 A0 0 T 0 d393_tl = true := rfl
private def d393 : DesubTree := BS 0 d393_tl
private theorem d393_ok : checkDesubTree certSigmaS1Tbl st_2617 A0 d393 = true := checkDesubTree_branchS_of rfl d393_tl_ok
private theorem st_2617_ok : ∃ st mv, certSigmaS1Tbl.get 2617 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2617) (mv := MD d393) rfl (checkSigmaMove_desub_of rfl d393_ok)

private def st_2618 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 7)
private def d394_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d394_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 A0 0 T 1 d394_tl = true := rfl
private def d395_tl : List DesubTree := []
private theorem d395_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 9 d395_tl = true := rfl
private def d396_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d396_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 8) 1 T 1 d396_tl = true := rfl
private def d397_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1038 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 1051 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d397_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d397_tl = true := rfl
private def d398 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1012 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 1025 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d398_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d398 = true := rfl
private def d397_l5 : List DesubTree := d398 :: d397_tl
private theorem d397_l5_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d397_l5 = true := checkDesubChildren_cons_of d398_ok d397_tl_ok
private def d399 : DesubTree := (DR 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d399 = true := rfl
private def d397_l4 : List DesubTree := d399 :: d397_l5
private theorem d397_l4_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d397_l4 = true := checkDesubChildren_cons_of d399_ok d397_l5_ok
private def d400 : DesubTree := (DR 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d400 = true := rfl
private def d397_l3 : List DesubTree := d400 :: d397_l4
private theorem d397_l3_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d397_l3 = true := checkDesubChildren_cons_of d400_ok d397_l4_ok
private def d401 : DesubTree := (DR 0)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d401 = true := rfl
private def d397_l2 : List DesubTree := d401 :: d397_l3
private theorem d397_l2_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d397_l2 = true := checkDesubChildren_cons_of d401_ok d397_l3_ok
private def d402 : DesubTree := (DR 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d402 = true := rfl
private def d397_l1 : List DesubTree := d402 :: d397_l2
private theorem d397_l1_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d397_l1 = true := checkDesubChildren_cons_of d402_ok d397_l2_ok
private def d403 : DesubTree := (DR 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d403 = true := rfl
private def d397_l0 : List DesubTree := d403 :: d397_l1
private theorem d397_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d397_l0 = true := checkDesubChildren_cons_of d403_ok d397_l1_ok
private def d397 : DesubTree := BP 0 d397_l0
private theorem d397_ok : checkDesubTree certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 8).setS 1 0) d397 = true := checkDesubTree_branchP_of rfl d397_l0_ok
private def d396_l0 : List DesubTree := d397 :: d396_tl
private theorem d396_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 8) 1 T 0 d396_l0 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d396 : DesubTree := BS 1 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 8) d396 = true := checkDesubTree_branchS_of rfl d396_l0_ok
private def d395_l8 : List DesubTree := d396 :: d395_tl
private theorem d395_l8_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 8 d395_l8 = true := checkDesubChildren_cons_of d396_ok d395_tl_ok
private def d404 : DesubTree := (DG 2 1)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 7) d404 = true := rfl
private def d395_l7 : List DesubTree := d404 :: d395_l8
private theorem d395_l7_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 7 d395_l7 = true := checkDesubChildren_cons_of d404_ok d395_l8_ok
private def d405 : DesubTree := (DG 2 1)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 6) d405 = true := rfl
private def d395_l6 : List DesubTree := d405 :: d395_l7
private theorem d395_l6_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 6 d395_l6 = true := checkDesubChildren_cons_of d405_ok d395_l7_ok
private def d406_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d406_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 5) 1 T 1 d406_tl = true := rfl
private def d407_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1012 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 1025 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d407_tl_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d407_tl = true := rfl
private def d408 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2736 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 999 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d408_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d408 = true := rfl
private def d407_l5 : List DesubTree := d408 :: d407_tl
private theorem d407_l5_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d407_l5 = true := checkDesubChildren_cons_of d408_ok d407_tl_ok
private def d409 : DesubTree := (DR 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d409 = true := rfl
private def d407_l4 : List DesubTree := d409 :: d407_l5
private theorem d407_l4_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d407_l4 = true := checkDesubChildren_cons_of d409_ok d407_l5_ok
private def d410 : DesubTree := (DR 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d410 = true := rfl
private def d407_l3 : List DesubTree := d410 :: d407_l4
private theorem d407_l3_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d407_l3 = true := checkDesubChildren_cons_of d410_ok d407_l4_ok
private def d411 : DesubTree := (DR 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d411 = true := rfl
private def d407_l2 : List DesubTree := d411 :: d407_l3
private theorem d407_l2_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d407_l2 = true := checkDesubChildren_cons_of d411_ok d407_l3_ok
private def d412 : DesubTree := (DR 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d412 = true := rfl
private def d407_l1 : List DesubTree := d412 :: d407_l2
private theorem d407_l1_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d407_l1 = true := checkDesubChildren_cons_of d412_ok d407_l2_ok
private def d413 : DesubTree := (DR 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl st_2618 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d413 = true := rfl
private def d407_l0 : List DesubTree := d413 :: d407_l1
private theorem d407_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d407_l0 = true := checkDesubChildren_cons_of d413_ok d407_l1_ok
private def d407 : DesubTree := BP 0 d407_l0
private theorem d407_ok : checkDesubTree certSigmaS1Tbl st_2618 (((A0.setS 0 0).setP 1 5).setS 1 0) d407 = true := checkDesubTree_branchP_of rfl d407_l0_ok
private def d406_l0 : List DesubTree := d407 :: d406_tl
private theorem d406_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 5) 1 T 0 d406_l0 = true := checkDesubChildren_cons_of d407_ok d406_tl_ok
private def d406 : DesubTree := BS 1 d406_l0
private theorem d406_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 5) d406 = true := checkDesubTree_branchS_of rfl d406_l0_ok
private def d395_l5 : List DesubTree := d406 :: d395_l6
private theorem d395_l5_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 5 d395_l5 = true := checkDesubChildren_cons_of d406_ok d395_l6_ok
private def d414 : DesubTree := (DG 2 1)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 4) d414 = true := rfl
private def d395_l4 : List DesubTree := d414 :: d395_l5
private theorem d395_l4_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 4 d395_l4 = true := checkDesubChildren_cons_of d414_ok d395_l5_ok
private def d415 : DesubTree := (DG 2 1)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 3) d415 = true := rfl
private def d395_l3 : List DesubTree := d415 :: d395_l4
private theorem d395_l3_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 3 d395_l3 = true := checkDesubChildren_cons_of d415_ok d395_l4_ok
private def d416 : DesubTree := (DG 2 1)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 2) d416 = true := rfl
private def d395_l2 : List DesubTree := d416 :: d395_l3
private theorem d395_l2_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 2 d395_l2 = true := checkDesubChildren_cons_of d416_ok d395_l3_ok
private def d417 : DesubTree := (DG 2 1)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 1) d417 = true := rfl
private def d395_l1 : List DesubTree := d417 :: d395_l2
private theorem d395_l1_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 1 d395_l1 = true := checkDesubChildren_cons_of d417_ok d395_l2_ok
private def d418 : DesubTree := (DG 2 1)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl st_2618 ((A0.setS 0 0).setP 1 0) d418 = true := rfl
private def d395_l0 : List DesubTree := d418 :: d395_l1
private theorem d395_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 (A0.setS 0 0) 1 F 0 d395_l0 = true := checkDesubChildren_cons_of d418_ok d395_l1_ok
private def d395 : DesubTree := BP 1 d395_l0
private theorem d395_ok : checkDesubTree certSigmaS1Tbl st_2618 (A0.setS 0 0) d395 = true := checkDesubTree_branchP_of rfl d395_l0_ok
private def d394_l0 : List DesubTree := d395 :: d394_tl
private theorem d394_l0_ok : checkDesubChildren certSigmaS1Tbl st_2618 A0 0 T 0 d394_l0 = true := checkDesubChildren_cons_of d395_ok d394_tl_ok
private def d394 : DesubTree := BS 0 d394_l0
private theorem d394_ok : checkDesubTree certSigmaS1Tbl st_2618 A0 d394 = true := checkDesubTree_branchS_of rfl d394_l0_ok
private theorem st_2618_ok : ∃ st mv, certSigmaS1Tbl.get 2618 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2618) (mv := MD d394) rfl (checkSigmaMove_desub_of rfl d394_ok)

private def st_2619 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d419_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS1Tbl st_2619 A0 0 T 1 d419_tl = true := rfl
private def d420_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1183 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 1187 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d420_tl_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 6 d420_tl = true := rfl
private def d421 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2737 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1183 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d421_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 5) d421 = true := rfl
private def d420_l5 : List DesubTree := d421 :: d420_tl
private theorem d420_l5_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 5 d420_l5 = true := checkDesubChildren_cons_of d421_ok d420_tl_ok
private def d422 : DesubTree := (DR 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 4) d422 = true := rfl
private def d420_l4 : List DesubTree := d422 :: d420_l5
private theorem d420_l4_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 4 d420_l4 = true := checkDesubChildren_cons_of d422_ok d420_l5_ok
private def d423 : DesubTree := (DR 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 3) d423 = true := rfl
private def d420_l3 : List DesubTree := d423 :: d420_l4
private theorem d420_l3_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 3 d420_l3 = true := checkDesubChildren_cons_of d423_ok d420_l4_ok
private def d424 : DesubTree := (DR 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 2) d424 = true := rfl
private def d420_l2 : List DesubTree := d424 :: d420_l3
private theorem d420_l2_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 2 d420_l2 = true := checkDesubChildren_cons_of d424_ok d420_l3_ok
private def d425 : DesubTree := (DR 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 1) d425 = true := rfl
private def d420_l1 : List DesubTree := d425 :: d420_l2
private theorem d420_l1_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 1 d420_l1 = true := checkDesubChildren_cons_of d425_ok d420_l2_ok
private def d426 : DesubTree := (DR 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl st_2619 ((A0.setS 0 0).setP 0 0) d426 = true := rfl
private def d420_l0 : List DesubTree := d426 :: d420_l1
private theorem d420_l0_ok : checkDesubChildren certSigmaS1Tbl st_2619 (A0.setS 0 0) 0 F 0 d420_l0 = true := checkDesubChildren_cons_of d426_ok d420_l1_ok
private def d420 : DesubTree := BP 0 d420_l0
private theorem d420_ok : checkDesubTree certSigmaS1Tbl st_2619 (A0.setS 0 0) d420 = true := checkDesubTree_branchP_of rfl d420_l0_ok
private def d419_l0 : List DesubTree := d420 :: d419_tl
private theorem d419_l0_ok : checkDesubChildren certSigmaS1Tbl st_2619 A0 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS1Tbl st_2619 A0 d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private theorem st_2619_ok : ∃ st mv, certSigmaS1Tbl.get 2619 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2619) (mv := MD d419) rfl (checkSigmaMove_desub_of rfl d419_ok)

private def st_2620 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d427_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d427_tl_ok : checkDesubChildren certSigmaS1Tbl st_2620 A0 0 T 1 d427_tl = true := rfl
private def d428_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2739 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2740 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d428_tl_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 6 d428_tl = true := rfl
private def d429 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2738 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2739 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d429_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 5) d429 = true := rfl
private def d428_l5 : List DesubTree := d429 :: d428_tl
private theorem d428_l5_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 5 d428_l5 = true := checkDesubChildren_cons_of d429_ok d428_tl_ok
private def d430 : DesubTree := (DR 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 4) d430 = true := rfl
private def d428_l4 : List DesubTree := d430 :: d428_l5
private theorem d428_l4_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 4 d428_l4 = true := checkDesubChildren_cons_of d430_ok d428_l5_ok
private def d431 : DesubTree := (DR 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 3) d431 = true := rfl
private def d428_l3 : List DesubTree := d431 :: d428_l4
private theorem d428_l3_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 3 d428_l3 = true := checkDesubChildren_cons_of d431_ok d428_l4_ok
private def d432 : DesubTree := (DR 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 2) d432 = true := rfl
private def d428_l2 : List DesubTree := d432 :: d428_l3
private theorem d428_l2_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 2 d428_l2 = true := checkDesubChildren_cons_of d432_ok d428_l3_ok
private def d433 : DesubTree := (DR 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 1) d433 = true := rfl
private def d428_l1 : List DesubTree := d433 :: d428_l2
private theorem d428_l1_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 1 d428_l1 = true := checkDesubChildren_cons_of d433_ok d428_l2_ok
private def d434 : DesubTree := (DR 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl st_2620 ((A0.setS 0 0).setP 0 0) d434 = true := rfl
private def d428_l0 : List DesubTree := d434 :: d428_l1
private theorem d428_l0_ok : checkDesubChildren certSigmaS1Tbl st_2620 (A0.setS 0 0) 0 F 0 d428_l0 = true := checkDesubChildren_cons_of d434_ok d428_l1_ok
private def d428 : DesubTree := BP 0 d428_l0
private theorem d428_ok : checkDesubTree certSigmaS1Tbl st_2620 (A0.setS 0 0) d428 = true := checkDesubTree_branchP_of rfl d428_l0_ok
private def d427_l0 : List DesubTree := d428 :: d427_tl
private theorem d427_l0_ok : checkDesubChildren certSigmaS1Tbl st_2620 A0 0 T 0 d427_l0 = true := checkDesubChildren_cons_of d428_ok d427_tl_ok
private def d427 : DesubTree := BS 0 d427_l0
private theorem d427_ok : checkDesubTree certSigmaS1Tbl st_2620 A0 d427 = true := checkDesubTree_branchS_of rfl d427_l0_ok
private theorem st_2620_ok : ∃ st mv, certSigmaS1Tbl.get 2620 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2620) (mv := MD d427) rfl (checkSigmaMove_desub_of rfl d427_ok)

private def st_2621 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def d435_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS1Tbl st_2621 A0 0 T 1 d435_tl = true := rfl
private def d436_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2742 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 2743 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d436_tl_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 6 d436_tl = true := rfl
private def d437 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 2741 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DN (SW 1769 0 1 0 0 [0,1,2,3,4,5,6]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d437_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 5) d437 = true := rfl
private def d436_l5 : List DesubTree := d437 :: d436_tl
private theorem d436_l5_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 5 d436_l5 = true := checkDesubChildren_cons_of d437_ok d436_tl_ok
private def d438 : DesubTree := (DR 0)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 4) d438 = true := rfl
private def d436_l4 : List DesubTree := d438 :: d436_l5
private theorem d436_l4_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 4 d436_l4 = true := checkDesubChildren_cons_of d438_ok d436_l5_ok
private def d439 : DesubTree := (DR 0)
private theorem d439_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 3) d439 = true := rfl
private def d436_l3 : List DesubTree := d439 :: d436_l4
private theorem d436_l3_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 3 d436_l3 = true := checkDesubChildren_cons_of d439_ok d436_l4_ok
private def d440 : DesubTree := (DR 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 2) d440 = true := rfl
private def d436_l2 : List DesubTree := d440 :: d436_l3
private theorem d436_l2_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 2 d436_l2 = true := checkDesubChildren_cons_of d440_ok d436_l3_ok
private def d441 : DesubTree := (DR 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 1) d441 = true := rfl
private def d436_l1 : List DesubTree := d441 :: d436_l2
private theorem d436_l1_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 1 d436_l1 = true := checkDesubChildren_cons_of d441_ok d436_l2_ok
private def d442 : DesubTree := (DR 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl st_2621 ((A0.setS 0 0).setP 0 0) d442 = true := rfl
private def d436_l0 : List DesubTree := d442 :: d436_l1
private theorem d436_l0_ok : checkDesubChildren certSigmaS1Tbl st_2621 (A0.setS 0 0) 0 F 0 d436_l0 = true := checkDesubChildren_cons_of d442_ok d436_l1_ok
private def d436 : DesubTree := BP 0 d436_l0
private theorem d436_ok : checkDesubTree certSigmaS1Tbl st_2621 (A0.setS 0 0) d436 = true := checkDesubTree_branchP_of rfl d436_l0_ok
private def d435_l0 : List DesubTree := d436 :: d435_tl
private theorem d435_l0_ok : checkDesubChildren certSigmaS1Tbl st_2621 A0 0 T 0 d435_l0 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d435 : DesubTree := BS 0 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS1Tbl st_2621 A0 d435 = true := checkDesubTree_branchS_of rfl d435_l0_ok
private theorem st_2621_ok : ∃ st mv, certSigmaS1Tbl.get 2621 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2621) (mv := MD d435) rfl (checkSigmaMove_desub_of rfl d435_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2744 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2745 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 2622 sl3 = true := rfl

private def st_2623 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 7)
private def d443_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d443_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 A0 0 T 1 d443_tl = true := rfl
private def d444_tl : List DesubTree := []
private theorem d444_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 9 d444_tl = true := rfl
private def d445_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 8) 1 T 1 d445_tl = true := rfl
private def d446_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 689 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 690 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d446_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d446_tl = true := rfl
private def d447 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 688 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d447 = true := rfl
private def d446_l5 : List DesubTree := d447 :: d446_tl
private theorem d446_l5_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d446_l5 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d448 = true := rfl
private def d446_l4 : List DesubTree := d448 :: d446_l5
private theorem d446_l4_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d446_l4 = true := checkDesubChildren_cons_of d448_ok d446_l5_ok
private def d449 : DesubTree := (DR 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d449 = true := rfl
private def d446_l3 : List DesubTree := d449 :: d446_l4
private theorem d446_l3_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d446_l3 = true := checkDesubChildren_cons_of d449_ok d446_l4_ok
private def d450 : DesubTree := (DR 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d450 = true := rfl
private def d446_l2 : List DesubTree := d450 :: d446_l3
private theorem d446_l2_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d446_l2 = true := checkDesubChildren_cons_of d450_ok d446_l3_ok
private def d451 : DesubTree := (DR 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d451 = true := rfl
private def d446_l1 : List DesubTree := d451 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d446_l1 = true := checkDesubChildren_cons_of d451_ok d446_l2_ok
private def d452 : DesubTree := (DR 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d452 = true := rfl
private def d446_l0 : List DesubTree := d452 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d446_l0 = true := checkDesubChildren_cons_of d452_ok d446_l1_ok
private def d446 : DesubTree := BP 0 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 8).setS 1 0) d446 = true := checkDesubTree_branchP_of rfl d446_l0_ok
private def d445_l0 : List DesubTree := d446 :: d445_tl
private theorem d445_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 8) 1 T 0 d445_l0 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d445 : DesubTree := BS 1 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 8) d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def d444_l8 : List DesubTree := d445 :: d444_tl
private theorem d444_l8_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 8 d444_l8 = true := checkDesubChildren_cons_of d445_ok d444_tl_ok
private def d453 : DesubTree := (DG 2 1)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 7) d453 = true := rfl
private def d444_l7 : List DesubTree := d453 :: d444_l8
private theorem d444_l7_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 7 d444_l7 = true := checkDesubChildren_cons_of d453_ok d444_l8_ok
private def d454 : DesubTree := (DG 2 1)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 6) d454 = true := rfl
private def d444_l6 : List DesubTree := d454 :: d444_l7
private theorem d444_l6_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 6 d444_l6 = true := checkDesubChildren_cons_of d454_ok d444_l7_ok
private def d455_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d455_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 5) 1 T 1 d455_tl = true := rfl
private def d456_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 687 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 688 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d456_tl_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d456_tl = true := rfl
private def d457 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 685 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d457_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d457 = true := rfl
private def d456_l5 : List DesubTree := d457 :: d456_tl
private theorem d456_l5_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d456_l5 = true := checkDesubChildren_cons_of d457_ok d456_tl_ok
private def d458 : DesubTree := (DR 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d458 = true := rfl
private def d456_l4 : List DesubTree := d458 :: d456_l5
private theorem d456_l4_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d456_l4 = true := checkDesubChildren_cons_of d458_ok d456_l5_ok
private def d459 : DesubTree := (DR 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d459 = true := rfl
private def d456_l3 : List DesubTree := d459 :: d456_l4
private theorem d456_l3_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d456_l3 = true := checkDesubChildren_cons_of d459_ok d456_l4_ok
private def d460 : DesubTree := (DR 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d460 = true := rfl
private def d456_l2 : List DesubTree := d460 :: d456_l3
private theorem d456_l2_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d456_l2 = true := checkDesubChildren_cons_of d460_ok d456_l3_ok
private def d461 : DesubTree := (DR 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d461 = true := rfl
private def d456_l1 : List DesubTree := d461 :: d456_l2
private theorem d456_l1_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d456_l1 = true := checkDesubChildren_cons_of d461_ok d456_l2_ok
private def d462 : DesubTree := (DR 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl st_2623 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d462 = true := rfl
private def d456_l0 : List DesubTree := d462 :: d456_l1
private theorem d456_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d456_l0 = true := checkDesubChildren_cons_of d462_ok d456_l1_ok
private def d456 : DesubTree := BP 0 d456_l0
private theorem d456_ok : checkDesubTree certSigmaS1Tbl st_2623 (((A0.setS 0 0).setP 1 5).setS 1 0) d456 = true := checkDesubTree_branchP_of rfl d456_l0_ok
private def d455_l0 : List DesubTree := d456 :: d455_tl
private theorem d455_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 5) 1 T 0 d455_l0 = true := checkDesubChildren_cons_of d456_ok d455_tl_ok
private def d455 : DesubTree := BS 1 d455_l0
private theorem d455_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 5) d455 = true := checkDesubTree_branchS_of rfl d455_l0_ok
private def d444_l5 : List DesubTree := d455 :: d444_l6
private theorem d444_l5_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 5 d444_l5 = true := checkDesubChildren_cons_of d455_ok d444_l6_ok
private def d463 : DesubTree := (DG 2 1)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 4) d463 = true := rfl
private def d444_l4 : List DesubTree := d463 :: d444_l5
private theorem d444_l4_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 4 d444_l4 = true := checkDesubChildren_cons_of d463_ok d444_l5_ok
private def d464 : DesubTree := (DG 2 1)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 3) d464 = true := rfl
private def d444_l3 : List DesubTree := d464 :: d444_l4
private theorem d444_l3_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 3 d444_l3 = true := checkDesubChildren_cons_of d464_ok d444_l4_ok
private def d465 : DesubTree := (DG 2 1)
private theorem d465_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 2) d465 = true := rfl
private def d444_l2 : List DesubTree := d465 :: d444_l3
private theorem d444_l2_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 2 d444_l2 = true := checkDesubChildren_cons_of d465_ok d444_l3_ok
private def d466 : DesubTree := (DG 2 1)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 1) d466 = true := rfl
private def d444_l1 : List DesubTree := d466 :: d444_l2
private theorem d444_l1_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 1 d444_l1 = true := checkDesubChildren_cons_of d466_ok d444_l2_ok
private def d467 : DesubTree := (DG 2 1)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl st_2623 ((A0.setS 0 0).setP 1 0) d467 = true := rfl
private def d444_l0 : List DesubTree := d467 :: d444_l1
private theorem d444_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 (A0.setS 0 0) 1 F 0 d444_l0 = true := checkDesubChildren_cons_of d467_ok d444_l1_ok
private def d444 : DesubTree := BP 1 d444_l0
private theorem d444_ok : checkDesubTree certSigmaS1Tbl st_2623 (A0.setS 0 0) d444 = true := checkDesubTree_branchP_of rfl d444_l0_ok
private def d443_l0 : List DesubTree := d444 :: d443_tl
private theorem d443_l0_ok : checkDesubChildren certSigmaS1Tbl st_2623 A0 0 T 0 d443_l0 = true := checkDesubChildren_cons_of d444_ok d443_tl_ok
private def d443 : DesubTree := BS 0 d443_l0
private theorem d443_ok : checkDesubTree certSigmaS1Tbl st_2623 A0 d443 = true := checkDesubTree_branchS_of rfl d443_l0_ok
private theorem st_2623_ok : ∃ st mv, certSigmaS1Tbl.get 2623 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2623) (mv := MD d443) rfl (checkSigmaMove_desub_of rfl d443_ok)

private def st_2624 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d468_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl st_2624 A0 0 T 1 d468_tl = true := rfl
private def d469_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 692 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 693 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d469_tl_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 6 d469_tl = true := rfl
private def d470 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 691 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 692 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d470_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 5) d470 = true := rfl
private def d469_l5 : List DesubTree := d470 :: d469_tl
private theorem d469_l5_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 5 d469_l5 = true := checkDesubChildren_cons_of d470_ok d469_tl_ok
private def d471 : DesubTree := (DR 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 4) d471 = true := rfl
private def d469_l4 : List DesubTree := d471 :: d469_l5
private theorem d469_l4_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 4 d469_l4 = true := checkDesubChildren_cons_of d471_ok d469_l5_ok
private def d472 : DesubTree := (DR 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 3) d472 = true := rfl
private def d469_l3 : List DesubTree := d472 :: d469_l4
private theorem d469_l3_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 3 d469_l3 = true := checkDesubChildren_cons_of d472_ok d469_l4_ok
private def d473 : DesubTree := (DR 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 2) d473 = true := rfl
private def d469_l2 : List DesubTree := d473 :: d469_l3
private theorem d469_l2_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 2 d469_l2 = true := checkDesubChildren_cons_of d473_ok d469_l3_ok
private def d474 : DesubTree := (DR 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 1) d474 = true := rfl
private def d469_l1 : List DesubTree := d474 :: d469_l2
private theorem d469_l1_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 1 d469_l1 = true := checkDesubChildren_cons_of d474_ok d469_l2_ok
private def d475 : DesubTree := (DR 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl st_2624 ((A0.setS 0 0).setP 0 0) d475 = true := rfl
private def d469_l0 : List DesubTree := d475 :: d469_l1
private theorem d469_l0_ok : checkDesubChildren certSigmaS1Tbl st_2624 (A0.setS 0 0) 0 F 0 d469_l0 = true := checkDesubChildren_cons_of d475_ok d469_l1_ok
private def d469 : DesubTree := BP 0 d469_l0
private theorem d469_ok : checkDesubTree certSigmaS1Tbl st_2624 (A0.setS 0 0) d469 = true := checkDesubTree_branchP_of rfl d469_l0_ok
private def d468_l0 : List DesubTree := d469 :: d468_tl
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl st_2624 A0 0 T 0 d468_l0 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d468 : DesubTree := BS 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl st_2624 A0 d468 = true := checkDesubTree_branchS_of rfl d468_l0_ok
private theorem st_2624_ok : ∃ st mv, certSigmaS1Tbl.get 2624 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2624) (mv := MD d468) rfl (checkSigmaMove_desub_of rfl d468_ok)

private def st_2625 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d476_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d476_tl_ok : checkDesubChildren certSigmaS1Tbl st_2625 A0 0 T 0 d476_tl = true := rfl
private def d476 : DesubTree := BS 0 d476_tl
private theorem d476_ok : checkDesubTree certSigmaS1Tbl st_2625 A0 d476 = true := checkDesubTree_branchS_of rfl d476_tl_ok
private theorem st_2625_ok : ∃ st mv, certSigmaS1Tbl.get 2625 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2625) (mv := MD d476) rfl (checkSigmaMove_desub_of rfl d476_ok)

private def st_2626 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d477_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d477_tl_ok : checkDesubChildren certSigmaS1Tbl st_2626 A0 0 T 1 d477_tl = true := rfl
private def d478_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2747 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2748 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d478_tl_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 6 d478_tl = true := rfl
private def d479 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2747 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d479_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 5) d479 = true := rfl
private def d478_l5 : List DesubTree := d479 :: d478_tl
private theorem d478_l5_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 5 d478_l5 = true := checkDesubChildren_cons_of d479_ok d478_tl_ok
private def d480 : DesubTree := (DR 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 4) d480 = true := rfl
private def d478_l4 : List DesubTree := d480 :: d478_l5
private theorem d478_l4_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 4 d478_l4 = true := checkDesubChildren_cons_of d480_ok d478_l5_ok
private def d481 : DesubTree := (DR 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 3) d481 = true := rfl
private def d478_l3 : List DesubTree := d481 :: d478_l4
private theorem d478_l3_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 3 d478_l3 = true := checkDesubChildren_cons_of d481_ok d478_l4_ok
private def d482 : DesubTree := (DR 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 2) d482 = true := rfl
private def d478_l2 : List DesubTree := d482 :: d478_l3
private theorem d478_l2_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 2 d478_l2 = true := checkDesubChildren_cons_of d482_ok d478_l3_ok
private def d483 : DesubTree := (DR 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 1) d483 = true := rfl
private def d478_l1 : List DesubTree := d483 :: d478_l2
private theorem d478_l1_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 1 d478_l1 = true := checkDesubChildren_cons_of d483_ok d478_l2_ok
private def d484 : DesubTree := (DR 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl st_2626 ((A0.setS 0 0).setP 0 0) d484 = true := rfl
private def d478_l0 : List DesubTree := d484 :: d478_l1
private theorem d478_l0_ok : checkDesubChildren certSigmaS1Tbl st_2626 (A0.setS 0 0) 0 F 0 d478_l0 = true := checkDesubChildren_cons_of d484_ok d478_l1_ok
private def d478 : DesubTree := BP 0 d478_l0
private theorem d478_ok : checkDesubTree certSigmaS1Tbl st_2626 (A0.setS 0 0) d478 = true := checkDesubTree_branchP_of rfl d478_l0_ok
private def d477_l0 : List DesubTree := d478 :: d477_tl
private theorem d477_l0_ok : checkDesubChildren certSigmaS1Tbl st_2626 A0 0 T 0 d477_l0 = true := checkDesubChildren_cons_of d478_ok d477_tl_ok
private def d477 : DesubTree := BS 0 d477_l0
private theorem d477_ok : checkDesubTree certSigmaS1Tbl st_2626 A0 d477 = true := checkDesubTree_branchS_of rfl d477_l0_ok
private theorem st_2626_ok : ∃ st mv, certSigmaS1Tbl.get 2626 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2626) (mv := MD d477) rfl (checkSigmaMove_desub_of rfl d477_ok)

private def st_2627 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 7)
private def d485_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 A0 0 T 1 d485_tl = true := rfl
private def d486_tl : List DesubTree := []
private theorem d486_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 9 d486_tl = true := rfl
private def d487_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 8) 1 T 1 d487_tl = true := rfl
private def d488_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2750 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 1),(DG 3 1),(DN (SW 2751 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 6 d488_tl = true := rfl
private def d489 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 986 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 1),(DG 3 1),(DN (SW 2749 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 5) d489 = true := rfl
private def d488_l5 : List DesubTree := d489 :: d488_tl
private theorem d488_l5_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 5 d488_l5 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (DR 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 4) d490 = true := rfl
private def d488_l4 : List DesubTree := d490 :: d488_l5
private theorem d488_l4_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 4 d488_l4 = true := checkDesubChildren_cons_of d490_ok d488_l5_ok
private def d491 : DesubTree := (DR 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 3) d491 = true := rfl
private def d488_l3 : List DesubTree := d491 :: d488_l4
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 3 d488_l3 = true := checkDesubChildren_cons_of d491_ok d488_l4_ok
private def d492 : DesubTree := (DR 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 2) d492 = true := rfl
private def d488_l2 : List DesubTree := d492 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 2 d488_l2 = true := checkDesubChildren_cons_of d492_ok d488_l3_ok
private def d493 : DesubTree := (DR 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 1) d493 = true := rfl
private def d488_l1 : List DesubTree := d493 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 1 d488_l1 = true := checkDesubChildren_cons_of d493_ok d488_l2_ok
private def d494 : DesubTree := (DR 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 8).setS 1 0).setP 0 0) d494 = true := rfl
private def d488_l0 : List DesubTree := d494 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) 0 F 0 d488_l0 = true := checkDesubChildren_cons_of d494_ok d488_l1_ok
private def d488 : DesubTree := BP 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 8).setS 1 0) d488 = true := checkDesubTree_branchP_of rfl d488_l0_ok
private def d487_l0 : List DesubTree := d488 :: d487_tl
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 8) 1 T 0 d487_l0 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d487 : DesubTree := BS 1 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 8) d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def d486_l8 : List DesubTree := d487 :: d486_tl
private theorem d486_l8_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 8 d486_l8 = true := checkDesubChildren_cons_of d487_ok d486_tl_ok
private def d495 : DesubTree := (DG 2 1)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 7) d495 = true := rfl
private def d486_l7 : List DesubTree := d495 :: d486_l8
private theorem d486_l7_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 7 d486_l7 = true := checkDesubChildren_cons_of d495_ok d486_l8_ok
private def d496 : DesubTree := (DG 2 1)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 6) d496 = true := rfl
private def d486_l6 : List DesubTree := d496 :: d486_l7
private theorem d486_l6_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 6 d486_l6 = true := checkDesubChildren_cons_of d496_ok d486_l7_ok
private def d497_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d497_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 5) 1 T 1 d497_tl = true := rfl
private def d498_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 986 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 1),(DG 3 1),(DN (SW 2749 1 0 2 0 [4,6,5,7,0,2,1,3,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d498_tl_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 6 d498_tl = true := rfl
private def d499 : DesubTree := (BS 2 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 924 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DN (SW 970 0 1 2 0 [0,1,2,3,4,5,6,7,8]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d499_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 5) d499 = true := rfl
private def d498_l5 : List DesubTree := d499 :: d498_tl
private theorem d498_l5_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 5 d498_l5 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d500 : DesubTree := (DR 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 4) d500 = true := rfl
private def d498_l4 : List DesubTree := d500 :: d498_l5
private theorem d498_l4_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 4 d498_l4 = true := checkDesubChildren_cons_of d500_ok d498_l5_ok
private def d501 : DesubTree := (DR 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 3) d501 = true := rfl
private def d498_l3 : List DesubTree := d501 :: d498_l4
private theorem d498_l3_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 3 d498_l3 = true := checkDesubChildren_cons_of d501_ok d498_l4_ok
private def d502 : DesubTree := (DR 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 2) d502 = true := rfl
private def d498_l2 : List DesubTree := d502 :: d498_l3
private theorem d498_l2_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 2 d498_l2 = true := checkDesubChildren_cons_of d502_ok d498_l3_ok
private def d503 : DesubTree := (DR 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 1) d503 = true := rfl
private def d498_l1 : List DesubTree := d503 :: d498_l2
private theorem d498_l1_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 1 d498_l1 = true := checkDesubChildren_cons_of d503_ok d498_l2_ok
private def d504 : DesubTree := (DR 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl st_2627 ((((A0.setS 0 0).setP 1 5).setS 1 0).setP 0 0) d504 = true := rfl
private def d498_l0 : List DesubTree := d504 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) 0 F 0 d498_l0 = true := checkDesubChildren_cons_of d504_ok d498_l1_ok
private def d498 : DesubTree := BP 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS1Tbl st_2627 (((A0.setS 0 0).setP 1 5).setS 1 0) d498 = true := checkDesubTree_branchP_of rfl d498_l0_ok
private def d497_l0 : List DesubTree := d498 :: d497_tl
private theorem d497_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 5) 1 T 0 d497_l0 = true := checkDesubChildren_cons_of d498_ok d497_tl_ok
private def d497 : DesubTree := BS 1 d497_l0
private theorem d497_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 5) d497 = true := checkDesubTree_branchS_of rfl d497_l0_ok
private def d486_l5 : List DesubTree := d497 :: d486_l6
private theorem d486_l5_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 5 d486_l5 = true := checkDesubChildren_cons_of d497_ok d486_l6_ok
private def d505 : DesubTree := (DG 2 1)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 4) d505 = true := rfl
private def d486_l4 : List DesubTree := d505 :: d486_l5
private theorem d486_l4_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 4 d486_l4 = true := checkDesubChildren_cons_of d505_ok d486_l5_ok
private def d506 : DesubTree := (DG 2 1)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 3) d506 = true := rfl
private def d486_l3 : List DesubTree := d506 :: d486_l4
private theorem d486_l3_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 3 d486_l3 = true := checkDesubChildren_cons_of d506_ok d486_l4_ok
private def d507 : DesubTree := (DG 2 1)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 2) d507 = true := rfl
private def d486_l2 : List DesubTree := d507 :: d486_l3
private theorem d486_l2_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 2 d486_l2 = true := checkDesubChildren_cons_of d507_ok d486_l3_ok
private def d508 : DesubTree := (DG 2 1)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 1) d508 = true := rfl
private def d486_l1 : List DesubTree := d508 :: d486_l2
private theorem d486_l1_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 1 d486_l1 = true := checkDesubChildren_cons_of d508_ok d486_l2_ok
private def d509 : DesubTree := (DG 2 1)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl st_2627 ((A0.setS 0 0).setP 1 0) d509 = true := rfl
private def d486_l0 : List DesubTree := d509 :: d486_l1
private theorem d486_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 (A0.setS 0 0) 1 F 0 d486_l0 = true := checkDesubChildren_cons_of d509_ok d486_l1_ok
private def d486 : DesubTree := BP 1 d486_l0
private theorem d486_ok : checkDesubTree certSigmaS1Tbl st_2627 (A0.setS 0 0) d486 = true := checkDesubTree_branchP_of rfl d486_l0_ok
private def d485_l0 : List DesubTree := d486 :: d485_tl
private theorem d485_l0_ok : checkDesubChildren certSigmaS1Tbl st_2627 A0 0 T 0 d485_l0 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d485 : DesubTree := BS 0 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS1Tbl st_2627 A0 d485 = true := checkDesubTree_branchS_of rfl d485_l0_ok
private theorem st_2627_ok : ∃ st mv, certSigmaS1Tbl.get 2627 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2627) (mv := MD d485) rfl (checkSigmaMove_desub_of rfl d485_ok)

private def st_2628 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d510_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d510_tl_ok : checkDesubChildren certSigmaS1Tbl st_2628 A0 0 T 1 d510_tl = true := rfl
private def d511_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1179 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2752 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d511_tl_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 6 d511_tl = true := rfl
private def d512 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1171 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1179 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d512_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 5) d512 = true := rfl
private def d511_l5 : List DesubTree := d512 :: d511_tl
private theorem d511_l5_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 5 d511_l5 = true := checkDesubChildren_cons_of d512_ok d511_tl_ok
private def d513 : DesubTree := (DR 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 4) d513 = true := rfl
private def d511_l4 : List DesubTree := d513 :: d511_l5
private theorem d511_l4_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 4 d511_l4 = true := checkDesubChildren_cons_of d513_ok d511_l5_ok
private def d514 : DesubTree := (DR 0)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 3) d514 = true := rfl
private def d511_l3 : List DesubTree := d514 :: d511_l4
private theorem d511_l3_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 3 d511_l3 = true := checkDesubChildren_cons_of d514_ok d511_l4_ok
private def d515 : DesubTree := (DR 0)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 2) d515 = true := rfl
private def d511_l2 : List DesubTree := d515 :: d511_l3
private theorem d511_l2_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 2 d511_l2 = true := checkDesubChildren_cons_of d515_ok d511_l3_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 1) d516 = true := rfl
private def d511_l1 : List DesubTree := d516 :: d511_l2
private theorem d511_l1_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 1 d511_l1 = true := checkDesubChildren_cons_of d516_ok d511_l2_ok
private def d517 : DesubTree := (DR 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl st_2628 ((A0.setS 0 0).setP 0 0) d517 = true := rfl
private def d511_l0 : List DesubTree := d517 :: d511_l1
private theorem d511_l0_ok : checkDesubChildren certSigmaS1Tbl st_2628 (A0.setS 0 0) 0 F 0 d511_l0 = true := checkDesubChildren_cons_of d517_ok d511_l1_ok
private def d511 : DesubTree := BP 0 d511_l0
private theorem d511_ok : checkDesubTree certSigmaS1Tbl st_2628 (A0.setS 0 0) d511 = true := checkDesubTree_branchP_of rfl d511_l0_ok
private def d510_l0 : List DesubTree := d511 :: d510_tl
private theorem d510_l0_ok : checkDesubChildren certSigmaS1Tbl st_2628 A0 0 T 0 d510_l0 = true := checkDesubChildren_cons_of d511_ok d510_tl_ok
private def d510 : DesubTree := BS 0 d510_l0
private theorem d510_ok : checkDesubTree certSigmaS1Tbl st_2628 A0 d510 = true := checkDesubTree_branchS_of rfl d510_l0_ok
private theorem st_2628_ok : ∃ st mv, certSigmaS1Tbl.get 2628 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2628) (mv := MD d510) rfl (checkSigmaMove_desub_of rfl d510_ok)

private def st_2629 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d518_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d518_tl_ok : checkDesubChildren certSigmaS1Tbl st_2629 A0 0 T 1 d518_tl = true := rfl
private def d519_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2754 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2755 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d519_tl_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 6 d519_tl = true := rfl
private def d520 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2754 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d520_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 5) d520 = true := rfl
private def d519_l5 : List DesubTree := d520 :: d519_tl
private theorem d519_l5_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 5 d519_l5 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d521 : DesubTree := (DR 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 4) d521 = true := rfl
private def d519_l4 : List DesubTree := d521 :: d519_l5
private theorem d519_l4_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 4 d519_l4 = true := checkDesubChildren_cons_of d521_ok d519_l5_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 3) d522 = true := rfl
private def d519_l3 : List DesubTree := d522 :: d519_l4
private theorem d519_l3_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 3 d519_l3 = true := checkDesubChildren_cons_of d522_ok d519_l4_ok
private def d523 : DesubTree := (DR 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 2) d523 = true := rfl
private def d519_l2 : List DesubTree := d523 :: d519_l3
private theorem d519_l2_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 2 d519_l2 = true := checkDesubChildren_cons_of d523_ok d519_l3_ok
private def d524 : DesubTree := (DR 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 1) d524 = true := rfl
private def d519_l1 : List DesubTree := d524 :: d519_l2
private theorem d519_l1_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 1 d519_l1 = true := checkDesubChildren_cons_of d524_ok d519_l2_ok
private def d525 : DesubTree := (DR 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl st_2629 ((A0.setS 0 0).setP 0 0) d525 = true := rfl
private def d519_l0 : List DesubTree := d525 :: d519_l1
private theorem d519_l0_ok : checkDesubChildren certSigmaS1Tbl st_2629 (A0.setS 0 0) 0 F 0 d519_l0 = true := checkDesubChildren_cons_of d525_ok d519_l1_ok
private def d519 : DesubTree := BP 0 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS1Tbl st_2629 (A0.setS 0 0) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d518_l0 : List DesubTree := d519 :: d518_tl
private theorem d518_l0_ok : checkDesubChildren certSigmaS1Tbl st_2629 A0 0 T 0 d518_l0 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d518 : DesubTree := BS 0 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS1Tbl st_2629 A0 d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private theorem st_2629_ok : ∃ st mv, certSigmaS1Tbl.get 2629 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2629) (mv := MD d518) rfl (checkSigmaMove_desub_of rfl d518_ok)

private def st_2630 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d526_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS1Tbl st_2630 A0 0 T 1 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2756 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1),(DG 3 1),(DN (SW 2757 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d527_tl_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 6 d527_tl = true := rfl
private def d528 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1195 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 2756 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d528_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 5) d528 = true := rfl
private def d527_l5 : List DesubTree := d528 :: d527_tl
private theorem d527_l5_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 5 d527_l5 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DR 0)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 4) d529 = true := rfl
private def d527_l4 : List DesubTree := d529 :: d527_l5
private theorem d527_l4_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 4 d527_l4 = true := checkDesubChildren_cons_of d529_ok d527_l5_ok
private def d530 : DesubTree := (DR 0)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 3) d530 = true := rfl
private def d527_l3 : List DesubTree := d530 :: d527_l4
private theorem d527_l3_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 3 d527_l3 = true := checkDesubChildren_cons_of d530_ok d527_l4_ok
private def d531 : DesubTree := (DR 0)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 2) d531 = true := rfl
private def d527_l2 : List DesubTree := d531 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 2 d527_l2 = true := checkDesubChildren_cons_of d531_ok d527_l3_ok
private def d532 : DesubTree := (DR 0)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 1) d532 = true := rfl
private def d527_l1 : List DesubTree := d532 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 1 d527_l1 = true := checkDesubChildren_cons_of d532_ok d527_l2_ok
private def d533 : DesubTree := (DR 0)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl st_2630 ((A0.setS 0 0).setP 0 0) d533 = true := rfl
private def d527_l0 : List DesubTree := d533 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS1Tbl st_2630 (A0.setS 0 0) 0 F 0 d527_l0 = true := checkDesubChildren_cons_of d533_ok d527_l1_ok
private def d527 : DesubTree := BP 0 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS1Tbl st_2630 (A0.setS 0 0) d527 = true := checkDesubTree_branchP_of rfl d527_l0_ok
private def d526_l0 : List DesubTree := d527 :: d526_tl
private theorem d526_l0_ok : checkDesubChildren certSigmaS1Tbl st_2630 A0 0 T 0 d526_l0 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d526 : DesubTree := BS 0 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS1Tbl st_2630 A0 d526 = true := checkDesubTree_branchS_of rfl d526_l0_ok
private theorem st_2630_ok : ∃ st mv, certSigmaS1Tbl.get 2630 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2630) (mv := MD d526) rfl (checkSigmaMove_desub_of rfl d526_ok)

private def st_2631 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T])] 7)
private def d534_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d534_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 A0 0 F 3 d534_tl = true := rfl
private def d535_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d535_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 8 d535_tl = true := rfl
private def d536_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 7) 1 F 3 d536_tl = true := rfl
private def d537_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 647 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 648 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d537_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d537_tl = true := rfl
private def d538 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 646 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d538 = true := rfl
private def d537_l4 : List DesubTree := d538 :: d537_tl
private theorem d537_l4_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d537_l4 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d539 = true := rfl
private def d537_l3 : List DesubTree := d539 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d537_l3 = true := checkDesubChildren_cons_of d539_ok d537_l4_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d540 = true := rfl
private def d537_l2 : List DesubTree := d540 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d537_l2 = true := checkDesubChildren_cons_of d540_ok d537_l3_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d541 = true := rfl
private def d537_l1 : List DesubTree := d541 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d537_l1 = true := checkDesubChildren_cons_of d541_ok d537_l2_ok
private def d542 : DesubTree := (DG 1 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d542 = true := rfl
private def d537_l0 : List DesubTree := d542 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d537_l0 = true := checkDesubChildren_cons_of d542_ok d537_l1_ok
private def d537 : DesubTree := BS 0 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 2) d537 = true := checkDesubTree_branchS_of rfl d537_l0_ok
private def d536_l2 : List DesubTree := d537 :: d536_tl
private theorem d536_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 7) 1 F 2 d536_l2 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d543 : DesubTree := (DR 4)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 1) d543 = true := rfl
private def d536_l1 : List DesubTree := d543 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 7) 1 F 1 d536_l1 = true := checkDesubChildren_cons_of d543_ok d536_l2_ok
private def d544 : DesubTree := (DR 4)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 7).setP 1 0) d544 = true := rfl
private def d536_l0 : List DesubTree := d544 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 7) 1 F 0 d536_l0 = true := checkDesubChildren_cons_of d544_ok d536_l1_ok
private def d536 : DesubTree := BP 1 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 7) d536 = true := checkDesubTree_branchP_of rfl d536_l0_ok
private def d535_l7 : List DesubTree := d536 :: d535_tl
private theorem d535_l7_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 7 d535_l7 = true := checkDesubChildren_cons_of d536_ok d535_tl_ok
private def d545 : DesubTree := (DG 2 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 6) d545 = true := rfl
private def d535_l6 : List DesubTree := d545 :: d535_l7
private theorem d535_l6_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 6 d535_l6 = true := checkDesubChildren_cons_of d545_ok d535_l7_ok
private def d546 : DesubTree := (DG 2 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 5) d546 = true := rfl
private def d535_l5 : List DesubTree := d546 :: d535_l6
private theorem d535_l5_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 5 d535_l5 = true := checkDesubChildren_cons_of d546_ok d535_l6_ok
private def d547_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 4) 1 F 3 d547_tl = true := rfl
private def d548_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 645 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 646 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d548_tl = true := rfl
private def d549 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 643 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 644 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d549_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d549 = true := rfl
private def d548_l4 : List DesubTree := d549 :: d548_tl
private theorem d548_l4_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d548_l4 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d550 = true := rfl
private def d548_l3 : List DesubTree := d550 :: d548_l4
private theorem d548_l3_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d548_l3 = true := checkDesubChildren_cons_of d550_ok d548_l4_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d551 = true := rfl
private def d548_l2 : List DesubTree := d551 :: d548_l3
private theorem d548_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d548_l2 = true := checkDesubChildren_cons_of d551_ok d548_l3_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d552 = true := rfl
private def d548_l1 : List DesubTree := d552 :: d548_l2
private theorem d548_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d548_l1 = true := checkDesubChildren_cons_of d552_ok d548_l2_ok
private def d553 : DesubTree := (DG 1 0)
private theorem d553_ok : checkDesubTree certSigmaS1Tbl st_2631 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d553 = true := rfl
private def d548_l0 : List DesubTree := d553 :: d548_l1
private theorem d548_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d548_l0 = true := checkDesubChildren_cons_of d553_ok d548_l1_ok
private def d548 : DesubTree := BS 0 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 2) d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def d547_l2 : List DesubTree := d548 :: d547_tl
private theorem d547_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 4) 1 F 2 d547_l2 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d554 : DesubTree := (DR 4)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 1) d554 = true := rfl
private def d547_l1 : List DesubTree := d554 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 4) 1 F 1 d547_l1 = true := checkDesubChildren_cons_of d554_ok d547_l2_ok
private def d555 : DesubTree := (DR 4)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl st_2631 (((A0.setP 0 2).setS 1 4).setP 1 0) d555 = true := rfl
private def d547_l0 : List DesubTree := d555 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 4) 1 F 0 d547_l0 = true := checkDesubChildren_cons_of d555_ok d547_l1_ok
private def d547 : DesubTree := BP 1 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 4) d547 = true := checkDesubTree_branchP_of rfl d547_l0_ok
private def d535_l4 : List DesubTree := d547 :: d535_l5
private theorem d535_l4_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 4 d535_l4 = true := checkDesubChildren_cons_of d547_ok d535_l5_ok
private def d556 : DesubTree := (DG 2 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 3) d556 = true := rfl
private def d535_l3 : List DesubTree := d556 :: d535_l4
private theorem d535_l3_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 3 d535_l3 = true := checkDesubChildren_cons_of d556_ok d535_l4_ok
private def d557 : DesubTree := (DG 2 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 2) d557 = true := rfl
private def d535_l2 : List DesubTree := d557 :: d535_l3
private theorem d535_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 2 d535_l2 = true := checkDesubChildren_cons_of d557_ok d535_l3_ok
private def d558 : DesubTree := (DG 2 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 1) d558 = true := rfl
private def d535_l1 : List DesubTree := d558 :: d535_l2
private theorem d535_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 1 d535_l1 = true := checkDesubChildren_cons_of d558_ok d535_l2_ok
private def d559 : DesubTree := (DG 2 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl st_2631 ((A0.setP 0 2).setS 1 0) d559 = true := rfl
private def d535_l0 : List DesubTree := d559 :: d535_l1
private theorem d535_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 (A0.setP 0 2) 1 T 0 d535_l0 = true := checkDesubChildren_cons_of d559_ok d535_l1_ok
private def d535 : DesubTree := BS 1 d535_l0
private theorem d535_ok : checkDesubTree certSigmaS1Tbl st_2631 (A0.setP 0 2) d535 = true := checkDesubTree_branchS_of rfl d535_l0_ok
private def d534_l2 : List DesubTree := d535 :: d534_tl
private theorem d534_l2_ok : checkDesubChildren certSigmaS1Tbl st_2631 A0 0 F 2 d534_l2 = true := checkDesubChildren_cons_of d535_ok d534_tl_ok
private def d560 : DesubTree := (DR 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl st_2631 (A0.setP 0 1) d560 = true := rfl
private def d534_l1 : List DesubTree := d560 :: d534_l2
private theorem d534_l1_ok : checkDesubChildren certSigmaS1Tbl st_2631 A0 0 F 1 d534_l1 = true := checkDesubChildren_cons_of d560_ok d534_l2_ok
private def d561 : DesubTree := (DR 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl st_2631 (A0.setP 0 0) d561 = true := rfl
private def d534_l0 : List DesubTree := d561 :: d534_l1
private theorem d534_l0_ok : checkDesubChildren certSigmaS1Tbl st_2631 A0 0 F 0 d534_l0 = true := checkDesubChildren_cons_of d561_ok d534_l1_ok
private def d534 : DesubTree := BP 0 d534_l0
private theorem d534_ok : checkDesubTree certSigmaS1Tbl st_2631 A0 d534 = true := checkDesubTree_branchP_of rfl d534_l0_ok
private theorem st_2631_ok : ∃ st mv, certSigmaS1Tbl.get 2631 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2631) (mv := MD d534) rfl (checkSigmaMove_desub_of rfl d534_ok)

private def st_2632 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d562_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d562_tl_ok : checkDesubChildren certSigmaS1Tbl st_2632 A0 0 F 3 d562_tl = true := rfl
private def d563_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 650 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 651 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d563_tl_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 5 d563_tl = true := rfl
private def d564 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 649 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 650 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d564_ok : checkDesubTree certSigmaS1Tbl st_2632 ((A0.setP 0 2).setS 0 4) d564 = true := rfl
private def d563_l4 : List DesubTree := d564 :: d563_tl
private theorem d563_l4_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 4 d563_l4 = true := checkDesubChildren_cons_of d564_ok d563_tl_ok
private def d565 : DesubTree := (DL 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl st_2632 ((A0.setP 0 2).setS 0 3) d565 = true := rfl
private def d563_l3 : List DesubTree := d565 :: d563_l4
private theorem d563_l3_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 3 d563_l3 = true := checkDesubChildren_cons_of d565_ok d563_l4_ok
private def d566 : DesubTree := (DL 0)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl st_2632 ((A0.setP 0 2).setS 0 2) d566 = true := rfl
private def d563_l2 : List DesubTree := d566 :: d563_l3
private theorem d563_l2_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 2 d563_l2 = true := checkDesubChildren_cons_of d566_ok d563_l3_ok
private def d567 : DesubTree := (DL 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl st_2632 ((A0.setP 0 2).setS 0 1) d567 = true := rfl
private def d563_l1 : List DesubTree := d567 :: d563_l2
private theorem d563_l1_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 1 d563_l1 = true := checkDesubChildren_cons_of d567_ok d563_l2_ok
private def d568 : DesubTree := (DG 1 0)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl st_2632 ((A0.setP 0 2).setS 0 0) d568 = true := rfl
private def d563_l0 : List DesubTree := d568 :: d563_l1
private theorem d563_l0_ok : checkDesubChildren certSigmaS1Tbl st_2632 (A0.setP 0 2) 0 T 0 d563_l0 = true := checkDesubChildren_cons_of d568_ok d563_l1_ok
private def d563 : DesubTree := BS 0 d563_l0
private theorem d563_ok : checkDesubTree certSigmaS1Tbl st_2632 (A0.setP 0 2) d563 = true := checkDesubTree_branchS_of rfl d563_l0_ok
private def d562_l2 : List DesubTree := d563 :: d562_tl
private theorem d562_l2_ok : checkDesubChildren certSigmaS1Tbl st_2632 A0 0 F 2 d562_l2 = true := checkDesubChildren_cons_of d563_ok d562_tl_ok
private def d569 : DesubTree := (DR 0)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl st_2632 (A0.setP 0 1) d569 = true := rfl
private def d562_l1 : List DesubTree := d569 :: d562_l2
private theorem d562_l1_ok : checkDesubChildren certSigmaS1Tbl st_2632 A0 0 F 1 d562_l1 = true := checkDesubChildren_cons_of d569_ok d562_l2_ok
private def d570 : DesubTree := (DR 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl st_2632 (A0.setP 0 0) d570 = true := rfl
private def d562_l0 : List DesubTree := d570 :: d562_l1
private theorem d562_l0_ok : checkDesubChildren certSigmaS1Tbl st_2632 A0 0 F 0 d562_l0 = true := checkDesubChildren_cons_of d570_ok d562_l1_ok
private def d562 : DesubTree := BP 0 d562_l0
private theorem d562_ok : checkDesubTree certSigmaS1Tbl st_2632 A0 d562 = true := checkDesubTree_branchP_of rfl d562_l0_ok
private theorem st_2632_ok : ∃ st mv, certSigmaS1Tbl.get 2632 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2632) (mv := MD d562) rfl (checkSigmaMove_desub_of rfl d562_ok)

private def st_2633 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d571_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d571_tl_ok : checkDesubChildren certSigmaS1Tbl st_2633 A0 0 F 3 d571_tl = true := rfl
private def d572_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2693 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d572_tl_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 5 d572_tl = true := rfl
private def d573 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2692 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2693 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d573_ok : checkDesubTree certSigmaS1Tbl st_2633 ((A0.setP 0 2).setS 0 4) d573 = true := rfl
private def d572_l4 : List DesubTree := d573 :: d572_tl
private theorem d572_l4_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 4 d572_l4 = true := checkDesubChildren_cons_of d573_ok d572_tl_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl st_2633 ((A0.setP 0 2).setS 0 3) d574 = true := rfl
private def d572_l3 : List DesubTree := d574 :: d572_l4
private theorem d572_l3_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 3 d572_l3 = true := checkDesubChildren_cons_of d574_ok d572_l4_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl st_2633 ((A0.setP 0 2).setS 0 2) d575 = true := rfl
private def d572_l2 : List DesubTree := d575 :: d572_l3
private theorem d572_l2_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 2 d572_l2 = true := checkDesubChildren_cons_of d575_ok d572_l3_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl st_2633 ((A0.setP 0 2).setS 0 1) d576 = true := rfl
private def d572_l1 : List DesubTree := d576 :: d572_l2
private theorem d572_l1_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 1 d572_l1 = true := checkDesubChildren_cons_of d576_ok d572_l2_ok
private def d577 : DesubTree := (DG 1 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl st_2633 ((A0.setP 0 2).setS 0 0) d577 = true := rfl
private def d572_l0 : List DesubTree := d577 :: d572_l1
private theorem d572_l0_ok : checkDesubChildren certSigmaS1Tbl st_2633 (A0.setP 0 2) 0 T 0 d572_l0 = true := checkDesubChildren_cons_of d577_ok d572_l1_ok
private def d572 : DesubTree := BS 0 d572_l0
private theorem d572_ok : checkDesubTree certSigmaS1Tbl st_2633 (A0.setP 0 2) d572 = true := checkDesubTree_branchS_of rfl d572_l0_ok
private def d571_l2 : List DesubTree := d572 :: d571_tl
private theorem d571_l2_ok : checkDesubChildren certSigmaS1Tbl st_2633 A0 0 F 2 d571_l2 = true := checkDesubChildren_cons_of d572_ok d571_tl_ok
private def d578 : DesubTree := (DR 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl st_2633 (A0.setP 0 1) d578 = true := rfl
private def d571_l1 : List DesubTree := d578 :: d571_l2
private theorem d571_l1_ok : checkDesubChildren certSigmaS1Tbl st_2633 A0 0 F 1 d571_l1 = true := checkDesubChildren_cons_of d578_ok d571_l2_ok
private def d579 : DesubTree := (DR 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl st_2633 (A0.setP 0 0) d579 = true := rfl
private def d571_l0 : List DesubTree := d579 :: d571_l1
private theorem d571_l0_ok : checkDesubChildren certSigmaS1Tbl st_2633 A0 0 F 0 d571_l0 = true := checkDesubChildren_cons_of d579_ok d571_l1_ok
private def d571 : DesubTree := BP 0 d571_l0
private theorem d571_ok : checkDesubTree certSigmaS1Tbl st_2633 A0 d571 = true := checkDesubTree_branchP_of rfl d571_l0_ok
private theorem st_2633_ok : ∃ st mv, certSigmaS1Tbl.get 2633 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2633) (mv := MD d571) rfl (checkSigmaMove_desub_of rfl d571_ok)

private def st_2634 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d580_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d580_tl_ok : checkDesubChildren certSigmaS1Tbl st_2634 A0 0 F 3 d580_tl = true := rfl
private def d581_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2696 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 5 d581_tl = true := rfl
private def d582 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d582_ok : checkDesubTree certSigmaS1Tbl st_2634 ((A0.setP 0 2).setS 0 4) d582 = true := rfl
private def d581_l4 : List DesubTree := d582 :: d581_tl
private theorem d581_l4_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 4 d581_l4 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d583 : DesubTree := (DL 0)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl st_2634 ((A0.setP 0 2).setS 0 3) d583 = true := rfl
private def d581_l3 : List DesubTree := d583 :: d581_l4
private theorem d581_l3_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 3 d581_l3 = true := checkDesubChildren_cons_of d583_ok d581_l4_ok
private def d584 : DesubTree := (DL 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl st_2634 ((A0.setP 0 2).setS 0 2) d584 = true := rfl
private def d581_l2 : List DesubTree := d584 :: d581_l3
private theorem d581_l2_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 2 d581_l2 = true := checkDesubChildren_cons_of d584_ok d581_l3_ok
private def d585 : DesubTree := (DL 0)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl st_2634 ((A0.setP 0 2).setS 0 1) d585 = true := rfl
private def d581_l1 : List DesubTree := d585 :: d581_l2
private theorem d581_l1_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 1 d581_l1 = true := checkDesubChildren_cons_of d585_ok d581_l2_ok
private def d586 : DesubTree := (DG 1 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl st_2634 ((A0.setP 0 2).setS 0 0) d586 = true := rfl
private def d581_l0 : List DesubTree := d586 :: d581_l1
private theorem d581_l0_ok : checkDesubChildren certSigmaS1Tbl st_2634 (A0.setP 0 2) 0 T 0 d581_l0 = true := checkDesubChildren_cons_of d586_ok d581_l1_ok
private def d581 : DesubTree := BS 0 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS1Tbl st_2634 (A0.setP 0 2) d581 = true := checkDesubTree_branchS_of rfl d581_l0_ok
private def d580_l2 : List DesubTree := d581 :: d580_tl
private theorem d580_l2_ok : checkDesubChildren certSigmaS1Tbl st_2634 A0 0 F 2 d580_l2 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d587 : DesubTree := (DR 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl st_2634 (A0.setP 0 1) d587 = true := rfl
private def d580_l1 : List DesubTree := d587 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS1Tbl st_2634 A0 0 F 1 d580_l1 = true := checkDesubChildren_cons_of d587_ok d580_l2_ok
private def d588 : DesubTree := (DR 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl st_2634 (A0.setP 0 0) d588 = true := rfl
private def d580_l0 : List DesubTree := d588 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS1Tbl st_2634 A0 0 F 0 d580_l0 = true := checkDesubChildren_cons_of d588_ok d580_l1_ok
private def d580 : DesubTree := BP 0 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS1Tbl st_2634 A0 d580 = true := checkDesubTree_branchP_of rfl d580_l0_ok
private theorem st_2634_ok : ∃ st mv, certSigmaS1Tbl.get 2634 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2634) (mv := MD d580) rfl (checkSigmaMove_desub_of rfl d580_ok)

private def st_2635 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 3)
private def d589_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS1Tbl st_2635 A0 0 F 3 d589_tl = true := rfl
private def d590_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 654 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 655 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 5 d590_tl = true := rfl
private def d591 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 652 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 653 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl st_2635 ((A0.setP 0 2).setS 0 4) d591 = true := rfl
private def d590_l4 : List DesubTree := d591 :: d590_tl
private theorem d590_l4_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 4 d590_l4 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl st_2635 ((A0.setP 0 2).setS 0 3) d592 = true := rfl
private def d590_l3 : List DesubTree := d592 :: d590_l4
private theorem d590_l3_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 3 d590_l3 = true := checkDesubChildren_cons_of d592_ok d590_l4_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl st_2635 ((A0.setP 0 2).setS 0 2) d593 = true := rfl
private def d590_l2 : List DesubTree := d593 :: d590_l3
private theorem d590_l2_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 2 d590_l2 = true := checkDesubChildren_cons_of d593_ok d590_l3_ok
private def d594 : DesubTree := (DL 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl st_2635 ((A0.setP 0 2).setS 0 1) d594 = true := rfl
private def d590_l1 : List DesubTree := d594 :: d590_l2
private theorem d590_l1_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 1 d590_l1 = true := checkDesubChildren_cons_of d594_ok d590_l2_ok
private def d595 : DesubTree := (DL 1)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl st_2635 ((A0.setP 0 2).setS 0 0) d595 = true := rfl
private def d590_l0 : List DesubTree := d595 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS1Tbl st_2635 (A0.setP 0 2) 0 T 0 d590_l0 = true := checkDesubChildren_cons_of d595_ok d590_l1_ok
private def d590 : DesubTree := BS 0 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS1Tbl st_2635 (A0.setP 0 2) d590 = true := checkDesubTree_branchS_of rfl d590_l0_ok
private def d589_l2 : List DesubTree := d590 :: d589_tl
private theorem d589_l2_ok : checkDesubChildren certSigmaS1Tbl st_2635 A0 0 F 2 d589_l2 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d596 : DesubTree := (DR 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl st_2635 (A0.setP 0 1) d596 = true := rfl
private def d589_l1 : List DesubTree := d596 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS1Tbl st_2635 A0 0 F 1 d589_l1 = true := checkDesubChildren_cons_of d596_ok d589_l2_ok
private def d597 : DesubTree := (DR 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl st_2635 (A0.setP 0 0) d597 = true := rfl
private def d589_l0 : List DesubTree := d597 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS1Tbl st_2635 A0 0 F 0 d589_l0 = true := checkDesubChildren_cons_of d597_ok d589_l1_ok
private def d589 : DesubTree := BP 0 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS1Tbl st_2635 A0 d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private theorem st_2635_ok : ∃ st mv, certSigmaS1Tbl.get 2635 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2635) (mv := MD d589) rfl (checkSigmaMove_desub_of rfl d589_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 2676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2677 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 2636 sl4 = true := rfl

private def st_2637 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def d598_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS1Tbl st_2637 A0 0 F 3 d598_tl = true := rfl
private def d599_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1219 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1222 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 5 d599_tl = true := rfl
private def d600 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1210 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 1216 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d600_ok : checkDesubTree certSigmaS1Tbl st_2637 ((A0.setP 0 2).setS 0 4) d600 = true := rfl
private def d599_l4 : List DesubTree := d600 :: d599_tl
private theorem d599_l4_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 4 d599_l4 = true := checkDesubChildren_cons_of d600_ok d599_tl_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl st_2637 ((A0.setP 0 2).setS 0 3) d601 = true := rfl
private def d599_l3 : List DesubTree := d601 :: d599_l4
private theorem d599_l3_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 3 d599_l3 = true := checkDesubChildren_cons_of d601_ok d599_l4_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl st_2637 ((A0.setP 0 2).setS 0 2) d602 = true := rfl
private def d599_l2 : List DesubTree := d602 :: d599_l3
private theorem d599_l2_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 2 d599_l2 = true := checkDesubChildren_cons_of d602_ok d599_l3_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl st_2637 ((A0.setP 0 2).setS 0 1) d603 = true := rfl
private def d599_l1 : List DesubTree := d603 :: d599_l2
private theorem d599_l1_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 1 d599_l1 = true := checkDesubChildren_cons_of d603_ok d599_l2_ok
private def d604 : DesubTree := (DL 1)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl st_2637 ((A0.setP 0 2).setS 0 0) d604 = true := rfl
private def d599_l0 : List DesubTree := d604 :: d599_l1
private theorem d599_l0_ok : checkDesubChildren certSigmaS1Tbl st_2637 (A0.setP 0 2) 0 T 0 d599_l0 = true := checkDesubChildren_cons_of d604_ok d599_l1_ok
private def d599 : DesubTree := BS 0 d599_l0
private theorem d599_ok : checkDesubTree certSigmaS1Tbl st_2637 (A0.setP 0 2) d599 = true := checkDesubTree_branchS_of rfl d599_l0_ok
private def d598_l2 : List DesubTree := d599 :: d598_tl
private theorem d598_l2_ok : checkDesubChildren certSigmaS1Tbl st_2637 A0 0 F 2 d598_l2 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d605 : DesubTree := (DR 0)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl st_2637 (A0.setP 0 1) d605 = true := rfl
private def d598_l1 : List DesubTree := d605 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS1Tbl st_2637 A0 0 F 1 d598_l1 = true := checkDesubChildren_cons_of d605_ok d598_l2_ok
private def d606 : DesubTree := (DR 0)
private theorem d606_ok : checkDesubTree certSigmaS1Tbl st_2637 (A0.setP 0 0) d606 = true := rfl
private def d598_l0 : List DesubTree := d606 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS1Tbl st_2637 A0 0 F 0 d598_l0 = true := checkDesubChildren_cons_of d606_ok d598_l1_ok
private def d598 : DesubTree := BP 0 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS1Tbl st_2637 A0 d598 = true := checkDesubTree_branchP_of rfl d598_l0_ok
private theorem st_2637_ok : ∃ st mv, certSigmaS1Tbl.get 2637 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2637) (mv := MD d598) rfl (checkSigmaMove_desub_of rfl d598_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 2684 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2685 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 2686 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DN (SW 1924 0 0 0 0 [0,1,2])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 2638 sl5 = true := rfl

private def st_2640 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d607_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS1Tbl st_2640 A0 0 F 3 d607_tl = true := rfl
private def d608_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1225 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1230 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 5 d608_tl = true := rfl
private def d609 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2698 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 2699 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d609_ok : checkDesubTree certSigmaS1Tbl st_2640 ((A0.setP 0 2).setS 0 4) d609 = true := rfl
private def d608_l4 : List DesubTree := d609 :: d608_tl
private theorem d608_l4_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl st_2640 ((A0.setP 0 2).setS 0 3) d610 = true := rfl
private def d608_l3 : List DesubTree := d610 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d610_ok d608_l4_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl st_2640 ((A0.setP 0 2).setS 0 2) d611 = true := rfl
private def d608_l2 : List DesubTree := d611 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d611_ok d608_l3_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl st_2640 ((A0.setP 0 2).setS 0 1) d612 = true := rfl
private def d608_l1 : List DesubTree := d612 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d612_ok d608_l2_ok
private def d613 : DesubTree := (DL 1)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl st_2640 ((A0.setP 0 2).setS 0 0) d613 = true := rfl
private def d608_l0 : List DesubTree := d613 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS1Tbl st_2640 (A0.setP 0 2) 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d613_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS1Tbl st_2640 (A0.setP 0 2) d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def d607_l2 : List DesubTree := d608 :: d607_tl
private theorem d607_l2_ok : checkDesubChildren certSigmaS1Tbl st_2640 A0 0 F 2 d607_l2 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d614 : DesubTree := (DR 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl st_2640 (A0.setP 0 1) d614 = true := rfl
private def d607_l1 : List DesubTree := d614 :: d607_l2
private theorem d607_l1_ok : checkDesubChildren certSigmaS1Tbl st_2640 A0 0 F 1 d607_l1 = true := checkDesubChildren_cons_of d614_ok d607_l2_ok
private def d615 : DesubTree := (DR 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl st_2640 (A0.setP 0 0) d615 = true := rfl
private def d607_l0 : List DesubTree := d615 :: d607_l1
private theorem d607_l0_ok : checkDesubChildren certSigmaS1Tbl st_2640 A0 0 F 0 d607_l0 = true := checkDesubChildren_cons_of d615_ok d607_l1_ok
private def d607 : DesubTree := BP 0 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS1Tbl st_2640 A0 d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private theorem st_2640_ok : ∃ st mv, certSigmaS1Tbl.get 2640 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2640) (mv := MD d607) rfl (checkSigmaMove_desub_of rfl d607_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 2700 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 1234 0 0 0 0 [0,1,2,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 2701 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2702 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 2641 sl6 = true := rfl

private def st_2643 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 7)
private def d616_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 8 d616_tl = true := rfl
private def d617_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl st_2643 (A0.setS 0 7) 1 F 3 d617_tl = true := rfl
private def d618_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 656 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS1Tbl st_2643 ((A0.setS 0 7).setP 1 2) 1 T 0 d618_tl = true := rfl
private def d618 : DesubTree := BS 1 d618_tl
private theorem d618_ok : checkDesubTree certSigmaS1Tbl st_2643 ((A0.setS 0 7).setP 1 2) d618 = true := checkDesubTree_branchS_of rfl d618_tl_ok
private def d617_l2 : List DesubTree := d618 :: d617_tl
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl st_2643 (A0.setS 0 7) 1 F 2 d617_l2 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DG 2 1)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl st_2643 ((A0.setS 0 7).setP 1 1) d619 = true := rfl
private def d617_l1 : List DesubTree := d619 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl st_2643 (A0.setS 0 7) 1 F 1 d617_l1 = true := checkDesubChildren_cons_of d619_ok d617_l2_ok
private def d620 : DesubTree := (DG 2 1)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl st_2643 ((A0.setS 0 7).setP 1 0) d620 = true := rfl
private def d617_l0 : List DesubTree := d620 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl st_2643 (A0.setS 0 7) 1 F 0 d617_l0 = true := checkDesubChildren_cons_of d620_ok d617_l1_ok
private def d617 : DesubTree := BP 1 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 7) d617 = true := checkDesubTree_branchP_of rfl d617_l0_ok
private def d616_l7 : List DesubTree := d617 :: d616_tl
private theorem d616_l7_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 7 d616_l7 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d621 : DesubTree := (DL 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 6) d621 = true := rfl
private def d616_l6 : List DesubTree := d621 :: d616_l7
private theorem d616_l6_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 6 d616_l6 = true := checkDesubChildren_cons_of d621_ok d616_l7_ok
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 5) d622 = true := rfl
private def d616_l5 : List DesubTree := d622 :: d616_l6
private theorem d616_l5_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 5 d616_l5 = true := checkDesubChildren_cons_of d622_ok d616_l6_ok
private def d623 : DesubTree := (DL 0)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 4) d623 = true := rfl
private def d616_l4 : List DesubTree := d623 :: d616_l5
private theorem d616_l4_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 4 d616_l4 = true := checkDesubChildren_cons_of d623_ok d616_l5_ok
private def d624 : DesubTree := (DL 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 3) d624 = true := rfl
private def d616_l3 : List DesubTree := d624 :: d616_l4
private theorem d616_l3_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 3 d616_l3 = true := checkDesubChildren_cons_of d624_ok d616_l4_ok
private def d625 : DesubTree := (DL 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 2) d625 = true := rfl
private def d616_l2 : List DesubTree := d625 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 2 d616_l2 = true := checkDesubChildren_cons_of d625_ok d616_l3_ok
private def d626 : DesubTree := (DL 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 1) d626 = true := rfl
private def d616_l1 : List DesubTree := d626 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 1 d616_l1 = true := checkDesubChildren_cons_of d626_ok d616_l2_ok
private def d627 : DesubTree := (DL 0)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl st_2643 (A0.setS 0 0) d627 = true := rfl
private def d616_l0 : List DesubTree := d627 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl st_2643 A0 0 T 0 d616_l0 = true := checkDesubChildren_cons_of d627_ok d616_l1_ok
private def d616 : DesubTree := BS 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl st_2643 A0 d616 = true := checkDesubTree_branchS_of rfl d616_l0_ok
private theorem st_2643_ok : ∃ st mv, certSigmaS1Tbl.get 2643 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2643) (mv := MD d616) rfl (checkSigmaMove_desub_of rfl d616_ok)

private def st_2644 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d628_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DN (SW 657 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d628_tl_ok : checkDesubChildren certSigmaS1Tbl st_2644 A0 0 T 0 d628_tl = true := rfl
private def d628 : DesubTree := BS 0 d628_tl
private theorem d628_ok : checkDesubTree certSigmaS1Tbl st_2644 A0 d628 = true := checkDesubTree_branchS_of rfl d628_tl_ok
private theorem st_2644_ok : ∃ st mv, certSigmaS1Tbl.get 2644 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2644) (mv := MD d628) rfl (checkSigmaMove_desub_of rfl d628_ok)

private def st_2645 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 3)
private def d629_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 658 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS1Tbl st_2645 A0 0 T 0 d629_tl = true := rfl
private def d629 : DesubTree := BS 0 d629_tl
private theorem d629_ok : checkDesubTree certSigmaS1Tbl st_2645 A0 d629 = true := checkDesubTree_branchS_of rfl d629_tl_ok
private theorem st_2645_ok : ∃ st mv, certSigmaS1Tbl.get 2645 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2645) (mv := MD d629) rfl (checkSigmaMove_desub_of rfl d629_ok)

private def st_2646 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 7)
private def d630_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d630_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 A0 0 F 3 d630_tl = true := rfl
private def d631_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 8 d631_tl = true := rfl
private def d632_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 7) 1 F 3 d632_tl = true := rfl
private def d633_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2679 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d633_tl = true := rfl
private def d634 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d634_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d634 = true := rfl
private def d633_l4 : List DesubTree := d634 :: d633_tl
private theorem d633_l4_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d633_l4 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d635 : DesubTree := (DL 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d635 = true := rfl
private def d633_l3 : List DesubTree := d635 :: d633_l4
private theorem d633_l3_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d633_l3 = true := checkDesubChildren_cons_of d635_ok d633_l4_ok
private def d636 : DesubTree := (DL 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d636 = true := rfl
private def d633_l2 : List DesubTree := d636 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d633_l2 = true := checkDesubChildren_cons_of d636_ok d633_l3_ok
private def d637 : DesubTree := (DL 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d637 = true := rfl
private def d633_l1 : List DesubTree := d637 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d633_l1 = true := checkDesubChildren_cons_of d637_ok d633_l2_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d638 = true := rfl
private def d633_l0 : List DesubTree := d638 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d633_l0 = true := checkDesubChildren_cons_of d638_ok d633_l1_ok
private def d633 : DesubTree := BS 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 2) d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def d632_l2 : List DesubTree := d633 :: d632_tl
private theorem d632_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 7) 1 F 2 d632_l2 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d639 : DesubTree := (DR 4)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 1) d639 = true := rfl
private def d632_l1 : List DesubTree := d639 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 7) 1 F 1 d632_l1 = true := checkDesubChildren_cons_of d639_ok d632_l2_ok
private def d640 : DesubTree := (DR 4)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 7).setP 1 0) d640 = true := rfl
private def d632_l0 : List DesubTree := d640 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 7) 1 F 0 d632_l0 = true := checkDesubChildren_cons_of d640_ok d632_l1_ok
private def d632 : DesubTree := BP 1 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 7) d632 = true := checkDesubTree_branchP_of rfl d632_l0_ok
private def d631_l7 : List DesubTree := d632 :: d631_tl
private theorem d631_l7_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 7 d631_l7 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d641 : DesubTree := (DG 2 0)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 6) d641 = true := rfl
private def d631_l6 : List DesubTree := d641 :: d631_l7
private theorem d631_l6_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 6 d631_l6 = true := checkDesubChildren_cons_of d641_ok d631_l7_ok
private def d642 : DesubTree := (DG 2 0)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 5) d642 = true := rfl
private def d631_l5 : List DesubTree := d642 :: d631_l6
private theorem d631_l5_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 5 d631_l5 = true := checkDesubChildren_cons_of d642_ok d631_l6_ok
private def d643_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 4) 1 F 3 d643_tl = true := rfl
private def d644_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 768 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 2678 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d644_tl = true := rfl
private def d645 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 797 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d645 = true := rfl
private def d644_l4 : List DesubTree := d645 :: d644_tl
private theorem d644_l4_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d644_l4 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d646 = true := rfl
private def d644_l3 : List DesubTree := d646 :: d644_l4
private theorem d644_l3_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d644_l3 = true := checkDesubChildren_cons_of d646_ok d644_l4_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d647 = true := rfl
private def d644_l2 : List DesubTree := d647 :: d644_l3
private theorem d644_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d644_l2 = true := checkDesubChildren_cons_of d647_ok d644_l3_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d648 = true := rfl
private def d644_l1 : List DesubTree := d648 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d644_l1 = true := checkDesubChildren_cons_of d648_ok d644_l2_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl st_2646 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d649 = true := rfl
private def d644_l0 : List DesubTree := d649 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d644_l0 = true := checkDesubChildren_cons_of d649_ok d644_l1_ok
private def d644 : DesubTree := BS 0 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 2) d644 = true := checkDesubTree_branchS_of rfl d644_l0_ok
private def d643_l2 : List DesubTree := d644 :: d643_tl
private theorem d643_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 4) 1 F 2 d643_l2 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d650 : DesubTree := (DR 4)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 1) d650 = true := rfl
private def d643_l1 : List DesubTree := d650 :: d643_l2
private theorem d643_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 4) 1 F 1 d643_l1 = true := checkDesubChildren_cons_of d650_ok d643_l2_ok
private def d651 : DesubTree := (DR 4)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl st_2646 (((A0.setP 0 2).setS 1 4).setP 1 0) d651 = true := rfl
private def d643_l0 : List DesubTree := d651 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 4) 1 F 0 d643_l0 = true := checkDesubChildren_cons_of d651_ok d643_l1_ok
private def d643 : DesubTree := BP 1 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 4) d643 = true := checkDesubTree_branchP_of rfl d643_l0_ok
private def d631_l4 : List DesubTree := d643 :: d631_l5
private theorem d631_l4_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 4 d631_l4 = true := checkDesubChildren_cons_of d643_ok d631_l5_ok
private def d652 : DesubTree := (DG 2 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 3) d652 = true := rfl
private def d631_l3 : List DesubTree := d652 :: d631_l4
private theorem d631_l3_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 3 d631_l3 = true := checkDesubChildren_cons_of d652_ok d631_l4_ok
private def d653 : DesubTree := (DG 2 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 2) d653 = true := rfl
private def d631_l2 : List DesubTree := d653 :: d631_l3
private theorem d631_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 2 d631_l2 = true := checkDesubChildren_cons_of d653_ok d631_l3_ok
private def d654 : DesubTree := (DG 2 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 1) d654 = true := rfl
private def d631_l1 : List DesubTree := d654 :: d631_l2
private theorem d631_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 1 d631_l1 = true := checkDesubChildren_cons_of d654_ok d631_l2_ok
private def d655 : DesubTree := (DG 2 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl st_2646 ((A0.setP 0 2).setS 1 0) d655 = true := rfl
private def d631_l0 : List DesubTree := d655 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 (A0.setP 0 2) 1 T 0 d631_l0 = true := checkDesubChildren_cons_of d655_ok d631_l1_ok
private def d631 : DesubTree := BS 1 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS1Tbl st_2646 (A0.setP 0 2) d631 = true := checkDesubTree_branchS_of rfl d631_l0_ok
private def d630_l2 : List DesubTree := d631 :: d630_tl
private theorem d630_l2_ok : checkDesubChildren certSigmaS1Tbl st_2646 A0 0 F 2 d630_l2 = true := checkDesubChildren_cons_of d631_ok d630_tl_ok
private def d656 : DesubTree := (DR 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl st_2646 (A0.setP 0 1) d656 = true := rfl
private def d630_l1 : List DesubTree := d656 :: d630_l2
private theorem d630_l1_ok : checkDesubChildren certSigmaS1Tbl st_2646 A0 0 F 1 d630_l1 = true := checkDesubChildren_cons_of d656_ok d630_l2_ok
private def d657 : DesubTree := (DR 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl st_2646 (A0.setP 0 0) d657 = true := rfl
private def d630_l0 : List DesubTree := d657 :: d630_l1
private theorem d630_l0_ok : checkDesubChildren certSigmaS1Tbl st_2646 A0 0 F 0 d630_l0 = true := checkDesubChildren_cons_of d657_ok d630_l1_ok
private def d630 : DesubTree := BP 0 d630_l0
private theorem d630_ok : checkDesubTree certSigmaS1Tbl st_2646 A0 d630 = true := checkDesubTree_branchP_of rfl d630_l0_ok
private theorem st_2646_ok : ∃ st mv, certSigmaS1Tbl.get 2646 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2646) (mv := MD d630) rfl (checkSigmaMove_desub_of rfl d630_ok)

private def st_2647 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d658_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d658_tl_ok : checkDesubChildren certSigmaS1Tbl st_2647 A0 0 F 3 d658_tl = true := rfl
private def d659_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1144 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 1147 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d659_tl_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 5 d659_tl = true := rfl
private def d660 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1138 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 1144 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d660_ok : checkDesubTree certSigmaS1Tbl st_2647 ((A0.setP 0 2).setS 0 4) d660 = true := rfl
private def d659_l4 : List DesubTree := d660 :: d659_tl
private theorem d659_l4_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 4 d659_l4 = true := checkDesubChildren_cons_of d660_ok d659_tl_ok
private def d661 : DesubTree := (DL 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl st_2647 ((A0.setP 0 2).setS 0 3) d661 = true := rfl
private def d659_l3 : List DesubTree := d661 :: d659_l4
private theorem d659_l3_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 3 d659_l3 = true := checkDesubChildren_cons_of d661_ok d659_l4_ok
private def d662 : DesubTree := (DL 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl st_2647 ((A0.setP 0 2).setS 0 2) d662 = true := rfl
private def d659_l2 : List DesubTree := d662 :: d659_l3
private theorem d659_l2_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 2 d659_l2 = true := checkDesubChildren_cons_of d662_ok d659_l3_ok
private def d663 : DesubTree := (DL 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl st_2647 ((A0.setP 0 2).setS 0 1) d663 = true := rfl
private def d659_l1 : List DesubTree := d663 :: d659_l2
private theorem d659_l1_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 1 d659_l1 = true := checkDesubChildren_cons_of d663_ok d659_l2_ok
private def d664 : DesubTree := (DL 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl st_2647 ((A0.setP 0 2).setS 0 0) d664 = true := rfl
private def d659_l0 : List DesubTree := d664 :: d659_l1
private theorem d659_l0_ok : checkDesubChildren certSigmaS1Tbl st_2647 (A0.setP 0 2) 0 T 0 d659_l0 = true := checkDesubChildren_cons_of d664_ok d659_l1_ok
private def d659 : DesubTree := BS 0 d659_l0
private theorem d659_ok : checkDesubTree certSigmaS1Tbl st_2647 (A0.setP 0 2) d659 = true := checkDesubTree_branchS_of rfl d659_l0_ok
private def d658_l2 : List DesubTree := d659 :: d658_tl
private theorem d658_l2_ok : checkDesubChildren certSigmaS1Tbl st_2647 A0 0 F 2 d658_l2 = true := checkDesubChildren_cons_of d659_ok d658_tl_ok
private def d665 : DesubTree := (DR 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl st_2647 (A0.setP 0 1) d665 = true := rfl
private def d658_l1 : List DesubTree := d665 :: d658_l2
private theorem d658_l1_ok : checkDesubChildren certSigmaS1Tbl st_2647 A0 0 F 1 d658_l1 = true := checkDesubChildren_cons_of d665_ok d658_l2_ok
private def d666 : DesubTree := (DR 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl st_2647 (A0.setP 0 0) d666 = true := rfl
private def d658_l0 : List DesubTree := d666 :: d658_l1
private theorem d658_l0_ok : checkDesubChildren certSigmaS1Tbl st_2647 A0 0 F 0 d658_l0 = true := checkDesubChildren_cons_of d666_ok d658_l1_ok
private def d658 : DesubTree := BP 0 d658_l0
private theorem d658_ok : checkDesubTree certSigmaS1Tbl st_2647 A0 d658 = true := checkDesubTree_branchP_of rfl d658_l0_ok
private theorem st_2647_ok : ∃ st mv, certSigmaS1Tbl.get 2647 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2647) (mv := MD d658) rfl (checkSigmaMove_desub_of rfl d658_ok)

private def st_2648 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d667_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d667_tl_ok : checkDesubChildren certSigmaS1Tbl st_2648 A0 0 F 3 d667_tl = true := rfl
private def d668_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2682 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d668_tl_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 5 d668_tl = true := rfl
private def d669 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2681 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2682 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d669_ok : checkDesubTree certSigmaS1Tbl st_2648 ((A0.setP 0 2).setS 0 4) d669 = true := rfl
private def d668_l4 : List DesubTree := d669 :: d668_tl
private theorem d668_l4_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 4 d668_l4 = true := checkDesubChildren_cons_of d669_ok d668_tl_ok
private def d670 : DesubTree := (DL 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl st_2648 ((A0.setP 0 2).setS 0 3) d670 = true := rfl
private def d668_l3 : List DesubTree := d670 :: d668_l4
private theorem d668_l3_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 3 d668_l3 = true := checkDesubChildren_cons_of d670_ok d668_l4_ok
private def d671 : DesubTree := (DL 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl st_2648 ((A0.setP 0 2).setS 0 2) d671 = true := rfl
private def d668_l2 : List DesubTree := d671 :: d668_l3
private theorem d668_l2_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 2 d668_l2 = true := checkDesubChildren_cons_of d671_ok d668_l3_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl st_2648 ((A0.setP 0 2).setS 0 1) d672 = true := rfl
private def d668_l1 : List DesubTree := d672 :: d668_l2
private theorem d668_l1_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 1 d668_l1 = true := checkDesubChildren_cons_of d672_ok d668_l2_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl st_2648 ((A0.setP 0 2).setS 0 0) d673 = true := rfl
private def d668_l0 : List DesubTree := d673 :: d668_l1
private theorem d668_l0_ok : checkDesubChildren certSigmaS1Tbl st_2648 (A0.setP 0 2) 0 T 0 d668_l0 = true := checkDesubChildren_cons_of d673_ok d668_l1_ok
private def d668 : DesubTree := BS 0 d668_l0
private theorem d668_ok : checkDesubTree certSigmaS1Tbl st_2648 (A0.setP 0 2) d668 = true := checkDesubTree_branchS_of rfl d668_l0_ok
private def d667_l2 : List DesubTree := d668 :: d667_tl
private theorem d667_l2_ok : checkDesubChildren certSigmaS1Tbl st_2648 A0 0 F 2 d667_l2 = true := checkDesubChildren_cons_of d668_ok d667_tl_ok
private def d674 : DesubTree := (DR 0)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl st_2648 (A0.setP 0 1) d674 = true := rfl
private def d667_l1 : List DesubTree := d674 :: d667_l2
private theorem d667_l1_ok : checkDesubChildren certSigmaS1Tbl st_2648 A0 0 F 1 d667_l1 = true := checkDesubChildren_cons_of d674_ok d667_l2_ok
private def d675 : DesubTree := (DR 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl st_2648 (A0.setP 0 0) d675 = true := rfl
private def d667_l0 : List DesubTree := d675 :: d667_l1
private theorem d667_l0_ok : checkDesubChildren certSigmaS1Tbl st_2648 A0 0 F 0 d667_l0 = true := checkDesubChildren_cons_of d675_ok d667_l1_ok
private def d667 : DesubTree := BP 0 d667_l0
private theorem d667_ok : checkDesubTree certSigmaS1Tbl st_2648 A0 d667 = true := checkDesubTree_branchP_of rfl d667_l0_ok
private theorem st_2648_ok : ∃ st mv, certSigmaS1Tbl.get 2648 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2648) (mv := MD d667) rfl (checkSigmaMove_desub_of rfl d667_ok)

private def st_2649 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def d676_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d676_tl_ok : checkDesubChildren certSigmaS1Tbl st_2649 A0 0 F 3 d676_tl = true := rfl
private def d677_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2689 1 0 0 0 [5,6,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 2690 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 5 d677_tl = true := rfl
private def d678 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 2687 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DN (SW 2688 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d678_ok : checkDesubTree certSigmaS1Tbl st_2649 ((A0.setP 0 2).setS 0 4) d678 = true := rfl
private def d677_l4 : List DesubTree := d678 :: d677_tl
private theorem d677_l4_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 4 d677_l4 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d679 : DesubTree := (DL 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl st_2649 ((A0.setP 0 2).setS 0 3) d679 = true := rfl
private def d677_l3 : List DesubTree := d679 :: d677_l4
private theorem d677_l3_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 3 d677_l3 = true := checkDesubChildren_cons_of d679_ok d677_l4_ok
private def d680 : DesubTree := (DL 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl st_2649 ((A0.setP 0 2).setS 0 2) d680 = true := rfl
private def d677_l2 : List DesubTree := d680 :: d677_l3
private theorem d677_l2_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 2 d677_l2 = true := checkDesubChildren_cons_of d680_ok d677_l3_ok
private def d681 : DesubTree := (DL 0)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl st_2649 ((A0.setP 0 2).setS 0 1) d681 = true := rfl
private def d677_l1 : List DesubTree := d681 :: d677_l2
private theorem d677_l1_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 1 d677_l1 = true := checkDesubChildren_cons_of d681_ok d677_l2_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl st_2649 ((A0.setP 0 2).setS 0 0) d682 = true := rfl
private def d677_l0 : List DesubTree := d682 :: d677_l1
private theorem d677_l0_ok : checkDesubChildren certSigmaS1Tbl st_2649 (A0.setP 0 2) 0 T 0 d677_l0 = true := checkDesubChildren_cons_of d682_ok d677_l1_ok
private def d677 : DesubTree := BS 0 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS1Tbl st_2649 (A0.setP 0 2) d677 = true := checkDesubTree_branchS_of rfl d677_l0_ok
private def d676_l2 : List DesubTree := d677 :: d676_tl
private theorem d676_l2_ok : checkDesubChildren certSigmaS1Tbl st_2649 A0 0 F 2 d676_l2 = true := checkDesubChildren_cons_of d677_ok d676_tl_ok
private def d683 : DesubTree := (DR 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl st_2649 (A0.setP 0 1) d683 = true := rfl
private def d676_l1 : List DesubTree := d683 :: d676_l2
private theorem d676_l1_ok : checkDesubChildren certSigmaS1Tbl st_2649 A0 0 F 1 d676_l1 = true := checkDesubChildren_cons_of d683_ok d676_l2_ok
private def d684 : DesubTree := (DR 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl st_2649 (A0.setP 0 0) d684 = true := rfl
private def d676_l0 : List DesubTree := d684 :: d676_l1
private theorem d676_l0_ok : checkDesubChildren certSigmaS1Tbl st_2649 A0 0 F 0 d676_l0 = true := checkDesubChildren_cons_of d684_ok d676_l1_ok
private def d676 : DesubTree := BP 0 d676_l0
private theorem d676_ok : checkDesubTree certSigmaS1Tbl st_2649 A0 d676 = true := checkDesubTree_branchP_of rfl d676_l0_ok
private theorem st_2649_ok : ∃ st mv, certSigmaS1Tbl.get 2649 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2649) (mv := MD d676) rfl (checkSigmaMove_desub_of rfl d676_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 2691 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 1921 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 2650 sl7 = true := rfl

private def st_2651 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 7)
private def d685_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d685_tl_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 7 d685_tl = true := rfl
private def d686_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d686_tl_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 5 d686_tl = true := rfl
private def d687_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 669 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 4) 1 T 0 d687_tl = true := rfl
private def d687 : DesubTree := BS 1 d687_tl
private theorem d687_ok : checkDesubTree certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 4) d687 = true := checkDesubTree_branchS_of rfl d687_tl_ok
private def d686_l4 : List DesubTree := d687 :: d686_tl
private theorem d686_l4_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 4 d686_l4 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d688 : DesubTree := (DG 2 1)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 3) d688 = true := rfl
private def d686_l3 : List DesubTree := d688 :: d686_l4
private theorem d686_l3_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 3 d686_l3 = true := checkDesubChildren_cons_of d688_ok d686_l4_ok
private def d689 : DesubTree := (DG 2 1)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 2) d689 = true := rfl
private def d686_l2 : List DesubTree := d689 :: d686_l3
private theorem d686_l2_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 2 d686_l2 = true := checkDesubChildren_cons_of d689_ok d686_l3_ok
private def d690 : DesubTree := (DG 2 1)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 1) d690 = true := rfl
private def d686_l1 : List DesubTree := d690 :: d686_l2
private theorem d686_l1_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 1 d686_l1 = true := checkDesubChildren_cons_of d690_ok d686_l2_ok
private def d691 : DesubTree := (DG 2 1)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl st_2651 ((A0.setS 0 6).setP 1 0) d691 = true := rfl
private def d686_l0 : List DesubTree := d691 :: d686_l1
private theorem d686_l0_ok : checkDesubChildren certSigmaS1Tbl st_2651 (A0.setS 0 6) 1 F 0 d686_l0 = true := checkDesubChildren_cons_of d691_ok d686_l1_ok
private def d686 : DesubTree := BP 1 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 6) d686 = true := checkDesubTree_branchP_of rfl d686_l0_ok
private def d685_l6 : List DesubTree := d686 :: d685_tl
private theorem d685_l6_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 6 d685_l6 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d692 : DesubTree := (DL 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 5) d692 = true := rfl
private def d685_l5 : List DesubTree := d692 :: d685_l6
private theorem d685_l5_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 5 d685_l5 = true := checkDesubChildren_cons_of d692_ok d685_l6_ok
private def d693 : DesubTree := (DL 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 4) d693 = true := rfl
private def d685_l4 : List DesubTree := d693 :: d685_l5
private theorem d685_l4_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 4 d685_l4 = true := checkDesubChildren_cons_of d693_ok d685_l5_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 3) d694 = true := rfl
private def d685_l3 : List DesubTree := d694 :: d685_l4
private theorem d685_l3_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 3 d685_l3 = true := checkDesubChildren_cons_of d694_ok d685_l4_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 2) d695 = true := rfl
private def d685_l2 : List DesubTree := d695 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 2 d685_l2 = true := checkDesubChildren_cons_of d695_ok d685_l3_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 1) d696 = true := rfl
private def d685_l1 : List DesubTree := d696 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 1 d685_l1 = true := checkDesubChildren_cons_of d696_ok d685_l2_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl st_2651 (A0.setS 0 0) d697 = true := rfl
private def d685_l0 : List DesubTree := d697 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS1Tbl st_2651 A0 0 T 0 d685_l0 = true := checkDesubChildren_cons_of d697_ok d685_l1_ok
private def d685 : DesubTree := BS 0 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS1Tbl st_2651 A0 d685 = true := checkDesubTree_branchS_of rfl d685_l0_ok
private theorem st_2651_ok : ∃ st mv, certSigmaS1Tbl.get 2651 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2651) (mv := MD d685) rfl (checkSigmaMove_desub_of rfl d685_ok)

private def st_2652 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d698_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 2723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl st_2652 A0 0 T 0 d698_tl = true := rfl
private def d698 : DesubTree := BS 0 d698_tl
private theorem d698_ok : checkDesubTree certSigmaS1Tbl st_2652 A0 d698 = true := checkDesubTree_branchS_of rfl d698_tl_ok
private theorem st_2652_ok : ∃ st mv, certSigmaS1Tbl.get 2652 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2652) (mv := MD d698) rfl (checkSigmaMove_desub_of rfl d698_ok)

private def st_2653 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 3)
private def d699_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1254 0 1 0 0 [0,1,2,3,4,5,6])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d699_tl_ok : checkDesubChildren certSigmaS1Tbl st_2653 A0 0 T 0 d699_tl = true := rfl
private def d699 : DesubTree := BS 0 d699_tl
private theorem d699_ok : checkDesubTree certSigmaS1Tbl st_2653 A0 d699 = true := checkDesubTree_branchS_of rfl d699_tl_ok
private theorem st_2653_ok : ∃ st mv, certSigmaS1Tbl.get 2653 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2653) (mv := MD d699) rfl (checkSigmaMove_desub_of rfl d699_ok)

private def st_2654 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 7)
private def d700_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d700_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 A0 0 F 3 d700_tl = true := rfl
private def d701_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d701_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 8 d701_tl = true := rfl
private def d702_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 7) 1 F 3 d702_tl = true := rfl
private def d703_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 663 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 664 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d703_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d703_tl = true := rfl
private def d704 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 662 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d704_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d704 = true := rfl
private def d703_l4 : List DesubTree := d704 :: d703_tl
private theorem d703_l4_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d703_l4 = true := checkDesubChildren_cons_of d704_ok d703_tl_ok
private def d705 : DesubTree := (DL 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d705 = true := rfl
private def d703_l3 : List DesubTree := d705 :: d703_l4
private theorem d703_l3_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d703_l3 = true := checkDesubChildren_cons_of d705_ok d703_l4_ok
private def d706 : DesubTree := (DL 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d706 = true := rfl
private def d703_l2 : List DesubTree := d706 :: d703_l3
private theorem d703_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d703_l2 = true := checkDesubChildren_cons_of d706_ok d703_l3_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d707 = true := rfl
private def d703_l1 : List DesubTree := d707 :: d703_l2
private theorem d703_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d703_l1 = true := checkDesubChildren_cons_of d707_ok d703_l2_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d708 = true := rfl
private def d703_l0 : List DesubTree := d708 :: d703_l1
private theorem d703_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d703_l0 = true := checkDesubChildren_cons_of d708_ok d703_l1_ok
private def d703 : DesubTree := BS 0 d703_l0
private theorem d703_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 2) d703 = true := checkDesubTree_branchS_of rfl d703_l0_ok
private def d702_l2 : List DesubTree := d703 :: d702_tl
private theorem d702_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 7) 1 F 2 d702_l2 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d709 : DesubTree := (DR 4)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 1) d709 = true := rfl
private def d702_l1 : List DesubTree := d709 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 7) 1 F 1 d702_l1 = true := checkDesubChildren_cons_of d709_ok d702_l2_ok
private def d710 : DesubTree := (DR 4)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 7).setP 1 0) d710 = true := rfl
private def d702_l0 : List DesubTree := d710 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 7) 1 F 0 d702_l0 = true := checkDesubChildren_cons_of d710_ok d702_l1_ok
private def d702 : DesubTree := BP 1 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 7) d702 = true := checkDesubTree_branchP_of rfl d702_l0_ok
private def d701_l7 : List DesubTree := d702 :: d701_tl
private theorem d701_l7_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 7 d701_l7 = true := checkDesubChildren_cons_of d702_ok d701_tl_ok
private def d711 : DesubTree := (DG 2 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 6) d711 = true := rfl
private def d701_l6 : List DesubTree := d711 :: d701_l7
private theorem d701_l6_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 6 d701_l6 = true := checkDesubChildren_cons_of d711_ok d701_l7_ok
private def d712 : DesubTree := (DG 2 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 5) d712 = true := rfl
private def d701_l5 : List DesubTree := d712 :: d701_l6
private theorem d701_l5_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 5 d701_l5 = true := checkDesubChildren_cons_of d712_ok d701_l6_ok
private def d713_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d713_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 4) 1 F 3 d713_tl = true := rfl
private def d714_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 661 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 662 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d714_tl_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d714_tl = true := rfl
private def d715 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 659 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 660 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d715_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d715 = true := rfl
private def d714_l4 : List DesubTree := d715 :: d714_tl
private theorem d714_l4_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d714_l4 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d716 = true := rfl
private def d714_l3 : List DesubTree := d716 :: d714_l4
private theorem d714_l3_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d714_l3 = true := checkDesubChildren_cons_of d716_ok d714_l4_ok
private def d717 : DesubTree := (DL 0)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d717 = true := rfl
private def d714_l2 : List DesubTree := d717 :: d714_l3
private theorem d714_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d714_l2 = true := checkDesubChildren_cons_of d717_ok d714_l3_ok
private def d718 : DesubTree := (DL 0)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d718 = true := rfl
private def d714_l1 : List DesubTree := d718 :: d714_l2
private theorem d714_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d714_l1 = true := checkDesubChildren_cons_of d718_ok d714_l2_ok
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl st_2654 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d719 = true := rfl
private def d714_l0 : List DesubTree := d719 :: d714_l1
private theorem d714_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d714_l0 = true := checkDesubChildren_cons_of d719_ok d714_l1_ok
private def d714 : DesubTree := BS 0 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 2) d714 = true := checkDesubTree_branchS_of rfl d714_l0_ok
private def d713_l2 : List DesubTree := d714 :: d713_tl
private theorem d713_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 4) 1 F 2 d713_l2 = true := checkDesubChildren_cons_of d714_ok d713_tl_ok
private def d720 : DesubTree := (DR 4)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 1) d720 = true := rfl
private def d713_l1 : List DesubTree := d720 :: d713_l2
private theorem d713_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 4) 1 F 1 d713_l1 = true := checkDesubChildren_cons_of d720_ok d713_l2_ok
private def d721 : DesubTree := (DR 4)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl st_2654 (((A0.setP 0 2).setS 1 4).setP 1 0) d721 = true := rfl
private def d713_l0 : List DesubTree := d721 :: d713_l1
private theorem d713_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 4) 1 F 0 d713_l0 = true := checkDesubChildren_cons_of d721_ok d713_l1_ok
private def d713 : DesubTree := BP 1 d713_l0
private theorem d713_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 4) d713 = true := checkDesubTree_branchP_of rfl d713_l0_ok
private def d701_l4 : List DesubTree := d713 :: d701_l5
private theorem d701_l4_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 4 d701_l4 = true := checkDesubChildren_cons_of d713_ok d701_l5_ok
private def d722 : DesubTree := (DG 2 0)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 3) d722 = true := rfl
private def d701_l3 : List DesubTree := d722 :: d701_l4
private theorem d701_l3_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 3 d701_l3 = true := checkDesubChildren_cons_of d722_ok d701_l4_ok
private def d723 : DesubTree := (DG 2 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 2) d723 = true := rfl
private def d701_l2 : List DesubTree := d723 :: d701_l3
private theorem d701_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 2 d701_l2 = true := checkDesubChildren_cons_of d723_ok d701_l3_ok
private def d724 : DesubTree := (DG 2 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 1) d724 = true := rfl
private def d701_l1 : List DesubTree := d724 :: d701_l2
private theorem d701_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 1 d701_l1 = true := checkDesubChildren_cons_of d724_ok d701_l2_ok
private def d725 : DesubTree := (DG 2 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl st_2654 ((A0.setP 0 2).setS 1 0) d725 = true := rfl
private def d701_l0 : List DesubTree := d725 :: d701_l1
private theorem d701_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 (A0.setP 0 2) 1 T 0 d701_l0 = true := checkDesubChildren_cons_of d725_ok d701_l1_ok
private def d701 : DesubTree := BS 1 d701_l0
private theorem d701_ok : checkDesubTree certSigmaS1Tbl st_2654 (A0.setP 0 2) d701 = true := checkDesubTree_branchS_of rfl d701_l0_ok
private def d700_l2 : List DesubTree := d701 :: d700_tl
private theorem d700_l2_ok : checkDesubChildren certSigmaS1Tbl st_2654 A0 0 F 2 d700_l2 = true := checkDesubChildren_cons_of d701_ok d700_tl_ok
private def d726 : DesubTree := (DR 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl st_2654 (A0.setP 0 1) d726 = true := rfl
private def d700_l1 : List DesubTree := d726 :: d700_l2
private theorem d700_l1_ok : checkDesubChildren certSigmaS1Tbl st_2654 A0 0 F 1 d700_l1 = true := checkDesubChildren_cons_of d726_ok d700_l2_ok
private def d727 : DesubTree := (DR 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl st_2654 (A0.setP 0 0) d727 = true := rfl
private def d700_l0 : List DesubTree := d727 :: d700_l1
private theorem d700_l0_ok : checkDesubChildren certSigmaS1Tbl st_2654 A0 0 F 0 d700_l0 = true := checkDesubChildren_cons_of d727_ok d700_l1_ok
private def d700 : DesubTree := BP 0 d700_l0
private theorem d700_ok : checkDesubTree certSigmaS1Tbl st_2654 A0 d700 = true := checkDesubTree_branchP_of rfl d700_l0_ok
private theorem st_2654_ok : ∃ st mv, certSigmaS1Tbl.get 2654 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2654) (mv := MD d700) rfl (checkSigmaMove_desub_of rfl d700_ok)

private def st_2655 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d728_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS1Tbl st_2655 A0 0 F 3 d728_tl = true := rfl
private def d729_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2674 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2675 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 5 d729_tl = true := rfl
private def d730 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2673 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2674 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d730_ok : checkDesubTree certSigmaS1Tbl st_2655 ((A0.setP 0 2).setS 0 4) d730 = true := rfl
private def d729_l4 : List DesubTree := d730 :: d729_tl
private theorem d729_l4_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 4 d729_l4 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl st_2655 ((A0.setP 0 2).setS 0 3) d731 = true := rfl
private def d729_l3 : List DesubTree := d731 :: d729_l4
private theorem d729_l3_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 3 d729_l3 = true := checkDesubChildren_cons_of d731_ok d729_l4_ok
private def d732 : DesubTree := (DL 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl st_2655 ((A0.setP 0 2).setS 0 2) d732 = true := rfl
private def d729_l2 : List DesubTree := d732 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 2 d729_l2 = true := checkDesubChildren_cons_of d732_ok d729_l3_ok
private def d733 : DesubTree := (DL 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl st_2655 ((A0.setP 0 2).setS 0 1) d733 = true := rfl
private def d729_l1 : List DesubTree := d733 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 1 d729_l1 = true := checkDesubChildren_cons_of d733_ok d729_l2_ok
private def d734 : DesubTree := (DL 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl st_2655 ((A0.setP 0 2).setS 0 0) d734 = true := rfl
private def d729_l0 : List DesubTree := d734 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS1Tbl st_2655 (A0.setP 0 2) 0 T 0 d729_l0 = true := checkDesubChildren_cons_of d734_ok d729_l1_ok
private def d729 : DesubTree := BS 0 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS1Tbl st_2655 (A0.setP 0 2) d729 = true := checkDesubTree_branchS_of rfl d729_l0_ok
private def d728_l2 : List DesubTree := d729 :: d728_tl
private theorem d728_l2_ok : checkDesubChildren certSigmaS1Tbl st_2655 A0 0 F 2 d728_l2 = true := checkDesubChildren_cons_of d729_ok d728_tl_ok
private def d735 : DesubTree := (DR 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl st_2655 (A0.setP 0 1) d735 = true := rfl
private def d728_l1 : List DesubTree := d735 :: d728_l2
private theorem d728_l1_ok : checkDesubChildren certSigmaS1Tbl st_2655 A0 0 F 1 d728_l1 = true := checkDesubChildren_cons_of d735_ok d728_l2_ok
private def d736 : DesubTree := (DR 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl st_2655 (A0.setP 0 0) d736 = true := rfl
private def d728_l0 : List DesubTree := d736 :: d728_l1
private theorem d728_l0_ok : checkDesubChildren certSigmaS1Tbl st_2655 A0 0 F 0 d728_l0 = true := checkDesubChildren_cons_of d736_ok d728_l1_ok
private def d728 : DesubTree := BP 0 d728_l0
private theorem d728_ok : checkDesubTree certSigmaS1Tbl st_2655 A0 d728 = true := checkDesubTree_branchP_of rfl d728_l0_ok
private theorem st_2655_ok : ∃ st mv, certSigmaS1Tbl.get 2655 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2655) (mv := MD d728) rfl (checkSigmaMove_desub_of rfl d728_ok)

private def st_2656 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d737_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d737_tl_ok : checkDesubChildren certSigmaS1Tbl st_2656 A0 0 F 3 d737_tl = true := rfl
private def d738_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 666 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 667 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d738_tl_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 5 d738_tl = true := rfl
private def d739 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 666 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d739_ok : checkDesubTree certSigmaS1Tbl st_2656 ((A0.setP 0 2).setS 0 4) d739 = true := rfl
private def d738_l4 : List DesubTree := d739 :: d738_tl
private theorem d738_l4_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 4 d738_l4 = true := checkDesubChildren_cons_of d739_ok d738_tl_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl st_2656 ((A0.setP 0 2).setS 0 3) d740 = true := rfl
private def d738_l3 : List DesubTree := d740 :: d738_l4
private theorem d738_l3_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 3 d738_l3 = true := checkDesubChildren_cons_of d740_ok d738_l4_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl st_2656 ((A0.setP 0 2).setS 0 2) d741 = true := rfl
private def d738_l2 : List DesubTree := d741 :: d738_l3
private theorem d738_l2_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 2 d738_l2 = true := checkDesubChildren_cons_of d741_ok d738_l3_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl st_2656 ((A0.setP 0 2).setS 0 1) d742 = true := rfl
private def d738_l1 : List DesubTree := d742 :: d738_l2
private theorem d738_l1_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 1 d738_l1 = true := checkDesubChildren_cons_of d742_ok d738_l2_ok
private def d743 : DesubTree := (DL 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl st_2656 ((A0.setP 0 2).setS 0 0) d743 = true := rfl
private def d738_l0 : List DesubTree := d743 :: d738_l1
private theorem d738_l0_ok : checkDesubChildren certSigmaS1Tbl st_2656 (A0.setP 0 2) 0 T 0 d738_l0 = true := checkDesubChildren_cons_of d743_ok d738_l1_ok
private def d738 : DesubTree := BS 0 d738_l0
private theorem d738_ok : checkDesubTree certSigmaS1Tbl st_2656 (A0.setP 0 2) d738 = true := checkDesubTree_branchS_of rfl d738_l0_ok
private def d737_l2 : List DesubTree := d738 :: d737_tl
private theorem d737_l2_ok : checkDesubChildren certSigmaS1Tbl st_2656 A0 0 F 2 d737_l2 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d744 : DesubTree := (DR 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl st_2656 (A0.setP 0 1) d744 = true := rfl
private def d737_l1 : List DesubTree := d744 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS1Tbl st_2656 A0 0 F 1 d737_l1 = true := checkDesubChildren_cons_of d744_ok d737_l2_ok
private def d745 : DesubTree := (DR 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl st_2656 (A0.setP 0 0) d745 = true := rfl
private def d737_l0 : List DesubTree := d745 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS1Tbl st_2656 A0 0 F 0 d737_l0 = true := checkDesubChildren_cons_of d745_ok d737_l1_ok
private def d737 : DesubTree := BP 0 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS1Tbl st_2656 A0 d737 = true := checkDesubTree_branchP_of rfl d737_l0_ok
private theorem st_2656_ok : ∃ st mv, certSigmaS1Tbl.get 2656 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2656) (mv := MD d737) rfl (checkSigmaMove_desub_of rfl d737_ok)

private def st_2657 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d746_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 668 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS1Tbl st_2657 A0 0 F 0 d746_tl = true := rfl
private def d746 : DesubTree := BP 0 d746_tl
private theorem d746_ok : checkDesubTree certSigmaS1Tbl st_2657 A0 d746 = true := checkDesubTree_branchP_of rfl d746_tl_ok
private theorem st_2657_ok : ∃ st mv, certSigmaS1Tbl.get 2657 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2657) (mv := MD d746) rfl (checkSigmaMove_desub_of rfl d746_ok)

private def st_2658 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 7)
private def d747_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 A0 0 F 3 d747_tl = true := rfl
private def d748_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 8 d748_tl = true := rfl
private def d749_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 7) 1 F 3 d749_tl = true := rfl
private def d750_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 836 2 0 1 0 [8,0,3,1,2,4,7,5,6])),(DG 3 0),(DG 3 0),(DN (SW 849 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d750_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 5 d750_tl = true := rfl
private def d751 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 0 2 1 0 [0,1,3,2,8,4,5,7,6])),(DG 3 0),(DG 3 0),(DN (SW 823 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d751_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 4) d751 = true := rfl
private def d750_l4 : List DesubTree := d751 :: d750_tl
private theorem d750_l4_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 4 d750_l4 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 3) d752 = true := rfl
private def d750_l3 : List DesubTree := d752 :: d750_l4
private theorem d750_l3_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 3 d750_l3 = true := checkDesubChildren_cons_of d752_ok d750_l4_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 2) d753 = true := rfl
private def d750_l2 : List DesubTree := d753 :: d750_l3
private theorem d750_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 2 d750_l2 = true := checkDesubChildren_cons_of d753_ok d750_l3_ok
private def d754 : DesubTree := (DL 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 1) d754 = true := rfl
private def d750_l1 : List DesubTree := d754 :: d750_l2
private theorem d750_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 1 d750_l1 = true := checkDesubChildren_cons_of d754_ok d750_l2_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 7).setP 1 2).setS 0 0) d755 = true := rfl
private def d750_l0 : List DesubTree := d755 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) 0 T 0 d750_l0 = true := checkDesubChildren_cons_of d755_ok d750_l1_ok
private def d750 : DesubTree := BS 0 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 2) d750 = true := checkDesubTree_branchS_of rfl d750_l0_ok
private def d749_l2 : List DesubTree := d750 :: d749_tl
private theorem d749_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 7) 1 F 2 d749_l2 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d756 : DesubTree := (DR 4)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 1) d756 = true := rfl
private def d749_l1 : List DesubTree := d756 :: d749_l2
private theorem d749_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 7) 1 F 1 d749_l1 = true := checkDesubChildren_cons_of d756_ok d749_l2_ok
private def d757 : DesubTree := (DR 4)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 7).setP 1 0) d757 = true := rfl
private def d749_l0 : List DesubTree := d757 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 7) 1 F 0 d749_l0 = true := checkDesubChildren_cons_of d757_ok d749_l1_ok
private def d749 : DesubTree := BP 1 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 7) d749 = true := checkDesubTree_branchP_of rfl d749_l0_ok
private def d748_l7 : List DesubTree := d749 :: d748_tl
private theorem d748_l7_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 7 d748_l7 = true := checkDesubChildren_cons_of d749_ok d748_tl_ok
private def d758 : DesubTree := (DG 2 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 6) d758 = true := rfl
private def d748_l6 : List DesubTree := d758 :: d748_l7
private theorem d748_l6_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 6 d748_l6 = true := checkDesubChildren_cons_of d758_ok d748_l7_ok
private def d759 : DesubTree := (DG 2 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 5) d759 = true := rfl
private def d748_l5 : List DesubTree := d759 :: d748_l6
private theorem d748_l5_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 5 d748_l5 = true := checkDesubChildren_cons_of d759_ok d748_l6_ok
private def d760_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d760_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 4) 1 F 3 d760_tl = true := rfl
private def d761_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 781 1 2 0 0 [4,6,7,5,8,0,2,3,1])),(DG 3 0),(DG 3 0),(DN (SW 823 1 0 2 0 [4,6,5,7,0,2,1,3,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 5 d761_tl = true := rfl
private def d762 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2703 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DN (SW 810 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d762_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 4) d762 = true := rfl
private def d761_l4 : List DesubTree := d762 :: d761_tl
private theorem d761_l4_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 4 d761_l4 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 3) d763 = true := rfl
private def d761_l3 : List DesubTree := d763 :: d761_l4
private theorem d761_l3_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 3 d761_l3 = true := checkDesubChildren_cons_of d763_ok d761_l4_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 2) d764 = true := rfl
private def d761_l2 : List DesubTree := d764 :: d761_l3
private theorem d761_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 2 d761_l2 = true := checkDesubChildren_cons_of d764_ok d761_l3_ok
private def d765 : DesubTree := (DL 0)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 1) d765 = true := rfl
private def d761_l1 : List DesubTree := d765 :: d761_l2
private theorem d761_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 1 d761_l1 = true := checkDesubChildren_cons_of d765_ok d761_l2_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl st_2658 ((((A0.setP 0 2).setS 1 4).setP 1 2).setS 0 0) d766 = true := rfl
private def d761_l0 : List DesubTree := d766 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) 0 T 0 d761_l0 = true := checkDesubChildren_cons_of d766_ok d761_l1_ok
private def d761 : DesubTree := BS 0 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 2) d761 = true := checkDesubTree_branchS_of rfl d761_l0_ok
private def d760_l2 : List DesubTree := d761 :: d760_tl
private theorem d760_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 4) 1 F 2 d760_l2 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d767 : DesubTree := (DR 4)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 1) d767 = true := rfl
private def d760_l1 : List DesubTree := d767 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 4) 1 F 1 d760_l1 = true := checkDesubChildren_cons_of d767_ok d760_l2_ok
private def d768 : DesubTree := (DR 4)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl st_2658 (((A0.setP 0 2).setS 1 4).setP 1 0) d768 = true := rfl
private def d760_l0 : List DesubTree := d768 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 4) 1 F 0 d760_l0 = true := checkDesubChildren_cons_of d768_ok d760_l1_ok
private def d760 : DesubTree := BP 1 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 4) d760 = true := checkDesubTree_branchP_of rfl d760_l0_ok
private def d748_l4 : List DesubTree := d760 :: d748_l5
private theorem d748_l4_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 4 d748_l4 = true := checkDesubChildren_cons_of d760_ok d748_l5_ok
private def d769 : DesubTree := (DG 2 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 3) d769 = true := rfl
private def d748_l3 : List DesubTree := d769 :: d748_l4
private theorem d748_l3_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 3 d748_l3 = true := checkDesubChildren_cons_of d769_ok d748_l4_ok
private def d770 : DesubTree := (DG 2 0)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 2) d770 = true := rfl
private def d748_l2 : List DesubTree := d770 :: d748_l3
private theorem d748_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 2 d748_l2 = true := checkDesubChildren_cons_of d770_ok d748_l3_ok
private def d771 : DesubTree := (DG 2 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 1) d771 = true := rfl
private def d748_l1 : List DesubTree := d771 :: d748_l2
private theorem d748_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 1 d748_l1 = true := checkDesubChildren_cons_of d771_ok d748_l2_ok
private def d772 : DesubTree := (DG 2 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl st_2658 ((A0.setP 0 2).setS 1 0) d772 = true := rfl
private def d748_l0 : List DesubTree := d772 :: d748_l1
private theorem d748_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 (A0.setP 0 2) 1 T 0 d748_l0 = true := checkDesubChildren_cons_of d772_ok d748_l1_ok
private def d748 : DesubTree := BS 1 d748_l0
private theorem d748_ok : checkDesubTree certSigmaS1Tbl st_2658 (A0.setP 0 2) d748 = true := checkDesubTree_branchS_of rfl d748_l0_ok
private def d747_l2 : List DesubTree := d748 :: d747_tl
private theorem d747_l2_ok : checkDesubChildren certSigmaS1Tbl st_2658 A0 0 F 2 d747_l2 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d773 : DesubTree := (DR 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl st_2658 (A0.setP 0 1) d773 = true := rfl
private def d747_l1 : List DesubTree := d773 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS1Tbl st_2658 A0 0 F 1 d747_l1 = true := checkDesubChildren_cons_of d773_ok d747_l2_ok
private def d774 : DesubTree := (DR 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl st_2658 (A0.setP 0 0) d774 = true := rfl
private def d747_l0 : List DesubTree := d774 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS1Tbl st_2658 A0 0 F 0 d747_l0 = true := checkDesubChildren_cons_of d774_ok d747_l1_ok
private def d747 : DesubTree := BP 0 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS1Tbl st_2658 A0 d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private theorem st_2658_ok : ∃ st mv, certSigmaS1Tbl.get 2658 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2658) (mv := MD d747) rfl (checkSigmaMove_desub_of rfl d747_ok)

private def st_2659 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d775_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d775_tl_ok : checkDesubChildren certSigmaS1Tbl st_2659 A0 0 F 3 d775_tl = true := rfl
private def d776_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1163 1 0 0 0 [4,6,7,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 1166 0 1 0 0 [0,2,1,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d776_tl_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 5 d776_tl = true := rfl
private def d777 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1160 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 1163 0 1 0 0 [0,1,2,3,4,5,7,6])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d777_ok : checkDesubTree certSigmaS1Tbl st_2659 ((A0.setP 0 2).setS 0 4) d777 = true := rfl
private def d776_l4 : List DesubTree := d777 :: d776_tl
private theorem d776_l4_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 4 d776_l4 = true := checkDesubChildren_cons_of d777_ok d776_tl_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl st_2659 ((A0.setP 0 2).setS 0 3) d778 = true := rfl
private def d776_l3 : List DesubTree := d778 :: d776_l4
private theorem d776_l3_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 3 d776_l3 = true := checkDesubChildren_cons_of d778_ok d776_l4_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl st_2659 ((A0.setP 0 2).setS 0 2) d779 = true := rfl
private def d776_l2 : List DesubTree := d779 :: d776_l3
private theorem d776_l2_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 2 d776_l2 = true := checkDesubChildren_cons_of d779_ok d776_l3_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl st_2659 ((A0.setP 0 2).setS 0 1) d780 = true := rfl
private def d776_l1 : List DesubTree := d780 :: d776_l2
private theorem d776_l1_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 1 d776_l1 = true := checkDesubChildren_cons_of d780_ok d776_l2_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl st_2659 ((A0.setP 0 2).setS 0 0) d781 = true := rfl
private def d776_l0 : List DesubTree := d781 :: d776_l1
private theorem d776_l0_ok : checkDesubChildren certSigmaS1Tbl st_2659 (A0.setP 0 2) 0 T 0 d776_l0 = true := checkDesubChildren_cons_of d781_ok d776_l1_ok
private def d776 : DesubTree := BS 0 d776_l0
private theorem d776_ok : checkDesubTree certSigmaS1Tbl st_2659 (A0.setP 0 2) d776 = true := checkDesubTree_branchS_of rfl d776_l0_ok
private def d775_l2 : List DesubTree := d776 :: d775_tl
private theorem d775_l2_ok : checkDesubChildren certSigmaS1Tbl st_2659 A0 0 F 2 d775_l2 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d782 : DesubTree := (DR 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl st_2659 (A0.setP 0 1) d782 = true := rfl
private def d775_l1 : List DesubTree := d782 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS1Tbl st_2659 A0 0 F 1 d775_l1 = true := checkDesubChildren_cons_of d782_ok d775_l2_ok
private def d783 : DesubTree := (DR 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl st_2659 (A0.setP 0 0) d783 = true := rfl
private def d775_l0 : List DesubTree := d783 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS1Tbl st_2659 A0 0 F 0 d775_l0 = true := checkDesubChildren_cons_of d783_ok d775_l1_ok
private def d775 : DesubTree := BP 0 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS1Tbl st_2659 A0 d775 = true := checkDesubTree_branchP_of rfl d775_l0_ok
private theorem st_2659_ok : ∃ st mv, certSigmaS1Tbl.get 2659 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2659) (mv := MD d775) rfl (checkSigmaMove_desub_of rfl d775_ok)

private def st_2660 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d784_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS1Tbl st_2660 A0 0 F 3 d784_tl = true := rfl
private def d785_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2705 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 2706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 5 d785_tl = true := rfl
private def d786 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2704 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2705 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d786_ok : checkDesubTree certSigmaS1Tbl st_2660 ((A0.setP 0 2).setS 0 4) d786 = true := rfl
private def d785_l4 : List DesubTree := d786 :: d785_tl
private theorem d785_l4_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 4 d785_l4 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d787 : DesubTree := (DL 0)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl st_2660 ((A0.setP 0 2).setS 0 3) d787 = true := rfl
private def d785_l3 : List DesubTree := d787 :: d785_l4
private theorem d785_l3_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 3 d785_l3 = true := checkDesubChildren_cons_of d787_ok d785_l4_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl st_2660 ((A0.setP 0 2).setS 0 2) d788 = true := rfl
private def d785_l2 : List DesubTree := d788 :: d785_l3
private theorem d785_l2_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 2 d785_l2 = true := checkDesubChildren_cons_of d788_ok d785_l3_ok
private def d789 : DesubTree := (DL 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl st_2660 ((A0.setP 0 2).setS 0 1) d789 = true := rfl
private def d785_l1 : List DesubTree := d789 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 1 d785_l1 = true := checkDesubChildren_cons_of d789_ok d785_l2_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl st_2660 ((A0.setP 0 2).setS 0 0) d790 = true := rfl
private def d785_l0 : List DesubTree := d790 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS1Tbl st_2660 (A0.setP 0 2) 0 T 0 d785_l0 = true := checkDesubChildren_cons_of d790_ok d785_l1_ok
private def d785 : DesubTree := BS 0 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS1Tbl st_2660 (A0.setP 0 2) d785 = true := checkDesubTree_branchS_of rfl d785_l0_ok
private def d784_l2 : List DesubTree := d785 :: d784_tl
private theorem d784_l2_ok : checkDesubChildren certSigmaS1Tbl st_2660 A0 0 F 2 d784_l2 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d791 : DesubTree := (DR 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl st_2660 (A0.setP 0 1) d791 = true := rfl
private def d784_l1 : List DesubTree := d791 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS1Tbl st_2660 A0 0 F 1 d784_l1 = true := checkDesubChildren_cons_of d791_ok d784_l2_ok
private def d792 : DesubTree := (DR 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl st_2660 (A0.setP 0 0) d792 = true := rfl
private def d784_l0 : List DesubTree := d792 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS1Tbl st_2660 A0 0 F 0 d784_l0 = true := checkDesubChildren_cons_of d792_ok d784_l1_ok
private def d784 : DesubTree := BP 0 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS1Tbl st_2660 A0 d784 = true := checkDesubTree_branchP_of rfl d784_l0_ok
private theorem st_2660_ok : ∃ st mv, certSigmaS1Tbl.get 2660 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2660) (mv := MD d784) rfl (checkSigmaMove_desub_of rfl d784_ok)

private def st_2661 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d793_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d793_tl_ok : checkDesubChildren certSigmaS1Tbl st_2661 A0 0 F 3 d793_tl = true := rfl
private def d794_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2708 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 0),(DG 3 0),(DN (SW 1150 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d794_tl_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 5 d794_tl = true := rfl
private def d795 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 2708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d795_ok : checkDesubTree certSigmaS1Tbl st_2661 ((A0.setP 0 2).setS 0 4) d795 = true := rfl
private def d794_l4 : List DesubTree := d795 :: d794_tl
private theorem d794_l4_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 4 d794_l4 = true := checkDesubChildren_cons_of d795_ok d794_tl_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl st_2661 ((A0.setP 0 2).setS 0 3) d796 = true := rfl
private def d794_l3 : List DesubTree := d796 :: d794_l4
private theorem d794_l3_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 3 d794_l3 = true := checkDesubChildren_cons_of d796_ok d794_l4_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl st_2661 ((A0.setP 0 2).setS 0 2) d797 = true := rfl
private def d794_l2 : List DesubTree := d797 :: d794_l3
private theorem d794_l2_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 2 d794_l2 = true := checkDesubChildren_cons_of d797_ok d794_l3_ok
private def d798 : DesubTree := (DL 0)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl st_2661 ((A0.setP 0 2).setS 0 1) d798 = true := rfl
private def d794_l1 : List DesubTree := d798 :: d794_l2
private theorem d794_l1_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 1 d794_l1 = true := checkDesubChildren_cons_of d798_ok d794_l2_ok
private def d799 : DesubTree := (DL 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl st_2661 ((A0.setP 0 2).setS 0 0) d799 = true := rfl
private def d794_l0 : List DesubTree := d799 :: d794_l1
private theorem d794_l0_ok : checkDesubChildren certSigmaS1Tbl st_2661 (A0.setP 0 2) 0 T 0 d794_l0 = true := checkDesubChildren_cons_of d799_ok d794_l1_ok
private def d794 : DesubTree := BS 0 d794_l0
private theorem d794_ok : checkDesubTree certSigmaS1Tbl st_2661 (A0.setP 0 2) d794 = true := checkDesubTree_branchS_of rfl d794_l0_ok
private def d793_l2 : List DesubTree := d794 :: d793_tl
private theorem d793_l2_ok : checkDesubChildren certSigmaS1Tbl st_2661 A0 0 F 2 d793_l2 = true := checkDesubChildren_cons_of d794_ok d793_tl_ok
private def d800 : DesubTree := (DR 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl st_2661 (A0.setP 0 1) d800 = true := rfl
private def d793_l1 : List DesubTree := d800 :: d793_l2
private theorem d793_l1_ok : checkDesubChildren certSigmaS1Tbl st_2661 A0 0 F 1 d793_l1 = true := checkDesubChildren_cons_of d800_ok d793_l2_ok
private def d801 : DesubTree := (DR 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl st_2661 (A0.setP 0 0) d801 = true := rfl
private def d793_l0 : List DesubTree := d801 :: d793_l1
private theorem d793_l0_ok : checkDesubChildren certSigmaS1Tbl st_2661 A0 0 F 0 d793_l0 = true := checkDesubChildren_cons_of d801_ok d793_l1_ok
private def d793 : DesubTree := BP 0 d793_l0
private theorem d793_ok : checkDesubTree certSigmaS1Tbl st_2661 A0 d793 = true := checkDesubTree_branchP_of rfl d793_l0_ok
private theorem st_2661_ok : ∃ st mv, certSigmaS1Tbl.get 2661 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2661) (mv := MD d793) rfl (checkSigmaMove_desub_of rfl d793_ok)

private def st_2662 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d802_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d802_tl_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 7 d802_tl = true := rfl
private def d803_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d803_tl_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 5 d803_tl = true := rfl
private def d804_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 924 0 1 2 0 [0,1,2,3,4,5,6,7,8])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d804_tl_ok : checkDesubChildren certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 4) 1 T 0 d804_tl = true := rfl
private def d804 : DesubTree := BS 1 d804_tl
private theorem d804_ok : checkDesubTree certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 4) d804 = true := checkDesubTree_branchS_of rfl d804_tl_ok
private def d803_l4 : List DesubTree := d804 :: d803_tl
private theorem d803_l4_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 4 d803_l4 = true := checkDesubChildren_cons_of d804_ok d803_tl_ok
private def d805 : DesubTree := (DG 2 1)
private theorem d805_ok : checkDesubTree certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 3) d805 = true := rfl
private def d803_l3 : List DesubTree := d805 :: d803_l4
private theorem d803_l3_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 3 d803_l3 = true := checkDesubChildren_cons_of d805_ok d803_l4_ok
private def d806 : DesubTree := (DG 2 1)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 2) d806 = true := rfl
private def d803_l2 : List DesubTree := d806 :: d803_l3
private theorem d803_l2_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 2 d803_l2 = true := checkDesubChildren_cons_of d806_ok d803_l3_ok
private def d807 : DesubTree := (DG 2 1)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 1) d807 = true := rfl
private def d803_l1 : List DesubTree := d807 :: d803_l2
private theorem d803_l1_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 1 d803_l1 = true := checkDesubChildren_cons_of d807_ok d803_l2_ok
private def d808 : DesubTree := (DG 2 1)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl st_2662 ((A0.setS 0 6).setP 1 0) d808 = true := rfl
private def d803_l0 : List DesubTree := d808 :: d803_l1
private theorem d803_l0_ok : checkDesubChildren certSigmaS1Tbl st_2662 (A0.setS 0 6) 1 F 0 d803_l0 = true := checkDesubChildren_cons_of d808_ok d803_l1_ok
private def d803 : DesubTree := BP 1 d803_l0
private theorem d803_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 6) d803 = true := checkDesubTree_branchP_of rfl d803_l0_ok
private def d802_l6 : List DesubTree := d803 :: d802_tl
private theorem d802_l6_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 6 d802_l6 = true := checkDesubChildren_cons_of d803_ok d802_tl_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 5) d809 = true := rfl
private def d802_l5 : List DesubTree := d809 :: d802_l6
private theorem d802_l5_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 5 d802_l5 = true := checkDesubChildren_cons_of d809_ok d802_l6_ok
private def d810 : DesubTree := (DL 0)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 4) d810 = true := rfl
private def d802_l4 : List DesubTree := d810 :: d802_l5
private theorem d802_l4_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 4 d802_l4 = true := checkDesubChildren_cons_of d810_ok d802_l5_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 3) d811 = true := rfl
private def d802_l3 : List DesubTree := d811 :: d802_l4
private theorem d802_l3_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 3 d802_l3 = true := checkDesubChildren_cons_of d811_ok d802_l4_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 2) d812 = true := rfl
private def d802_l2 : List DesubTree := d812 :: d802_l3
private theorem d802_l2_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 2 d802_l2 = true := checkDesubChildren_cons_of d812_ok d802_l3_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 1) d813 = true := rfl
private def d802_l1 : List DesubTree := d813 :: d802_l2
private theorem d802_l1_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 1 d802_l1 = true := checkDesubChildren_cons_of d813_ok d802_l2_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl st_2662 (A0.setS 0 0) d814 = true := rfl
private def d802_l0 : List DesubTree := d814 :: d802_l1
private theorem d802_l0_ok : checkDesubChildren certSigmaS1Tbl st_2662 A0 0 T 0 d802_l0 = true := checkDesubChildren_cons_of d814_ok d802_l1_ok
private def d802 : DesubTree := BS 0 d802_l0
private theorem d802_ok : checkDesubTree certSigmaS1Tbl st_2662 A0 d802 = true := checkDesubTree_branchS_of rfl d802_l0_ok
private theorem st_2662_ok : ∃ st mv, certSigmaS1Tbl.get 2662 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2662) (mv := MD d802) rfl (checkSigmaMove_desub_of rfl d802_ok)

private def st_2663 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d815_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1171 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d815_tl_ok : checkDesubChildren certSigmaS1Tbl st_2663 A0 0 T 0 d815_tl = true := rfl
private def d815 : DesubTree := BS 0 d815_tl
private theorem d815_ok : checkDesubTree certSigmaS1Tbl st_2663 A0 d815 = true := checkDesubTree_branchS_of rfl d815_tl_ok
private theorem st_2663_ok : ∃ st mv, certSigmaS1Tbl.get 2663 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2663) (mv := MD d815) rfl (checkSigmaMove_desub_of rfl d815_ok)

private def st_2664 : SState := (SS [(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 0)
private def h818 : HereWit := (DF 0)
private theorem h818_ok : checkHereWit certSigmaS1Tbl st_2664 0 [F] h818 = true := rfl
private def t819 : ShortTree := (PR 0 1)
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [F,F] t819 = true := rfl
private def h821 : HereWit := (DF 0)
private theorem h821_ok : checkHereWit certSigmaS1Tbl st_2664 0 [T,F] h821 = true := rfl
private def t822 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 2762 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 2763 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 1)) PF))) PF)
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [F,T,F] t822 = true := rfl
private def h824 : HereWit := (HS (SW 2764 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_2664 0 [T,T,F] h824 = true := rfl
private def h826 : HereWit := (HS (SW 2765 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h826_ok : checkHereWit certSigmaS1Tbl st_2664 0 [F,T,T,F] h826 = true := rfl
private def t827 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 2766 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [F,F,T,T,F] t827 = true := rfl
private def t828 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 1))) PF) PF)
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [T,F,T,T,F] t828 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t828
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [F,T,T,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t828_ok
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [T,T,T,F] t829 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t829
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [T,T,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t829_ok
private def t820 : ShortTree := SN (some h821) t822 t823
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [T,F] t820 = true := checkShortTree_node_of h821_ok t822_ok t823_ok
private def t817 : ShortTree := SN (some h818) t819 t820
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [F] t817 = true := checkShortTree_node_of h818_ok t819_ok t820_ok
private def t830 : ShortTree := (PR 0 1)
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [T] t830 = true := rfl
private def t816 : ShortTree := SN none t817 t830
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_2664 0 F [] t816 = true := checkShortTree_node_of rfl t817_ok t830_ok
private theorem st_2664_ok : ∃ st mv, certSigmaS1Tbl.get 2664 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2664) (mv := MF 0 F (LS (SW 2761 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t816) rfl (checkSigmaMove_freeze_of rfl rfl t816_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LS (SW 2767 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 2768 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PR 2 1) (PR 0 1)) PF))) PF) (PR 2 1))) (PR 0 1)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 2665 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 F (LS (SW 2769 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 2770 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1))) (PR 0 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 2666 sl9 = true := rfl

private def st_2667 : SState := (SS [(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 0)
private def t832 : ShortTree := (SN (some (HS (SW 2706 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2772 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [F] t832 = true := rfl
private def h834 : HereWit := (DF 0)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_2667 0 [T] h834 = true := rfl
private def h836 : HereWit := (DF 0)
private theorem h836_ok : checkHereWit certSigmaS1Tbl st_2667 0 [F,T] h836 = true := rfl
private def h838 : HereWit := (HS (SW 2773 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h838_ok : checkHereWit certSigmaS1Tbl st_2667 0 [F,F,T] h838 = true := rfl
private def t839 : ShortTree := PF
private theorem t839_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [F,F,F,T] t839 = true := rfl
private def h841 : HereWit := (DF 0)
private theorem h841_ok : checkHereWit certSigmaS1Tbl st_2667 0 [T,F,F,T] h841 = true := rfl
private def t842 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2774 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [F,T,F,F,T] t842 = true := rfl
private def t843 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [T,T,F,F,T] t843 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [T,F,F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [F,F,T] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t844 : ShortTree := (PR 0 1)
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [T,F,T] t844 = true := rfl
private def t835 : ShortTree := SN (some h836) t837 t844
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [F,T] t835 = true := checkShortTree_node_of h836_ok t837_ok t844_ok
private def t845 : ShortTree := (PR 0 1)
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [T,T] t845 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t845
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [T] t833 = true := checkShortTree_node_of h834_ok t835_ok t845_ok
private def t831 : ShortTree := SN none t832 t833
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_2667 0 F [] t831 = true := checkShortTree_node_of rfl t832_ok t833_ok
private theorem st_2667_ok : ∃ st mv, certSigmaS1Tbl.get 2667 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2667) (mv := MF 0 F (LS (SW 2771 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t831) rfl (checkSigmaMove_freeze_of rfl rfl t831_ok)

private def st_2668 : SState := (SS [(SF [0,0] [[T,F,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,F,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,F,T]] [T] [T])] 0)
private def t847 : ShortTree := (PL 0 1)
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [F] t847 = true := rfl
private def h849 : HereWit := (DF 0)
private theorem h849_ok : checkHereWit certSigmaS1Tbl st_2668 0 [T] h849 = true := rfl
private def h851 : HereWit := (DF 0)
private theorem h851_ok : checkHereWit certSigmaS1Tbl st_2668 0 [T,F] h851 = true := rfl
private def h853 : HereWit := (HS (SW 2776 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h853_ok : checkHereWit certSigmaS1Tbl st_2668 0 [T,F,F] h853 = true := rfl
private def t854 : ShortTree := PF
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,F,F] t854 = true := rfl
private def h856 : HereWit := (DF 0)
private theorem h856_ok : checkHereWit certSigmaS1Tbl st_2668 0 [T,F,F,T] h856 = true := rfl
private def t857 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,F,T,F] t857 = true := rfl
private def t858 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2777 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,F,T,T] t858 = true := rfl
private def t855 : ShortTree := SN (some h856) t857 t858
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,F,T] t855 = true := checkShortTree_node_of h856_ok t857_ok t858_ok
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,F] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t859 : ShortTree := (PL 0 0)
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F,T] t859 = true := rfl
private def t850 : ShortTree := SN (some h851) t852 t859
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,F] t850 = true := checkShortTree_node_of h851_ok t852_ok t859_ok
private def t860 : ShortTree := (PL 0 0)
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T,T] t860 = true := rfl
private def t848 : ShortTree := SN (some h849) t850 t860
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [T] t848 = true := checkShortTree_node_of h849_ok t850_ok t860_ok
private def t846 : ShortTree := SN none t847 t848
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_2668 0 T [] t846 = true := checkShortTree_node_of rfl t847_ok t848_ok
private theorem st_2668_ok : ∃ st mv, certSigmaS1Tbl.get 2668 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2668) (mv := MF 0 T (LS (SW 2775 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t846) rfl (checkSigmaMove_freeze_of rfl rfl t846_ok)

private def st_2669 : SState := (SS [(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 0)
private def t862 : ShortTree := (SN (some (DF 0)) (PR 1 1) (PR 0 1))
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [F] t862 = true := rfl
private def h864 : HereWit := (HS (SW 2681 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h864_ok : checkHereWit certSigmaS1Tbl st_2669 0 [T] h864 = true := rfl
private def h866 : HereWit := (DF 0)
private theorem h866_ok : checkHereWit certSigmaS1Tbl st_2669 0 [F,T] h866 = true := rfl
private def h868 : HereWit := (DF 0)
private theorem h868_ok : checkHereWit certSigmaS1Tbl st_2669 0 [F,F,T] h868 = true := rfl
private def t869 : ShortTree := PF
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [F,F,F,T] t869 = true := rfl
private def h871 : HereWit := (HS (SW 2779 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h871_ok : checkHereWit certSigmaS1Tbl st_2669 0 [T,F,F,T] h871 = true := rfl
private def t872 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [F,T,F,F,T] t872 = true := rfl
private def t873 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 1 1))) PF) PF)) PF)
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [T,T,F,F,T] t873 = true := rfl
private def t870 : ShortTree := SN (some h871) t872 t873
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [T,F,F,T] t870 = true := checkShortTree_node_of h871_ok t872_ok t873_ok
private def t867 : ShortTree := SN (some h868) t869 t870
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [F,F,T] t867 = true := checkShortTree_node_of h868_ok t869_ok t870_ok
private def t874 : ShortTree := (PR 1 1)
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [T,F,T] t874 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t874
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [F,T] t865 = true := checkShortTree_node_of h866_ok t867_ok t874_ok
private def t875 : ShortTree := (PR 0 1)
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [T,T] t875 = true := rfl
private def t863 : ShortTree := SN (some h864) t865 t875
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [T] t863 = true := checkShortTree_node_of h864_ok t865_ok t875_ok
private def t861 : ShortTree := SN none t862 t863
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_2669 0 F [] t861 = true := checkShortTree_node_of rfl t862_ok t863_ok
private theorem st_2669_ok : ∃ st mv, certSigmaS1Tbl.get 2669 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2669) (mv := MF 0 F (LS (SW 2778 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t861) rfl (checkSigmaMove_freeze_of rfl rfl t861_ok)

private def sl10 : List SigmaMove := [
  (MF 2 F (LS (SW 1463 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (SN none (SN (some (DF 8)) (PR 2 2) (PR 8 1)) (PR 8 1))),
  (MF 1 F (LS (SW 2780 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (SN none (SN (some (DF 4)) (PR 1 2) (PR 4 1)) (PR 4 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 2670 sl10 = true := rfl

private def st_2672 : SState := (SS [(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 0)
private def t877 : ShortTree := (PL 0 1)
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [F] t877 = true := rfl
private def h879 : HereWit := (DF 0)
private theorem h879_ok : checkHereWit certSigmaS1Tbl st_2672 0 [T] h879 = true := rfl
private def h881 : HereWit := (DF 0)
private theorem h881_ok : checkHereWit certSigmaS1Tbl st_2672 0 [T,F] h881 = true := rfl
private def h883 : HereWit := (HS (SW 2782 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h883_ok : checkHereWit certSigmaS1Tbl st_2672 0 [T,F,F] h883 = true := rfl
private def t884 : ShortTree := PF
private theorem t884_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,F,F] t884 = true := rfl
private def h886 : HereWit := (DF 0)
private theorem h886_ok : checkHereWit certSigmaS1Tbl st_2672 0 [T,F,F,T] h886 = true := rfl
private def t887 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t887_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,F,T,F] t887 = true := rfl
private def t888 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2783 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,F,T,T] t888 = true := rfl
private def t885 : ShortTree := SN (some h886) t887 t888
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,F,T] t885 = true := checkShortTree_node_of h886_ok t887_ok t888_ok
private def t882 : ShortTree := SN (some h883) t884 t885
private theorem t882_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,F] t882 = true := checkShortTree_node_of h883_ok t884_ok t885_ok
private def t889 : ShortTree := (PL 0 0)
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F,T] t889 = true := rfl
private def t880 : ShortTree := SN (some h881) t882 t889
private theorem t880_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,F] t880 = true := checkShortTree_node_of h881_ok t882_ok t889_ok
private def t890 : ShortTree := (PL 0 0)
private theorem t890_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T,T] t890 = true := rfl
private def t878 : ShortTree := SN (some h879) t880 t890
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [T] t878 = true := checkShortTree_node_of h879_ok t880_ok t890_ok
private def t876 : ShortTree := SN none t877 t878
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_2672 0 T [] t876 = true := checkShortTree_node_of rfl t877_ok t878_ok
private theorem st_2672_ok : ∃ st mv, certSigmaS1Tbl.get 2672 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2672) (mv := MF 0 T (LS (SW 2781 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t876) rfl (checkSigmaMove_freeze_of rfl rfl t876_ok)

private def st_2673 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def lst_2673 : SState := ⟨st_2673.frags, setBit4 st_2673.lmask 0⟩
private def d891_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d891_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2673 A0 0 T 2 d891_tl = true := rfl
private def d892 : DesubTree := (DL 0)
private theorem d892_ok : checkDesubTree certSigmaS1Tbl lst_2673 (A0.setS 0 1) d892 = true := rfl
private def d891_l1 : List DesubTree := d892 :: d891_tl
private theorem d891_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2673 A0 0 T 1 d891_l1 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d893 : DesubTree := (DL 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl lst_2673 (A0.setS 0 0) d893 = true := rfl
private def d891_l0 : List DesubTree := d893 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2673 A0 0 T 0 d891_l0 = true := checkDesubChildren_cons_of d893_ok d891_l1_ok
private def d891 : DesubTree := BS 0 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS1Tbl lst_2673 A0 d891 = true := checkDesubTree_branchS_of rfl d891_l0_ok
private def t894 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 1) (PR 2 1)) (PR 1 1))
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_2673 0 F [] t894 = true := rfl
private theorem st_2673_ok : ∃ st mv, certSigmaS1Tbl.get 2673 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2673) (mv := MF 0 F (LD d891) t894) rfl (checkSigmaMove_freeze_of rfl d891_ok t894_ok)

private def st_2674 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def lst_2674 : SState := ⟨st_2674.frags, setBit4 st_2674.lmask 0⟩
private def d895_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d895_tl_ok : checkDesubChildren certSigmaS1Tbl lst_2674 A0 0 T 2 d895_tl = true := rfl
private def d896 : DesubTree := (DL 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl lst_2674 (A0.setS 0 1) d896 = true := rfl
private def d895_l1 : List DesubTree := d896 :: d895_tl
private theorem d895_l1_ok : checkDesubChildren certSigmaS1Tbl lst_2674 A0 0 T 1 d895_l1 = true := checkDesubChildren_cons_of d896_ok d895_tl_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS1Tbl lst_2674 (A0.setS 0 0) d897 = true := rfl
private def d895_l0 : List DesubTree := d897 :: d895_l1
private theorem d895_l0_ok : checkDesubChildren certSigmaS1Tbl lst_2674 A0 0 T 0 d895_l0 = true := checkDesubChildren_cons_of d897_ok d895_l1_ok
private def d895 : DesubTree := BS 0 d895_l0
private theorem d895_ok : checkDesubTree certSigmaS1Tbl lst_2674 A0 d895 = true := checkDesubTree_branchS_of rfl d895_l0_ok
private def t898 : ShortTree := (SN none (SN (some (DF 1)) (PR 1 1) (PR 2 1)) (PR 1 1))
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_2674 0 F [] t898 = true := rfl
private theorem st_2674_ok : ∃ st mv, certSigmaS1Tbl.get 2674 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2674) (mv := MF 0 F (LD d895) t898) rfl (checkSigmaMove_freeze_of rfl d895_ok t898_ok)

private def st_2675 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t899 : ShortTree := (SN none (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2784 1 0 0 0 [0,1,3,2,4]))) PF (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) PF))) PF) (PR 0 0))) (PR 2 1))
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_2675 0 F [] t899 = true := rfl
private theorem st_2675_ok : ∃ st mv, certSigmaS1Tbl.get 2675 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2675) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t899) rfl (checkSigmaMove_freeze_of rfl rfl t899_ok)

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 2676 sl11 = true := rfl

private def st_2677 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,0] [[T,T]] [T] [])] 0)
private def t900 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 4 1))
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_2677 0 F [] t900 = true := rfl
private theorem st_2677_ok : ∃ st mv, certSigmaS1Tbl.get 2677 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2677) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t900) rfl (checkSigmaMove_freeze_of rfl rfl t900_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LS (SW 2785 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 1 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 2678 sl12 = true := rfl

private def st_2679 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 0)
private def t902 : ShortTree := (SN (some (HS (SW 2689 0 2 0 0 [0,1,3,2,4,6,5]))) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2787 0 2 0 0 [0,1,3,2,4,6,5]))) PF (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 4 1) (PR 1 0)) PF))) PF) (PR 4 1)))
private theorem t902_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [F] t902 = true := rfl
private def h904 : HereWit := (DF 1)
private theorem h904_ok : checkHereWit certSigmaS1Tbl st_2679 1 [T] h904 = true := rfl
private def h906 : HereWit := (DF 1)
private theorem h906_ok : checkHereWit certSigmaS1Tbl st_2679 1 [F,T] h906 = true := rfl
private def h908 : HereWit := (HS (SW 2788 0 2 0 0 [0,1,3,2,4,6,5]))
private theorem h908_ok : checkHereWit certSigmaS1Tbl st_2679 1 [F,F,T] h908 = true := rfl
private def t909 : ShortTree := PF
private theorem t909_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [F,F,F,T] t909 = true := rfl
private def h911 : HereWit := (DF 1)
private theorem h911_ok : checkHereWit certSigmaS1Tbl st_2679 1 [T,F,F,T] h911 = true := rfl
private def t912 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 2789 0 2 0 0 [0,1,3,2,4,6,5]))) PF (SN (some (DF 1)) (PR 4 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t912_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [F,T,F,F,T] t912 = true := rfl
private def t913 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 3)) PF) (PR 1 0))) PF) PF)) PF)
private theorem t913_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [T,T,F,F,T] t913 = true := rfl
private def t910 : ShortTree := SN (some h911) t912 t913
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [T,F,F,T] t910 = true := checkShortTree_node_of h911_ok t912_ok t913_ok
private def t907 : ShortTree := SN (some h908) t909 t910
private theorem t907_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [F,F,T] t907 = true := checkShortTree_node_of h908_ok t909_ok t910_ok
private def t914 : ShortTree := (PR 1 0)
private theorem t914_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [T,F,T] t914 = true := rfl
private def t905 : ShortTree := SN (some h906) t907 t914
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [F,T] t905 = true := checkShortTree_node_of h906_ok t907_ok t914_ok
private def t915 : ShortTree := (PR 1 0)
private theorem t915_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [T,T] t915 = true := rfl
private def t903 : ShortTree := SN (some h904) t905 t915
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [T] t903 = true := checkShortTree_node_of h904_ok t905_ok t915_ok
private def t901 : ShortTree := SN none t902 t903
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_2679 1 F [] t901 = true := checkShortTree_node_of rfl t902_ok t903_ok
private theorem st_2679_ok : ∃ st mv, certSigmaS1Tbl.get 2679 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2679) (mv := MF 1 F (LS (SW 2786 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t901) rfl (checkSigmaMove_freeze_of rfl rfl t901_ok)

theorem sigmaS1P37_ok :
    ∀ i, 2591 ≤ i → i < 2680 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2635
  · 
    by_cases h1 : i < 2613
    · 
      by_cases h2 : i < 2601
      · 
        by_cases h3 : i < 2596
        · 
          by_cases h4 : i < 2593
          · 
            by_cases h5 : i < 2592
            · exact (by omega : 2591 = i) ▸ st_2591_ok
            · exact (by omega : 2592 = i) ▸ st_2592_ok
          · 
            by_cases h6 : i < 2594
            · exact (by omega : 2593 = i) ▸ st_2593_ok
            · 
              by_cases h7 : i < 2595
              · exact (by omega : 2594 = i) ▸ st_2594_ok
              · exact (by omega : 2595 = i) ▸ st_2595_ok
        · 
          by_cases h8 : i < 2598
          · 
            by_cases h9 : i < 2597
            · exact (by omega : 2596 = i) ▸ st_2596_ok
            · exact (by omega : 2597 = i) ▸ st_2597_ok
          · 
            by_cases h10 : i < 2599
            · exact (by omega : 2598 = i) ▸ st_2598_ok
            · 
              by_cases h11 : i < 2600
              · exact (by omega : 2599 = i) ▸ st_2599_ok
              · exact (by omega : 2600 = i) ▸ st_2600_ok
      · 
        by_cases h12 : i < 2606
        · 
          by_cases h13 : i < 2603
          · 
            by_cases h14 : i < 2602
            · exact (by omega : 2601 = i) ▸ st_2601_ok
            · exact (by omega : 2602 = i) ▸ st_2602_ok
          · 
            by_cases h15 : i < 2604
            · exact (by omega : 2603 = i) ▸ st_2603_ok
            · 
              by_cases h16 : i < 2605
              · exact (by omega : 2604 = i) ▸ st_2604_ok
              · exact (by omega : 2605 = i) ▸ st_2605_ok
        · 
          by_cases h17 : i < 2610
          · 
            by_cases h18 : i < 2607
            · exact (by omega : 2606 = i) ▸ st_2606_ok
            · 
              by_cases h19 : i < 2608
              · exact (by omega : 2607 = i) ▸ st_2607_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2610; omega)
          · 
            by_cases h20 : i < 2611
            · exact (by omega : 2610 = i) ▸ st_2610_ok
            · 
              by_cases h21 : i < 2612
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2612; omega)
              · exact (by omega : 2612 = i) ▸ st_2612_ok
    · 
      by_cases h22 : i < 2624
      · 
        by_cases h23 : i < 2619
        · 
          by_cases h24 : i < 2616
          · 
            by_cases h25 : i < 2615
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2615; omega)
            · exact (by omega : 2615 = i) ▸ st_2615_ok
          · 
            by_cases h26 : i < 2617
            · exact (by omega : 2616 = i) ▸ st_2616_ok
            · 
              by_cases h27 : i < 2618
              · exact (by omega : 2617 = i) ▸ st_2617_ok
              · exact (by omega : 2618 = i) ▸ st_2618_ok
        · 
          by_cases h28 : i < 2621
          · 
            by_cases h29 : i < 2620
            · exact (by omega : 2619 = i) ▸ st_2619_ok
            · exact (by omega : 2620 = i) ▸ st_2620_ok
          · 
            by_cases h30 : i < 2622
            · exact (by omega : 2621 = i) ▸ st_2621_ok
            · 
              by_cases h31 : i < 2623
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2623; omega)
              · exact (by omega : 2623 = i) ▸ st_2623_ok
      · 
        by_cases h32 : i < 2629
        · 
          by_cases h33 : i < 2626
          · 
            by_cases h34 : i < 2625
            · exact (by omega : 2624 = i) ▸ st_2624_ok
            · exact (by omega : 2625 = i) ▸ st_2625_ok
          · 
            by_cases h35 : i < 2627
            · exact (by omega : 2626 = i) ▸ st_2626_ok
            · 
              by_cases h36 : i < 2628
              · exact (by omega : 2627 = i) ▸ st_2627_ok
              · exact (by omega : 2628 = i) ▸ st_2628_ok
        · 
          by_cases h37 : i < 2632
          · 
            by_cases h38 : i < 2630
            · exact (by omega : 2629 = i) ▸ st_2629_ok
            · 
              by_cases h39 : i < 2631
              · exact (by omega : 2630 = i) ▸ st_2630_ok
              · exact (by omega : 2631 = i) ▸ st_2631_ok
          · 
            by_cases h40 : i < 2633
            · exact (by omega : 2632 = i) ▸ st_2632_ok
            · 
              by_cases h41 : i < 2634
              · exact (by omega : 2633 = i) ▸ st_2633_ok
              · exact (by omega : 2634 = i) ▸ st_2634_ok
  · 
    by_cases h42 : i < 2658
    · 
      by_cases h43 : i < 2647
      · 
        by_cases h44 : i < 2641
        · 
          by_cases h45 : i < 2637
          · 
            by_cases h46 : i < 2636
            · exact (by omega : 2635 = i) ▸ st_2635_ok
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2637; omega)
          · 
            by_cases h47 : i < 2638
            · exact (by omega : 2637 = i) ▸ st_2637_ok
            · 
              by_cases h48 : i < 2640
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2640; omega)
              · exact (by omega : 2640 = i) ▸ st_2640_ok
        · 
          by_cases h49 : i < 2644
          · 
            by_cases h50 : i < 2643
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2643; omega)
            · exact (by omega : 2643 = i) ▸ st_2643_ok
          · 
            by_cases h51 : i < 2645
            · exact (by omega : 2644 = i) ▸ st_2644_ok
            · 
              by_cases h52 : i < 2646
              · exact (by omega : 2645 = i) ▸ st_2645_ok
              · exact (by omega : 2646 = i) ▸ st_2646_ok
      · 
        by_cases h53 : i < 2652
        · 
          by_cases h54 : i < 2649
          · 
            by_cases h55 : i < 2648
            · exact (by omega : 2647 = i) ▸ st_2647_ok
            · exact (by omega : 2648 = i) ▸ st_2648_ok
          · 
            by_cases h56 : i < 2650
            · exact (by omega : 2649 = i) ▸ st_2649_ok
            · 
              by_cases h57 : i < 2651
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2651; omega)
              · exact (by omega : 2651 = i) ▸ st_2651_ok
        · 
          by_cases h58 : i < 2655
          · 
            by_cases h59 : i < 2653
            · exact (by omega : 2652 = i) ▸ st_2652_ok
            · 
              by_cases h60 : i < 2654
              · exact (by omega : 2653 = i) ▸ st_2653_ok
              · exact (by omega : 2654 = i) ▸ st_2654_ok
          · 
            by_cases h61 : i < 2656
            · exact (by omega : 2655 = i) ▸ st_2655_ok
            · 
              by_cases h62 : i < 2657
              · exact (by omega : 2656 = i) ▸ st_2656_ok
              · exact (by omega : 2657 = i) ▸ st_2657_ok
    · 
      by_cases h63 : i < 2668
      · 
        by_cases h64 : i < 2663
        · 
          by_cases h65 : i < 2660
          · 
            by_cases h66 : i < 2659
            · exact (by omega : 2658 = i) ▸ st_2658_ok
            · exact (by omega : 2659 = i) ▸ st_2659_ok
          · 
            by_cases h67 : i < 2661
            · exact (by omega : 2660 = i) ▸ st_2660_ok
            · 
              by_cases h68 : i < 2662
              · exact (by omega : 2661 = i) ▸ st_2661_ok
              · exact (by omega : 2662 = i) ▸ st_2662_ok
        · 
          by_cases h69 : i < 2665
          · 
            by_cases h70 : i < 2664
            · exact (by omega : 2663 = i) ▸ st_2663_ok
            · exact (by omega : 2664 = i) ▸ st_2664_ok
          · 
            by_cases h71 : i < 2666
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2666; omega)
            · 
              by_cases h72 : i < 2667
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2667; omega)
              · exact (by omega : 2667 = i) ▸ st_2667_ok
      · 
        by_cases h73 : i < 2674
        · 
          by_cases h74 : i < 2670
          · 
            by_cases h75 : i < 2669
            · exact (by omega : 2668 = i) ▸ st_2668_ok
            · exact (by omega : 2669 = i) ▸ st_2669_ok
          · 
            by_cases h76 : i < 2672
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2672; omega)
            · 
              by_cases h77 : i < 2673
              · exact (by omega : 2672 = i) ▸ st_2672_ok
              · exact (by omega : 2673 = i) ▸ st_2673_ok
        · 
          by_cases h78 : i < 2677
          · 
            by_cases h79 : i < 2675
            · exact (by omega : 2674 = i) ▸ st_2674_ok
            · 
              by_cases h80 : i < 2676
              · exact (by omega : 2675 = i) ▸ st_2675_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2677; omega)
          · 
            by_cases h81 : i < 2678
            · exact (by omega : 2677 = i) ▸ st_2677_ok
            · 
              by_cases h82 : i < 2679
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2679; omega)
              · exact (by omega : 2679 = i) ▸ st_2679_ok

end SigmaS1P37

end XYXAvoid
