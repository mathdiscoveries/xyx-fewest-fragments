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
# Pure-Kernel `W_sigma` Verification Part 29 for `S1` (states 2115..2115)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P29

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

private def st_2115 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[F]] [] [T])] 7)
private def h2 : HereWit := (HS (SW 633 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F]] [] [T])] 7)
private def d8_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d8_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 6 d8_tl = true := rfl
private def d9 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 5) d9 = true := rfl
private def d8_l5 : List DesubTree := d9 :: d8_tl
private theorem d8_l5_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 5 d8_l5 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 4) d10 = true := rfl
private def d8_l4 : List DesubTree := d10 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 4 d8_l4 = true := checkDesubChildren_cons_of d10_ok d8_l5_ok
private def d11 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 3) d11 = true := rfl
private def d8_l3 : List DesubTree := d11 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 3 d8_l3 = true := checkDesubChildren_cons_of d11_ok d8_l4_ok
private def d12_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 5 d12_tl = true := rfl
private def d13 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 2).setS 1 4) d13 = true := rfl
private def d12_l4 : List DesubTree := d13 :: d12_tl
private theorem d12_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 4 d12_l4 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d14 : DesubTree := (DG 0 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 2).setS 1 3) d14 = true := rfl
private def d12_l3 : List DesubTree := d14 :: d12_l4
private theorem d12_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 3 d12_l3 = true := checkDesubChildren_cons_of d14_ok d12_l4_ok
private def d15 : DesubTree := (DG 0 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 2).setS 1 2) d15 = true := rfl
private def d12_l2 : List DesubTree := d15 :: d12_l3
private theorem d12_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 2 d12_l2 = true := checkDesubChildren_cons_of d15_ok d12_l3_ok
private def d16 : DesubTree := (DG 0 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 2).setS 1 1) d16 = true := rfl
private def d12_l1 : List DesubTree := d16 :: d12_l2
private theorem d12_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 1 d12_l1 = true := checkDesubChildren_cons_of d16_ok d12_l2_ok
private def d17 : DesubTree := (DG 0 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 2).setS 1 0) d17 = true := rfl
private def d12_l0 : List DesubTree := d17 :: d12_l1
private theorem d12_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 2) 1 T 0 d12_l0 = true := checkDesubChildren_cons_of d17_ok d12_l1_ok
private def d12 : DesubTree := BS 1 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 2) d12 = true := checkDesubTree_branchS_of rfl d12_l0_ok
private def d8_l2 : List DesubTree := d12 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 2 d8_l2 = true := checkDesubChildren_cons_of d12_ok d8_l3_ok
private def d18 : DesubTree := (DR 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 1) d18 = true := rfl
private def d8_l1 : List DesubTree := d18 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 1 d8_l1 = true := checkDesubChildren_cons_of d18_ok d8_l2_ok
private def d19 : DesubTree := (DR 0)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 0) d19 = true := rfl
private def d8_l0 : List DesubTree := d19 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 0 d8_l0 = true := checkDesubChildren_cons_of d19_ok d8_l1_ok
private def d8 : DesubTree := BP 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h7_st A0 d8 = true := checkDesubTree_branchP_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h21_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F]] [] [T])] 7)
private def d22_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d22_tl_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 6 d22_tl = true := rfl
private def d23 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 5) d23 = true := rfl
private def d22_l5 : List DesubTree := d23 :: d22_tl
private theorem d22_l5_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 5 d22_l5 = true := checkDesubChildren_cons_of d23_ok d22_tl_ok
private def d24 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 4) d24 = true := rfl
private def d22_l4 : List DesubTree := d24 :: d22_l5
private theorem d22_l4_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 4 d22_l4 = true := checkDesubChildren_cons_of d24_ok d22_l5_ok
private def d25 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 3) d25 = true := rfl
private def d22_l3 : List DesubTree := d25 :: d22_l4
private theorem d22_l3_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 3 d22_l3 = true := checkDesubChildren_cons_of d25_ok d22_l4_ok
private def d26_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 5 d26_tl = true := rfl
private def d27 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d27_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setP 0 2).setS 1 4) d27 = true := rfl
private def d26_l4 : List DesubTree := d27 :: d26_tl
private theorem d26_l4_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 4 d26_l4 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d28 : DesubTree := (DG 0 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setP 0 2).setS 1 3) d28 = true := rfl
private def d26_l3 : List DesubTree := d28 :: d26_l4
private theorem d26_l3_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 3 d26_l3 = true := checkDesubChildren_cons_of d28_ok d26_l4_ok
private def d29 : DesubTree := (DG 0 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setP 0 2).setS 1 2) d29 = true := rfl
private def d26_l2 : List DesubTree := d29 :: d26_l3
private theorem d26_l2_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 2 d26_l2 = true := checkDesubChildren_cons_of d29_ok d26_l3_ok
private def d30 : DesubTree := (DG 0 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setP 0 2).setS 1 1) d30 = true := rfl
private def d26_l1 : List DesubTree := d30 :: d26_l2
private theorem d26_l1_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 1 d26_l1 = true := checkDesubChildren_cons_of d30_ok d26_l2_ok
private def d31 : DesubTree := (DG 0 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setP 0 2).setS 1 0) d31 = true := rfl
private def d26_l0 : List DesubTree := d31 :: d26_l1
private theorem d26_l0_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setP 0 2) 1 T 0 d26_l0 = true := checkDesubChildren_cons_of d31_ok d26_l1_ok
private def d26 : DesubTree := BS 1 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 2) d26 = true := checkDesubTree_branchS_of rfl d26_l0_ok
private def d22_l2 : List DesubTree := d26 :: d22_l3
private theorem d22_l2_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 2 d22_l2 = true := checkDesubChildren_cons_of d26_ok d22_l3_ok
private def d32 : DesubTree := (DR 0)
private theorem d32_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 1) d32 = true := rfl
private def d22_l1 : List DesubTree := d32 :: d22_l2
private theorem d22_l1_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 1 d22_l1 = true := checkDesubChildren_cons_of d32_ok d22_l2_ok
private def d33 : DesubTree := (DR 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setP 0 0) d33 = true := rfl
private def d22_l0 : List DesubTree := d33 :: d22_l1
private theorem d22_l0_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 F 0 d22_l0 = true := checkDesubChildren_cons_of d33_ok d22_l1_ok
private def d22 : DesubTree := BP 0 d22_l0
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h21_st A0 d22 = true := checkDesubTree_branchP_of rfl d22_l0_ok
private def h21 : HereWit := HD d22
private theorem h21_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F] h21 = true := checkHereWit_deadDesub_of (st' := h21_st) rfl d22_ok
private def h35 : HereWit := (DF 2)
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F] h35 = true := rfl
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,F] t36 = true := rfl
private def h38_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F]] [] [T])] 7)
private def d39_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d39_tl_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 6 d39_tl = true := rfl
private def d40 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d40_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 5) d40 = true := rfl
private def d39_l5 : List DesubTree := d40 :: d39_tl
private theorem d39_l5_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 5 d39_l5 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d41 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d41_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 4) d41 = true := rfl
private def d39_l4 : List DesubTree := d41 :: d39_l5
private theorem d39_l4_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 4 d39_l4 = true := checkDesubChildren_cons_of d41_ok d39_l5_ok
private def d42 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 3) d42 = true := rfl
private def d39_l3 : List DesubTree := d42 :: d39_l4
private theorem d39_l3_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 3 d39_l3 = true := checkDesubChildren_cons_of d42_ok d39_l4_ok
private def d43_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 5 d43_tl = true := rfl
private def d44 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h38_st ((A0.setP 0 2).setS 1 4) d44 = true := rfl
private def d43_l4 : List DesubTree := d44 :: d43_tl
private theorem d43_l4_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 4 d43_l4 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d45 : DesubTree := (DG 0 0)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h38_st ((A0.setP 0 2).setS 1 3) d45 = true := rfl
private def d43_l3 : List DesubTree := d45 :: d43_l4
private theorem d43_l3_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 3 d43_l3 = true := checkDesubChildren_cons_of d45_ok d43_l4_ok
private def d46 : DesubTree := (DG 0 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl h38_st ((A0.setP 0 2).setS 1 2) d46 = true := rfl
private def d43_l2 : List DesubTree := d46 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 2 d43_l2 = true := checkDesubChildren_cons_of d46_ok d43_l3_ok
private def d47 : DesubTree := (DG 0 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl h38_st ((A0.setP 0 2).setS 1 1) d47 = true := rfl
private def d43_l1 : List DesubTree := d47 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 1 d43_l1 = true := checkDesubChildren_cons_of d47_ok d43_l2_ok
private def d48 : DesubTree := (DG 0 0)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl h38_st ((A0.setP 0 2).setS 1 0) d48 = true := rfl
private def d43_l0 : List DesubTree := d48 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS1Tbl h38_st (A0.setP 0 2) 1 T 0 d43_l0 = true := checkDesubChildren_cons_of d48_ok d43_l1_ok
private def d43 : DesubTree := BS 1 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 2) d43 = true := checkDesubTree_branchS_of rfl d43_l0_ok
private def d39_l2 : List DesubTree := d43 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 2 d39_l2 = true := checkDesubChildren_cons_of d43_ok d39_l3_ok
private def d49 : DesubTree := (DR 0)
private theorem d49_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 1) d49 = true := rfl
private def d39_l1 : List DesubTree := d49 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 1 d39_l1 = true := checkDesubChildren_cons_of d49_ok d39_l2_ok
private def d50 : DesubTree := (DR 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h38_st (A0.setP 0 0) d50 = true := rfl
private def d39_l0 : List DesubTree := d50 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS1Tbl h38_st A0 0 F 0 d39_l0 = true := checkDesubChildren_cons_of d50_ok d39_l1_ok
private def d39 : DesubTree := BP 0 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS1Tbl h38_st A0 d39 = true := checkDesubTree_branchP_of rfl d39_l0_ok
private def h38 : HereWit := HD d39
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T] h38 = true := checkHereWit_deadDesub_of (st' := h38_st) rfl d39_ok
private def h52 : HereWit := (DF 2)
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F] h52 = true := rfl
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,F] t53 = true := rfl
private def h55 : HereWit := (DF 2)
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F,T] h55 = true := rfl
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,F] t56 = true := rfl
private def h58_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d59_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d59_tl_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 6 d59_tl = true := rfl
private def d60 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d60_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 5) d60 = true := rfl
private def d59_l5 : List DesubTree := d60 :: d59_tl
private theorem d59_l5_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 5 d59_l5 = true := checkDesubChildren_cons_of d60_ok d59_tl_ok
private def d61 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d61_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 4) d61 = true := rfl
private def d59_l4 : List DesubTree := d61 :: d59_l5
private theorem d59_l4_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 4 d59_l4 = true := checkDesubChildren_cons_of d61_ok d59_l5_ok
private def d62 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 3) d62 = true := rfl
private def d59_l3 : List DesubTree := d62 :: d59_l4
private theorem d59_l3_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 3 d59_l3 = true := checkDesubChildren_cons_of d62_ok d59_l4_ok
private def d63_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d63_tl_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 5 d63_tl = true := rfl
private def d64 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h58_st ((A0.setP 0 2).setS 1 4) d64 = true := rfl
private def d63_l4 : List DesubTree := d64 :: d63_tl
private theorem d63_l4_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 4 d63_l4 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DG 0 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h58_st ((A0.setP 0 2).setS 1 3) d65 = true := rfl
private def d63_l3 : List DesubTree := d65 :: d63_l4
private theorem d63_l3_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 3 d63_l3 = true := checkDesubChildren_cons_of d65_ok d63_l4_ok
private def d66 : DesubTree := (DG 0 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h58_st ((A0.setP 0 2).setS 1 2) d66 = true := rfl
private def d63_l2 : List DesubTree := d66 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 2 d63_l2 = true := checkDesubChildren_cons_of d66_ok d63_l3_ok
private def d67 : DesubTree := (DG 0 0)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h58_st ((A0.setP 0 2).setS 1 1) d67 = true := rfl
private def d63_l1 : List DesubTree := d67 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 1 d63_l1 = true := checkDesubChildren_cons_of d67_ok d63_l2_ok
private def d68 : DesubTree := (DG 0 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h58_st ((A0.setP 0 2).setS 1 0) d68 = true := rfl
private def d63_l0 : List DesubTree := d68 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS1Tbl h58_st (A0.setP 0 2) 1 T 0 d63_l0 = true := checkDesubChildren_cons_of d68_ok d63_l1_ok
private def d63 : DesubTree := BS 1 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 2) d63 = true := checkDesubTree_branchS_of rfl d63_l0_ok
private def d59_l2 : List DesubTree := d63 :: d59_l3
private theorem d59_l2_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 2 d59_l2 = true := checkDesubChildren_cons_of d63_ok d59_l3_ok
private def d69 : DesubTree := (DR 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 1) d69 = true := rfl
private def d59_l1 : List DesubTree := d69 :: d59_l2
private theorem d59_l1_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 1 d59_l1 = true := checkDesubChildren_cons_of d69_ok d59_l2_ok
private def d70 : DesubTree := (DR 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h58_st (A0.setP 0 0) d70 = true := rfl
private def d59_l0 : List DesubTree := d70 :: d59_l1
private theorem d59_l0_ok : checkDesubChildren certSigmaS1Tbl h58_st A0 0 F 0 d59_l0 = true := checkDesubChildren_cons_of d70_ok d59_l1_ok
private def d59 : DesubTree := BP 0 d59_l0
private theorem d59_ok : checkDesubTree certSigmaS1Tbl h58_st A0 d59 = true := checkDesubTree_branchP_of rfl d59_l0_ok
private def h58 : HereWit := HD d59
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F,T,T] h58 = true := checkHereWit_deadDesub_of (st' := h58_st) rfl d59_ok
private def h72_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d73_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d73_tl_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 6 d73_tl = true := rfl
private def d74 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 5) d74 = true := rfl
private def d73_l5 : List DesubTree := d74 :: d73_tl
private theorem d73_l5_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 5 d73_l5 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 4) d75 = true := rfl
private def d73_l4 : List DesubTree := d75 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 4 d73_l4 = true := checkDesubChildren_cons_of d75_ok d73_l5_ok
private def d76 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 3) d76 = true := rfl
private def d73_l3 : List DesubTree := d76 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 3 d73_l3 = true := checkDesubChildren_cons_of d76_ok d73_l4_ok
private def d77_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 5 d77_tl = true := rfl
private def d78 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setP 0 2).setS 1 4) d78 = true := rfl
private def d77_l4 : List DesubTree := d78 :: d77_tl
private theorem d77_l4_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 4 d77_l4 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d79 : DesubTree := (DG 0 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setP 0 2).setS 1 3) d79 = true := rfl
private def d77_l3 : List DesubTree := d79 :: d77_l4
private theorem d77_l3_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 3 d77_l3 = true := checkDesubChildren_cons_of d79_ok d77_l4_ok
private def d80 : DesubTree := (DG 0 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setP 0 2).setS 1 2) d80 = true := rfl
private def d77_l2 : List DesubTree := d80 :: d77_l3
private theorem d77_l2_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 2 d77_l2 = true := checkDesubChildren_cons_of d80_ok d77_l3_ok
private def d81 : DesubTree := (DG 0 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setP 0 2).setS 1 1) d81 = true := rfl
private def d77_l1 : List DesubTree := d81 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 1 d77_l1 = true := checkDesubChildren_cons_of d81_ok d77_l2_ok
private def d82 : DesubTree := (DG 0 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setP 0 2).setS 1 0) d82 = true := rfl
private def d77_l0 : List DesubTree := d82 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setP 0 2) 1 T 0 d77_l0 = true := checkDesubChildren_cons_of d82_ok d77_l1_ok
private def d77 : DesubTree := BS 1 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 2) d77 = true := checkDesubTree_branchS_of rfl d77_l0_ok
private def d73_l2 : List DesubTree := d77 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 2 d73_l2 = true := checkDesubChildren_cons_of d77_ok d73_l3_ok
private def d83 : DesubTree := (DR 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 1) d83 = true := rfl
private def d73_l1 : List DesubTree := d83 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 1 d73_l1 = true := checkDesubChildren_cons_of d83_ok d73_l2_ok
private def d84 : DesubTree := (DR 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setP 0 0) d84 = true := rfl
private def d73_l0 : List DesubTree := d84 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 F 0 d73_l0 = true := checkDesubChildren_cons_of d84_ok d73_l1_ok
private def d73 : DesubTree := BP 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h72_st A0 d73 = true := checkDesubTree_branchP_of rfl d73_l0_ok
private def h72 : HereWit := HD d73
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F,T,T,F] h72 = true := checkHereWit_deadDesub_of (st' := h72_st) rfl d73_ok
private def h86 : HereWit := (DF 2)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F,T,T,F,F] h86 = true := rfl
private def t87 : ShortTree := PF
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,F,F,F] t87 = true := rfl
private def h89_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [T])] 7)
private def d90_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d90_tl_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 6 d90_tl = true := rfl
private def d91 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 5) d91 = true := rfl
private def d90_l5 : List DesubTree := d91 :: d90_tl
private theorem d90_l5_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 5 d90_l5 = true := checkDesubChildren_cons_of d91_ok d90_tl_ok
private def d92 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 4) d92 = true := rfl
private def d90_l4 : List DesubTree := d92 :: d90_l5
private theorem d90_l4_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 4 d90_l4 = true := checkDesubChildren_cons_of d92_ok d90_l5_ok
private def d93 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 3) d93 = true := rfl
private def d90_l3 : List DesubTree := d93 :: d90_l4
private theorem d90_l3_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 3 d90_l3 = true := checkDesubChildren_cons_of d93_ok d90_l4_ok
private def d94_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d94_tl_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 5 d94_tl = true := rfl
private def d95 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d95_ok : checkDesubTree certSigmaS1Tbl h89_st ((A0.setP 0 2).setS 1 4) d95 = true := rfl
private def d94_l4 : List DesubTree := d95 :: d94_tl
private theorem d94_l4_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 4 d94_l4 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d96 : DesubTree := (DG 0 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h89_st ((A0.setP 0 2).setS 1 3) d96 = true := rfl
private def d94_l3 : List DesubTree := d96 :: d94_l4
private theorem d94_l3_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 3 d94_l3 = true := checkDesubChildren_cons_of d96_ok d94_l4_ok
private def d97 : DesubTree := (DG 0 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h89_st ((A0.setP 0 2).setS 1 2) d97 = true := rfl
private def d94_l2 : List DesubTree := d97 :: d94_l3
private theorem d94_l2_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 2 d94_l2 = true := checkDesubChildren_cons_of d97_ok d94_l3_ok
private def d98 : DesubTree := (DG 0 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h89_st ((A0.setP 0 2).setS 1 1) d98 = true := rfl
private def d94_l1 : List DesubTree := d98 :: d94_l2
private theorem d94_l1_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 1 d94_l1 = true := checkDesubChildren_cons_of d98_ok d94_l2_ok
private def d99 : DesubTree := (DG 0 0)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h89_st ((A0.setP 0 2).setS 1 0) d99 = true := rfl
private def d94_l0 : List DesubTree := d99 :: d94_l1
private theorem d94_l0_ok : checkDesubChildren certSigmaS1Tbl h89_st (A0.setP 0 2) 1 T 0 d94_l0 = true := checkDesubChildren_cons_of d99_ok d94_l1_ok
private def d94 : DesubTree := BS 1 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 2) d94 = true := checkDesubTree_branchS_of rfl d94_l0_ok
private def d90_l2 : List DesubTree := d94 :: d90_l3
private theorem d90_l2_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 2 d90_l2 = true := checkDesubChildren_cons_of d94_ok d90_l3_ok
private def d100 : DesubTree := (DR 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 1) d100 = true := rfl
private def d90_l1 : List DesubTree := d100 :: d90_l2
private theorem d90_l1_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 1 d90_l1 = true := checkDesubChildren_cons_of d100_ok d90_l2_ok
private def d101 : DesubTree := (DR 0)
private theorem d101_ok : checkDesubTree certSigmaS1Tbl h89_st (A0.setP 0 0) d101 = true := rfl
private def d90_l0 : List DesubTree := d101 :: d90_l1
private theorem d90_l0_ok : checkDesubChildren certSigmaS1Tbl h89_st A0 0 F 0 d90_l0 = true := checkDesubChildren_cons_of d101_ok d90_l1_ok
private def d90 : DesubTree := BP 0 d90_l0
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h89_st A0 d90 = true := checkDesubTree_branchP_of rfl d90_l0_ok
private def h89 : HereWit := HD d90
private theorem h89_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,F,T,T,F,F,T] h89 = true := checkHereWit_deadDesub_of (st' := h89_st) rfl d90_ok
private def t88 : ShortTree := SL h89
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,F,F,T] t88 = true := checkShortTree_leaf_of rfl h89_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,F,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,F,T] t102 = true := rfl
private def t71 : ShortTree := SN (some h72) t85 t102
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,F] t71 = true := checkShortTree_node_of h72_ok t85_ok t102_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T,T] t103 = true := rfl
private def t57 : ShortTree := SN (some h58) t71 t103
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T,T] t57 = true := checkShortTree_node_of h58_ok t71_ok t103_ok
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F,T] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def h105_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F]] [] [T])] 7)
private def d106_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d106_tl_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 6 d106_tl = true := rfl
private def d107 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 5) d107 = true := rfl
private def d106_l5 : List DesubTree := d107 :: d106_tl
private theorem d106_l5_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 5 d106_l5 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d108 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 4) d108 = true := rfl
private def d106_l4 : List DesubTree := d108 :: d106_l5
private theorem d106_l4_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 4 d106_l4 = true := checkDesubChildren_cons_of d108_ok d106_l5_ok
private def d109 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 3) d109 = true := rfl
private def d106_l3 : List DesubTree := d109 :: d106_l4
private theorem d106_l3_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 3 d106_l3 = true := checkDesubChildren_cons_of d109_ok d106_l4_ok
private def d110_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 5 d110_tl = true := rfl
private def d111 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h105_st ((A0.setP 0 2).setS 1 4) d111 = true := rfl
private def d110_l4 : List DesubTree := d111 :: d110_tl
private theorem d110_l4_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 4 d110_l4 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DG 0 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h105_st ((A0.setP 0 2).setS 1 3) d112 = true := rfl
private def d110_l3 : List DesubTree := d112 :: d110_l4
private theorem d110_l3_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 3 d110_l3 = true := checkDesubChildren_cons_of d112_ok d110_l4_ok
private def d113 : DesubTree := (DG 0 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h105_st ((A0.setP 0 2).setS 1 2) d113 = true := rfl
private def d110_l2 : List DesubTree := d113 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 2 d110_l2 = true := checkDesubChildren_cons_of d113_ok d110_l3_ok
private def d114 : DesubTree := (DG 0 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h105_st ((A0.setP 0 2).setS 1 1) d114 = true := rfl
private def d110_l1 : List DesubTree := d114 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 1 d110_l1 = true := checkDesubChildren_cons_of d114_ok d110_l2_ok
private def d115 : DesubTree := (DG 0 0)
private theorem d115_ok : checkDesubTree certSigmaS1Tbl h105_st ((A0.setP 0 2).setS 1 0) d115 = true := rfl
private def d110_l0 : List DesubTree := d115 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl h105_st (A0.setP 0 2) 1 T 0 d110_l0 = true := checkDesubChildren_cons_of d115_ok d110_l1_ok
private def d110 : DesubTree := BS 1 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 2) d110 = true := checkDesubTree_branchS_of rfl d110_l0_ok
private def d106_l2 : List DesubTree := d110 :: d106_l3
private theorem d106_l2_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 2 d106_l2 = true := checkDesubChildren_cons_of d110_ok d106_l3_ok
private def d116 : DesubTree := (DR 0)
private theorem d116_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 1) d116 = true := rfl
private def d106_l1 : List DesubTree := d116 :: d106_l2
private theorem d106_l1_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 1 d106_l1 = true := checkDesubChildren_cons_of d116_ok d106_l2_ok
private def d117 : DesubTree := (DR 0)
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h105_st (A0.setP 0 0) d117 = true := rfl
private def d106_l0 : List DesubTree := d117 :: d106_l1
private theorem d106_l0_ok : checkDesubChildren certSigmaS1Tbl h105_st A0 0 F 0 d106_l0 = true := checkDesubChildren_cons_of d117_ok d106_l1_ok
private def d106 : DesubTree := BP 0 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h105_st A0 d106 = true := checkDesubTree_branchP_of rfl d106_l0_ok
private def h105 : HereWit := HD d106
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,T] h105 = true := checkHereWit_deadDesub_of (st' := h105_st) rfl d106_ok
private def h119_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F]] [] [T])] 7)
private def d120_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d120_tl_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 6 d120_tl = true := rfl
private def d121 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 5) d121 = true := rfl
private def d120_l5 : List DesubTree := d121 :: d120_tl
private theorem d120_l5_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 5 d120_l5 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 4) d122 = true := rfl
private def d120_l4 : List DesubTree := d122 :: d120_l5
private theorem d120_l4_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 4 d120_l4 = true := checkDesubChildren_cons_of d122_ok d120_l5_ok
private def d123 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 3) d123 = true := rfl
private def d120_l3 : List DesubTree := d123 :: d120_l4
private theorem d120_l3_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 3 d120_l3 = true := checkDesubChildren_cons_of d123_ok d120_l4_ok
private def d124_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 5 d124_tl = true := rfl
private def d125 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h119_st ((A0.setP 0 2).setS 1 4) d125 = true := rfl
private def d124_l4 : List DesubTree := d125 :: d124_tl
private theorem d124_l4_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 4 d124_l4 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h119_st ((A0.setP 0 2).setS 1 3) d126 = true := rfl
private def d124_l3 : List DesubTree := d126 :: d124_l4
private theorem d124_l3_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 3 d124_l3 = true := checkDesubChildren_cons_of d126_ok d124_l4_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h119_st ((A0.setP 0 2).setS 1 2) d127 = true := rfl
private def d124_l2 : List DesubTree := d127 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 2 d124_l2 = true := checkDesubChildren_cons_of d127_ok d124_l3_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h119_st ((A0.setP 0 2).setS 1 1) d128 = true := rfl
private def d124_l1 : List DesubTree := d128 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 1 d124_l1 = true := checkDesubChildren_cons_of d128_ok d124_l2_ok
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h119_st ((A0.setP 0 2).setS 1 0) d129 = true := rfl
private def d124_l0 : List DesubTree := d129 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS1Tbl h119_st (A0.setP 0 2) 1 T 0 d124_l0 = true := checkDesubChildren_cons_of d129_ok d124_l1_ok
private def d124 : DesubTree := BS 1 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 2) d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def d120_l2 : List DesubTree := d124 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 2 d120_l2 = true := checkDesubChildren_cons_of d124_ok d120_l3_ok
private def d130 : DesubTree := (DR 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 1) d130 = true := rfl
private def d120_l1 : List DesubTree := d130 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 1 d120_l1 = true := checkDesubChildren_cons_of d130_ok d120_l2_ok
private def d131 : DesubTree := (DR 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h119_st (A0.setP 0 0) d131 = true := rfl
private def d120_l0 : List DesubTree := d131 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS1Tbl h119_st A0 0 F 0 d120_l0 = true := checkDesubChildren_cons_of d131_ok d120_l1_ok
private def d120 : DesubTree := BP 0 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h119_st A0 d120 = true := checkDesubTree_branchP_of rfl d120_l0_ok
private def h119 : HereWit := HD d120
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,T,F] h119 = true := checkHereWit_deadDesub_of (st' := h119_st) rfl d120_ok
private def h133 : HereWit := (DF 2)
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,T,F,F] h133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,F] t134 = true := rfl
private def h136_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d137_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d137_tl_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 6 d137_tl = true := rfl
private def d138 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 5) d138 = true := rfl
private def d137_l5 : List DesubTree := d138 :: d137_tl
private theorem d137_l5_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 5 d137_l5 = true := checkDesubChildren_cons_of d138_ok d137_tl_ok
private def d139 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 4) d139 = true := rfl
private def d137_l4 : List DesubTree := d139 :: d137_l5
private theorem d137_l4_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 4 d137_l4 = true := checkDesubChildren_cons_of d139_ok d137_l5_ok
private def d140 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 3) d140 = true := rfl
private def d137_l3 : List DesubTree := d140 :: d137_l4
private theorem d137_l3_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 3 d137_l3 = true := checkDesubChildren_cons_of d140_ok d137_l4_ok
private def d141_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d141_tl_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 5 d141_tl = true := rfl
private def d142 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h136_st ((A0.setP 0 2).setS 1 4) d142 = true := rfl
private def d141_l4 : List DesubTree := d142 :: d141_tl
private theorem d141_l4_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 4 d141_l4 = true := checkDesubChildren_cons_of d142_ok d141_tl_ok
private def d143 : DesubTree := (DG 0 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h136_st ((A0.setP 0 2).setS 1 3) d143 = true := rfl
private def d141_l3 : List DesubTree := d143 :: d141_l4
private theorem d141_l3_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 3 d141_l3 = true := checkDesubChildren_cons_of d143_ok d141_l4_ok
private def d144 : DesubTree := (DG 0 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h136_st ((A0.setP 0 2).setS 1 2) d144 = true := rfl
private def d141_l2 : List DesubTree := d144 :: d141_l3
private theorem d141_l2_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 2 d141_l2 = true := checkDesubChildren_cons_of d144_ok d141_l3_ok
private def d145 : DesubTree := (DG 0 0)
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h136_st ((A0.setP 0 2).setS 1 1) d145 = true := rfl
private def d141_l1 : List DesubTree := d145 :: d141_l2
private theorem d141_l1_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 1 d141_l1 = true := checkDesubChildren_cons_of d145_ok d141_l2_ok
private def d146 : DesubTree := (DG 0 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h136_st ((A0.setP 0 2).setS 1 0) d146 = true := rfl
private def d141_l0 : List DesubTree := d146 :: d141_l1
private theorem d141_l0_ok : checkDesubChildren certSigmaS1Tbl h136_st (A0.setP 0 2) 1 T 0 d141_l0 = true := checkDesubChildren_cons_of d146_ok d141_l1_ok
private def d141 : DesubTree := BS 1 d141_l0
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 2) d141 = true := checkDesubTree_branchS_of rfl d141_l0_ok
private def d137_l2 : List DesubTree := d141 :: d137_l3
private theorem d137_l2_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 2 d137_l2 = true := checkDesubChildren_cons_of d141_ok d137_l3_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 1) d147 = true := rfl
private def d137_l1 : List DesubTree := d147 :: d137_l2
private theorem d137_l1_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 1 d137_l1 = true := checkDesubChildren_cons_of d147_ok d137_l2_ok
private def d148 : DesubTree := (DR 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setP 0 0) d148 = true := rfl
private def d137_l0 : List DesubTree := d148 :: d137_l1
private theorem d137_l0_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 F 0 d137_l0 = true := checkDesubChildren_cons_of d148_ok d137_l1_ok
private def d137 : DesubTree := BP 0 d137_l0
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h136_st A0 d137 = true := checkDesubTree_branchP_of rfl d137_l0_ok
private def h136 : HereWit := HD d137
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,T,F,F,T] h136 = true := checkHereWit_deadDesub_of (st' := h136_st) rfl d137_ok
private def h150_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d151_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d151_tl_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 6 d151_tl = true := rfl
private def d152 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 5) d152 = true := rfl
private def d151_l5 : List DesubTree := d152 :: d151_tl
private theorem d151_l5_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 5 d151_l5 = true := checkDesubChildren_cons_of d152_ok d151_tl_ok
private def d153 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 4) d153 = true := rfl
private def d151_l4 : List DesubTree := d153 :: d151_l5
private theorem d151_l4_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 4 d151_l4 = true := checkDesubChildren_cons_of d153_ok d151_l5_ok
private def d154 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 3) d154 = true := rfl
private def d151_l3 : List DesubTree := d154 :: d151_l4
private theorem d151_l3_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 3 d151_l3 = true := checkDesubChildren_cons_of d154_ok d151_l4_ok
private def d155_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d155_tl_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 5 d155_tl = true := rfl
private def d156 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h150_st ((A0.setP 0 2).setS 1 4) d156 = true := rfl
private def d155_l4 : List DesubTree := d156 :: d155_tl
private theorem d155_l4_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 4 d155_l4 = true := checkDesubChildren_cons_of d156_ok d155_tl_ok
private def d157 : DesubTree := (DG 0 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h150_st ((A0.setP 0 2).setS 1 3) d157 = true := rfl
private def d155_l3 : List DesubTree := d157 :: d155_l4
private theorem d155_l3_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 3 d155_l3 = true := checkDesubChildren_cons_of d157_ok d155_l4_ok
private def d158 : DesubTree := (DG 0 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h150_st ((A0.setP 0 2).setS 1 2) d158 = true := rfl
private def d155_l2 : List DesubTree := d158 :: d155_l3
private theorem d155_l2_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 2 d155_l2 = true := checkDesubChildren_cons_of d158_ok d155_l3_ok
private def d159 : DesubTree := (DG 0 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h150_st ((A0.setP 0 2).setS 1 1) d159 = true := rfl
private def d155_l1 : List DesubTree := d159 :: d155_l2
private theorem d155_l1_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 1 d155_l1 = true := checkDesubChildren_cons_of d159_ok d155_l2_ok
private def d160 : DesubTree := (DG 0 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h150_st ((A0.setP 0 2).setS 1 0) d160 = true := rfl
private def d155_l0 : List DesubTree := d160 :: d155_l1
private theorem d155_l0_ok : checkDesubChildren certSigmaS1Tbl h150_st (A0.setP 0 2) 1 T 0 d155_l0 = true := checkDesubChildren_cons_of d160_ok d155_l1_ok
private def d155 : DesubTree := BS 1 d155_l0
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 2) d155 = true := checkDesubTree_branchS_of rfl d155_l0_ok
private def d151_l2 : List DesubTree := d155 :: d151_l3
private theorem d151_l2_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 2 d151_l2 = true := checkDesubChildren_cons_of d155_ok d151_l3_ok
private def d161 : DesubTree := (DR 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 1) d161 = true := rfl
private def d151_l1 : List DesubTree := d161 :: d151_l2
private theorem d151_l1_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 1 d151_l1 = true := checkDesubChildren_cons_of d161_ok d151_l2_ok
private def d162 : DesubTree := (DR 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h150_st (A0.setP 0 0) d162 = true := rfl
private def d151_l0 : List DesubTree := d162 :: d151_l1
private theorem d151_l0_ok : checkDesubChildren certSigmaS1Tbl h150_st A0 0 F 0 d151_l0 = true := checkDesubChildren_cons_of d162_ok d151_l1_ok
private def d151 : DesubTree := BP 0 d151_l0
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h150_st A0 d151 = true := checkDesubTree_branchP_of rfl d151_l0_ok
private def h150 : HereWit := HD d151
private theorem h150_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,F,T,T,F,F,T,F] h150 = true := checkHereWit_deadDesub_of (st' := h150_st) rfl d151_ok
private def t163 : ShortTree := (SL (DF 2))
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t163 = true := rfl
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t164 = true := rfl
private def t149 : ShortTree := SN (some h150) t163 t164
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,T,F] t149 = true := checkShortTree_node_of h150_ok t163_ok t164_ok
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,T,T] t165 = true := rfl
private def t135 : ShortTree := SN (some h136) t149 t165
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F,T] t135 = true := checkShortTree_node_of h136_ok t149_ok t165_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F,T] t166 = true := rfl
private def t118 : ShortTree := SN (some h119) t132 t166
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,F] t118 = true := checkShortTree_node_of h119_ok t132_ok t166_ok
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T,T] t167 = true := rfl
private def t104 : ShortTree := SN (some h105) t118 t167
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T,T] t104 = true := checkShortTree_node_of h105_ok t118_ok t167_ok
private def t37 : ShortTree := SN (some h38) t51 t104
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F,T] t37 = true := checkShortTree_node_of h38_ok t51_ok t104_ok
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def h169 : HereWit := (DF 2)
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T] h169 = true := rfl
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,F] t170 = true := rfl
private def h172_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d173_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d173_tl_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 6 d173_tl = true := rfl
private def d174 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d174_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 5) d174 = true := rfl
private def d173_l5 : List DesubTree := d174 :: d173_tl
private theorem d173_l5_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 5 d173_l5 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d175 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d175_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 4) d175 = true := rfl
private def d173_l4 : List DesubTree := d175 :: d173_l5
private theorem d173_l4_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 4 d173_l4 = true := checkDesubChildren_cons_of d175_ok d173_l5_ok
private def d176 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d176_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 3) d176 = true := rfl
private def d173_l3 : List DesubTree := d176 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 3 d173_l3 = true := checkDesubChildren_cons_of d176_ok d173_l4_ok
private def d177_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 5 d177_tl = true := rfl
private def d178 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d178_ok : checkDesubTree certSigmaS1Tbl h172_st ((A0.setP 0 2).setS 1 4) d178 = true := rfl
private def d177_l4 : List DesubTree := d178 :: d177_tl
private theorem d177_l4_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 4 d177_l4 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d179 : DesubTree := (DG 0 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl h172_st ((A0.setP 0 2).setS 1 3) d179 = true := rfl
private def d177_l3 : List DesubTree := d179 :: d177_l4
private theorem d177_l3_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 3 d177_l3 = true := checkDesubChildren_cons_of d179_ok d177_l4_ok
private def d180 : DesubTree := (DG 0 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl h172_st ((A0.setP 0 2).setS 1 2) d180 = true := rfl
private def d177_l2 : List DesubTree := d180 :: d177_l3
private theorem d177_l2_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 2 d177_l2 = true := checkDesubChildren_cons_of d180_ok d177_l3_ok
private def d181 : DesubTree := (DG 0 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl h172_st ((A0.setP 0 2).setS 1 1) d181 = true := rfl
private def d177_l1 : List DesubTree := d181 :: d177_l2
private theorem d177_l1_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 1 d177_l1 = true := checkDesubChildren_cons_of d181_ok d177_l2_ok
private def d182 : DesubTree := (DG 0 0)
private theorem d182_ok : checkDesubTree certSigmaS1Tbl h172_st ((A0.setP 0 2).setS 1 0) d182 = true := rfl
private def d177_l0 : List DesubTree := d182 :: d177_l1
private theorem d177_l0_ok : checkDesubChildren certSigmaS1Tbl h172_st (A0.setP 0 2) 1 T 0 d177_l0 = true := checkDesubChildren_cons_of d182_ok d177_l1_ok
private def d177 : DesubTree := BS 1 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 2) d177 = true := checkDesubTree_branchS_of rfl d177_l0_ok
private def d173_l2 : List DesubTree := d177 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 2 d173_l2 = true := checkDesubChildren_cons_of d177_ok d173_l3_ok
private def d183 : DesubTree := (DR 0)
private theorem d183_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 1) d183 = true := rfl
private def d173_l1 : List DesubTree := d183 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 1 d173_l1 = true := checkDesubChildren_cons_of d183_ok d173_l2_ok
private def d184 : DesubTree := (DR 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h172_st (A0.setP 0 0) d184 = true := rfl
private def d173_l0 : List DesubTree := d184 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS1Tbl h172_st A0 0 F 0 d173_l0 = true := checkDesubChildren_cons_of d184_ok d173_l1_ok
private def d173 : DesubTree := BP 0 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS1Tbl h172_st A0 d173 = true := checkDesubTree_branchP_of rfl d173_l0_ok
private def h172 : HereWit := HD d173
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T] h172 = true := checkHereWit_deadDesub_of (st' := h172_st) rfl d173_ok
private def h186_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d187_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d187_tl_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 6 d187_tl = true := rfl
private def d188 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 5) d188 = true := rfl
private def d187_l5 : List DesubTree := d188 :: d187_tl
private theorem d187_l5_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 5 d187_l5 = true := checkDesubChildren_cons_of d188_ok d187_tl_ok
private def d189 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 4) d189 = true := rfl
private def d187_l4 : List DesubTree := d189 :: d187_l5
private theorem d187_l4_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 4 d187_l4 = true := checkDesubChildren_cons_of d189_ok d187_l5_ok
private def d190 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 3) d190 = true := rfl
private def d187_l3 : List DesubTree := d190 :: d187_l4
private theorem d187_l3_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 3 d187_l3 = true := checkDesubChildren_cons_of d190_ok d187_l4_ok
private def d191_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d191_tl_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 5 d191_tl = true := rfl
private def d192 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setP 0 2).setS 1 4) d192 = true := rfl
private def d191_l4 : List DesubTree := d192 :: d191_tl
private theorem d191_l4_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 4 d191_l4 = true := checkDesubChildren_cons_of d192_ok d191_tl_ok
private def d193 : DesubTree := (DG 0 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setP 0 2).setS 1 3) d193 = true := rfl
private def d191_l3 : List DesubTree := d193 :: d191_l4
private theorem d191_l3_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 3 d191_l3 = true := checkDesubChildren_cons_of d193_ok d191_l4_ok
private def d194 : DesubTree := (DG 0 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setP 0 2).setS 1 2) d194 = true := rfl
private def d191_l2 : List DesubTree := d194 :: d191_l3
private theorem d191_l2_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 2 d191_l2 = true := checkDesubChildren_cons_of d194_ok d191_l3_ok
private def d195 : DesubTree := (DG 0 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setP 0 2).setS 1 1) d195 = true := rfl
private def d191_l1 : List DesubTree := d195 :: d191_l2
private theorem d191_l1_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 1 d191_l1 = true := checkDesubChildren_cons_of d195_ok d191_l2_ok
private def d196 : DesubTree := (DG 0 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setP 0 2).setS 1 0) d196 = true := rfl
private def d191_l0 : List DesubTree := d196 :: d191_l1
private theorem d191_l0_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setP 0 2) 1 T 0 d191_l0 = true := checkDesubChildren_cons_of d196_ok d191_l1_ok
private def d191 : DesubTree := BS 1 d191_l0
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 2) d191 = true := checkDesubTree_branchS_of rfl d191_l0_ok
private def d187_l2 : List DesubTree := d191 :: d187_l3
private theorem d187_l2_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 2 d187_l2 = true := checkDesubChildren_cons_of d191_ok d187_l3_ok
private def d197 : DesubTree := (DR 0)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 1) d197 = true := rfl
private def d187_l1 : List DesubTree := d197 :: d187_l2
private theorem d187_l1_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 1 d187_l1 = true := checkDesubChildren_cons_of d197_ok d187_l2_ok
private def d198 : DesubTree := (DR 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setP 0 0) d198 = true := rfl
private def d187_l0 : List DesubTree := d198 :: d187_l1
private theorem d187_l0_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 F 0 d187_l0 = true := checkDesubChildren_cons_of d198_ok d187_l1_ok
private def d187 : DesubTree := BP 0 d187_l0
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h186_st A0 d187 = true := checkDesubTree_branchP_of rfl d187_l0_ok
private def h186 : HereWit := HD d187
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F] h186 = true := checkHereWit_deadDesub_of (st' := h186_st) rfl d187_ok
private def h200 : HereWit := (DF 2)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,F] t201 = true := rfl
private def h203_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [] [T])] 7)
private def d204_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d204_tl_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 6 d204_tl = true := rfl
private def d205 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 5) d205 = true := rfl
private def d204_l5 : List DesubTree := d205 :: d204_tl
private theorem d204_l5_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 5 d204_l5 = true := checkDesubChildren_cons_of d205_ok d204_tl_ok
private def d206 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 4) d206 = true := rfl
private def d204_l4 : List DesubTree := d206 :: d204_l5
private theorem d204_l4_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 4 d204_l4 = true := checkDesubChildren_cons_of d206_ok d204_l5_ok
private def d207 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 3) d207 = true := rfl
private def d204_l3 : List DesubTree := d207 :: d204_l4
private theorem d204_l3_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 3 d204_l3 = true := checkDesubChildren_cons_of d207_ok d204_l4_ok
private def d208_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d208_tl_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 5 d208_tl = true := rfl
private def d209 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h203_st ((A0.setP 0 2).setS 1 4) d209 = true := rfl
private def d208_l4 : List DesubTree := d209 :: d208_tl
private theorem d208_l4_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 4 d208_l4 = true := checkDesubChildren_cons_of d209_ok d208_tl_ok
private def d210 : DesubTree := (DG 0 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h203_st ((A0.setP 0 2).setS 1 3) d210 = true := rfl
private def d208_l3 : List DesubTree := d210 :: d208_l4
private theorem d208_l3_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 3 d208_l3 = true := checkDesubChildren_cons_of d210_ok d208_l4_ok
private def d211 : DesubTree := (DG 0 0)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h203_st ((A0.setP 0 2).setS 1 2) d211 = true := rfl
private def d208_l2 : List DesubTree := d211 :: d208_l3
private theorem d208_l2_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 2 d208_l2 = true := checkDesubChildren_cons_of d211_ok d208_l3_ok
private def d212 : DesubTree := (DG 0 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h203_st ((A0.setP 0 2).setS 1 1) d212 = true := rfl
private def d208_l1 : List DesubTree := d212 :: d208_l2
private theorem d208_l1_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 1 d208_l1 = true := checkDesubChildren_cons_of d212_ok d208_l2_ok
private def d213 : DesubTree := (DG 0 0)
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h203_st ((A0.setP 0 2).setS 1 0) d213 = true := rfl
private def d208_l0 : List DesubTree := d213 :: d208_l1
private theorem d208_l0_ok : checkDesubChildren certSigmaS1Tbl h203_st (A0.setP 0 2) 1 T 0 d208_l0 = true := checkDesubChildren_cons_of d213_ok d208_l1_ok
private def d208 : DesubTree := BS 1 d208_l0
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 2) d208 = true := checkDesubTree_branchS_of rfl d208_l0_ok
private def d204_l2 : List DesubTree := d208 :: d204_l3
private theorem d204_l2_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 2 d204_l2 = true := checkDesubChildren_cons_of d208_ok d204_l3_ok
private def d214 : DesubTree := (DR 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 1) d214 = true := rfl
private def d204_l1 : List DesubTree := d214 :: d204_l2
private theorem d204_l1_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 1 d204_l1 = true := checkDesubChildren_cons_of d214_ok d204_l2_ok
private def d215 : DesubTree := (DR 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl h203_st (A0.setP 0 0) d215 = true := rfl
private def d204_l0 : List DesubTree := d215 :: d204_l1
private theorem d204_l0_ok : checkDesubChildren certSigmaS1Tbl h203_st A0 0 F 0 d204_l0 = true := checkDesubChildren_cons_of d215_ok d204_l1_ok
private def d204 : DesubTree := BP 0 d204_l0
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h203_st A0 d204 = true := checkDesubTree_branchP_of rfl d204_l0_ok
private def h203 : HereWit := HD d204
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T] h203 = true := checkHereWit_deadDesub_of (st' := h203_st) rfl d204_ok
private def h217 : HereWit := (DF 2)
private theorem h217_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T,F] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,F,F] t218 = true := rfl
private def h220 : HereWit := (DF 2)
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T,F,T] h220 = true := rfl
private def t221 : ShortTree := PF
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,F,T,F] t221 = true := rfl
private def h223_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d224_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d224_tl_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 6 d224_tl = true := rfl
private def d225 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d225_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 5) d225 = true := rfl
private def d224_l5 : List DesubTree := d225 :: d224_tl
private theorem d224_l5_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 5 d224_l5 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d226 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d226_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 4) d226 = true := rfl
private def d224_l4 : List DesubTree := d226 :: d224_l5
private theorem d224_l4_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 4 d224_l4 = true := checkDesubChildren_cons_of d226_ok d224_l5_ok
private def d227 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 3) d227 = true := rfl
private def d224_l3 : List DesubTree := d227 :: d224_l4
private theorem d224_l3_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 3 d224_l3 = true := checkDesubChildren_cons_of d227_ok d224_l4_ok
private def d228_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d228_tl_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 5 d228_tl = true := rfl
private def d229 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h223_st ((A0.setP 0 2).setS 1 4) d229 = true := rfl
private def d228_l4 : List DesubTree := d229 :: d228_tl
private theorem d228_l4_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 4 d228_l4 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d230 : DesubTree := (DG 0 0)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h223_st ((A0.setP 0 2).setS 1 3) d230 = true := rfl
private def d228_l3 : List DesubTree := d230 :: d228_l4
private theorem d228_l3_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 3 d228_l3 = true := checkDesubChildren_cons_of d230_ok d228_l4_ok
private def d231 : DesubTree := (DG 0 0)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h223_st ((A0.setP 0 2).setS 1 2) d231 = true := rfl
private def d228_l2 : List DesubTree := d231 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 2 d228_l2 = true := checkDesubChildren_cons_of d231_ok d228_l3_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h223_st ((A0.setP 0 2).setS 1 1) d232 = true := rfl
private def d228_l1 : List DesubTree := d232 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 1 d228_l1 = true := checkDesubChildren_cons_of d232_ok d228_l2_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h223_st ((A0.setP 0 2).setS 1 0) d233 = true := rfl
private def d228_l0 : List DesubTree := d233 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS1Tbl h223_st (A0.setP 0 2) 1 T 0 d228_l0 = true := checkDesubChildren_cons_of d233_ok d228_l1_ok
private def d228 : DesubTree := BS 1 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 2) d228 = true := checkDesubTree_branchS_of rfl d228_l0_ok
private def d224_l2 : List DesubTree := d228 :: d224_l3
private theorem d224_l2_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 2 d224_l2 = true := checkDesubChildren_cons_of d228_ok d224_l3_ok
private def d234 : DesubTree := (DR 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 1) d234 = true := rfl
private def d224_l1 : List DesubTree := d234 :: d224_l2
private theorem d224_l1_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 1 d224_l1 = true := checkDesubChildren_cons_of d234_ok d224_l2_ok
private def d235 : DesubTree := (DR 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h223_st (A0.setP 0 0) d235 = true := rfl
private def d224_l0 : List DesubTree := d235 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS1Tbl h223_st A0 0 F 0 d224_l0 = true := checkDesubChildren_cons_of d235_ok d224_l1_ok
private def d224 : DesubTree := BP 0 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS1Tbl h223_st A0 d224 = true := checkDesubTree_branchP_of rfl d224_l0_ok
private def h223 : HereWit := HD d224
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T,F,T,T] h223 = true := checkHereWit_deadDesub_of (st' := h223_st) rfl d224_ok
private def t222 : ShortTree := SL h223
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,F,T,T] t222 = true := checkShortTree_leaf_of rfl h223_ok
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def h237_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [T])] 7)
private def d238_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d238_tl_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 6 d238_tl = true := rfl
private def d239 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 5) d239 = true := rfl
private def d238_l5 : List DesubTree := d239 :: d238_tl
private theorem d238_l5_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 5 d238_l5 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d240 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d240_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 4) d240 = true := rfl
private def d238_l4 : List DesubTree := d240 :: d238_l5
private theorem d238_l4_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 4 d238_l4 = true := checkDesubChildren_cons_of d240_ok d238_l5_ok
private def d241 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d241_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 3) d241 = true := rfl
private def d238_l3 : List DesubTree := d241 :: d238_l4
private theorem d238_l3_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 3 d238_l3 = true := checkDesubChildren_cons_of d241_ok d238_l4_ok
private def d242_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 5 d242_tl = true := rfl
private def d243 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h237_st ((A0.setP 0 2).setS 1 4) d243 = true := rfl
private def d242_l4 : List DesubTree := d243 :: d242_tl
private theorem d242_l4_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 4 d242_l4 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d244 : DesubTree := (DG 0 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h237_st ((A0.setP 0 2).setS 1 3) d244 = true := rfl
private def d242_l3 : List DesubTree := d244 :: d242_l4
private theorem d242_l3_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 3 d242_l3 = true := checkDesubChildren_cons_of d244_ok d242_l4_ok
private def d245 : DesubTree := (DG 0 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h237_st ((A0.setP 0 2).setS 1 2) d245 = true := rfl
private def d242_l2 : List DesubTree := d245 :: d242_l3
private theorem d242_l2_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 2 d242_l2 = true := checkDesubChildren_cons_of d245_ok d242_l3_ok
private def d246 : DesubTree := (DG 0 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h237_st ((A0.setP 0 2).setS 1 1) d246 = true := rfl
private def d242_l1 : List DesubTree := d246 :: d242_l2
private theorem d242_l1_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 1 d242_l1 = true := checkDesubChildren_cons_of d246_ok d242_l2_ok
private def d247 : DesubTree := (DG 0 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h237_st ((A0.setP 0 2).setS 1 0) d247 = true := rfl
private def d242_l0 : List DesubTree := d247 :: d242_l1
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl h237_st (A0.setP 0 2) 1 T 0 d242_l0 = true := checkDesubChildren_cons_of d247_ok d242_l1_ok
private def d242 : DesubTree := BS 1 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 2) d242 = true := checkDesubTree_branchS_of rfl d242_l0_ok
private def d238_l2 : List DesubTree := d242 :: d238_l3
private theorem d238_l2_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 2 d238_l2 = true := checkDesubChildren_cons_of d242_ok d238_l3_ok
private def d248 : DesubTree := (DR 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 1) d248 = true := rfl
private def d238_l1 : List DesubTree := d248 :: d238_l2
private theorem d238_l1_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 1 d238_l1 = true := checkDesubChildren_cons_of d248_ok d238_l2_ok
private def d249 : DesubTree := (DR 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h237_st (A0.setP 0 0) d249 = true := rfl
private def d238_l0 : List DesubTree := d249 :: d238_l1
private theorem d238_l0_ok : checkDesubChildren certSigmaS1Tbl h237_st A0 0 F 0 d238_l0 = true := checkDesubChildren_cons_of d249_ok d238_l1_ok
private def d238 : DesubTree := BP 0 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h237_st A0 d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private def h237 : HereWit := HD d238
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T,T] h237 = true := checkHereWit_deadDesub_of (st' := h237_st) rfl d238_ok
private def h251_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d252_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d252_tl_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 6 d252_tl = true := rfl
private def d253 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 5) d253 = true := rfl
private def d252_l5 : List DesubTree := d253 :: d252_tl
private theorem d252_l5_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 5 d252_l5 = true := checkDesubChildren_cons_of d253_ok d252_tl_ok
private def d254 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 4) d254 = true := rfl
private def d252_l4 : List DesubTree := d254 :: d252_l5
private theorem d252_l4_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 4 d252_l4 = true := checkDesubChildren_cons_of d254_ok d252_l5_ok
private def d255 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d255_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 3) d255 = true := rfl
private def d252_l3 : List DesubTree := d255 :: d252_l4
private theorem d252_l3_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 3 d252_l3 = true := checkDesubChildren_cons_of d255_ok d252_l4_ok
private def d256_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d256_tl_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 5 d256_tl = true := rfl
private def d257 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl h251_st ((A0.setP 0 2).setS 1 4) d257 = true := rfl
private def d256_l4 : List DesubTree := d257 :: d256_tl
private theorem d256_l4_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 4 d256_l4 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d258 : DesubTree := (DG 0 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h251_st ((A0.setP 0 2).setS 1 3) d258 = true := rfl
private def d256_l3 : List DesubTree := d258 :: d256_l4
private theorem d256_l3_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 3 d256_l3 = true := checkDesubChildren_cons_of d258_ok d256_l4_ok
private def d259 : DesubTree := (DG 0 0)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h251_st ((A0.setP 0 2).setS 1 2) d259 = true := rfl
private def d256_l2 : List DesubTree := d259 :: d256_l3
private theorem d256_l2_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 2 d256_l2 = true := checkDesubChildren_cons_of d259_ok d256_l3_ok
private def d260 : DesubTree := (DG 0 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h251_st ((A0.setP 0 2).setS 1 1) d260 = true := rfl
private def d256_l1 : List DesubTree := d260 :: d256_l2
private theorem d256_l1_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 1 d256_l1 = true := checkDesubChildren_cons_of d260_ok d256_l2_ok
private def d261 : DesubTree := (DG 0 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h251_st ((A0.setP 0 2).setS 1 0) d261 = true := rfl
private def d256_l0 : List DesubTree := d261 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS1Tbl h251_st (A0.setP 0 2) 1 T 0 d256_l0 = true := checkDesubChildren_cons_of d261_ok d256_l1_ok
private def d256 : DesubTree := BS 1 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 2) d256 = true := checkDesubTree_branchS_of rfl d256_l0_ok
private def d252_l2 : List DesubTree := d256 :: d252_l3
private theorem d252_l2_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 2 d252_l2 = true := checkDesubChildren_cons_of d256_ok d252_l3_ok
private def d262 : DesubTree := (DR 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 1) d262 = true := rfl
private def d252_l1 : List DesubTree := d262 :: d252_l2
private theorem d252_l1_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 1 d252_l1 = true := checkDesubChildren_cons_of d262_ok d252_l2_ok
private def d263 : DesubTree := (DR 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h251_st (A0.setP 0 0) d263 = true := rfl
private def d252_l0 : List DesubTree := d263 :: d252_l1
private theorem d252_l0_ok : checkDesubChildren certSigmaS1Tbl h251_st A0 0 F 0 d252_l0 = true := checkDesubChildren_cons_of d263_ok d252_l1_ok
private def d252 : DesubTree := BP 0 d252_l0
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h251_st A0 d252 = true := checkDesubTree_branchP_of rfl d252_l0_ok
private def h251 : HereWit := HD d252
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,F,T,T,F,F,T,T,F] h251 = true := checkHereWit_deadDesub_of (st' := h251_st) rfl d252_ok
private def t264 : ShortTree := (SL (DF 2))
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,T,F,F] t264 = true := rfl
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,T,F,T] t265 = true := rfl
private def t250 : ShortTree := SN (some h251) t264 t265
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,T,F] t250 = true := checkShortTree_node_of h251_ok t264_ok t265_ok
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,T,T] t266 = true := rfl
private def t236 : ShortTree := SN (some h237) t250 t266
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T,T] t236 = true := checkShortTree_node_of h237_ok t250_ok t266_ok
private def t202 : ShortTree := SN (some h203) t216 t236
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t216_ok t236_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t267 : ShortTree := PF
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F,T] t267 = true := rfl
private def t185 : ShortTree := SN (some h186) t199 t267
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,F] t185 = true := checkShortTree_node_of h186_ok t199_ok t267_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T,T] t268 = true := rfl
private def t171 : ShortTree := SN (some h172) t185 t268
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T,T] t171 = true := checkShortTree_node_of h172_ok t185_ok t268_ok
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F,T] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t20 : ShortTree := SN (some h21) t34 t168
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,F] t20 = true := checkShortTree_node_of h21_ok t34_ok t168_ok
private def h270_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F]] [] [T])] 7)
private def d271_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 6 d271_tl = true := rfl
private def d272 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d272_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 5) d272 = true := rfl
private def d271_l5 : List DesubTree := d272 :: d271_tl
private theorem d271_l5_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 5 d271_l5 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d273 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d273_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 4) d273 = true := rfl
private def d271_l4 : List DesubTree := d273 :: d271_l5
private theorem d271_l4_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 4 d271_l4 = true := checkDesubChildren_cons_of d273_ok d271_l5_ok
private def d274 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 3) d274 = true := rfl
private def d271_l3 : List DesubTree := d274 :: d271_l4
private theorem d271_l3_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 3 d271_l3 = true := checkDesubChildren_cons_of d274_ok d271_l4_ok
private def d275_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d275_tl_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 5 d275_tl = true := rfl
private def d276 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h270_st ((A0.setP 0 2).setS 1 4) d276 = true := rfl
private def d275_l4 : List DesubTree := d276 :: d275_tl
private theorem d275_l4_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 4 d275_l4 = true := checkDesubChildren_cons_of d276_ok d275_tl_ok
private def d277 : DesubTree := (DG 0 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl h270_st ((A0.setP 0 2).setS 1 3) d277 = true := rfl
private def d275_l3 : List DesubTree := d277 :: d275_l4
private theorem d275_l3_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 3 d275_l3 = true := checkDesubChildren_cons_of d277_ok d275_l4_ok
private def d278 : DesubTree := (DG 0 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl h270_st ((A0.setP 0 2).setS 1 2) d278 = true := rfl
private def d275_l2 : List DesubTree := d278 :: d275_l3
private theorem d275_l2_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 2 d275_l2 = true := checkDesubChildren_cons_of d278_ok d275_l3_ok
private def d279 : DesubTree := (DG 0 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl h270_st ((A0.setP 0 2).setS 1 1) d279 = true := rfl
private def d275_l1 : List DesubTree := d279 :: d275_l2
private theorem d275_l1_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 1 d275_l1 = true := checkDesubChildren_cons_of d279_ok d275_l2_ok
private def d280 : DesubTree := (DG 0 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl h270_st ((A0.setP 0 2).setS 1 0) d280 = true := rfl
private def d275_l0 : List DesubTree := d280 :: d275_l1
private theorem d275_l0_ok : checkDesubChildren certSigmaS1Tbl h270_st (A0.setP 0 2) 1 T 0 d275_l0 = true := checkDesubChildren_cons_of d280_ok d275_l1_ok
private def d275 : DesubTree := BS 1 d275_l0
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 2) d275 = true := checkDesubTree_branchS_of rfl d275_l0_ok
private def d271_l2 : List DesubTree := d275 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 2 d271_l2 = true := checkDesubChildren_cons_of d275_ok d271_l3_ok
private def d281 : DesubTree := (DR 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 1) d281 = true := rfl
private def d271_l1 : List DesubTree := d281 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 1 d271_l1 = true := checkDesubChildren_cons_of d281_ok d271_l2_ok
private def d282 : DesubTree := (DR 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setP 0 0) d282 = true := rfl
private def d271_l0 : List DesubTree := d282 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 F 0 d271_l0 = true := checkDesubChildren_cons_of d282_ok d271_l1_ok
private def d271 : DesubTree := BP 0 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl h270_st A0 d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def h270 : HereWit := HD d271
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T] h270 = true := checkHereWit_deadDesub_of (st' := h270_st) rfl d271_ok
private def h284_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F]] [] [T])] 7)
private def d285_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d285_tl_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 6 d285_tl = true := rfl
private def d286 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 5) d286 = true := rfl
private def d285_l5 : List DesubTree := d286 :: d285_tl
private theorem d285_l5_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 5 d285_l5 = true := checkDesubChildren_cons_of d286_ok d285_tl_ok
private def d287 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 4) d287 = true := rfl
private def d285_l4 : List DesubTree := d287 :: d285_l5
private theorem d285_l4_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 4 d285_l4 = true := checkDesubChildren_cons_of d287_ok d285_l5_ok
private def d288 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 3) d288 = true := rfl
private def d285_l3 : List DesubTree := d288 :: d285_l4
private theorem d285_l3_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 3 d285_l3 = true := checkDesubChildren_cons_of d288_ok d285_l4_ok
private def d289_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d289_tl_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 5 d289_tl = true := rfl
private def d290 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h284_st ((A0.setP 0 2).setS 1 4) d290 = true := rfl
private def d289_l4 : List DesubTree := d290 :: d289_tl
private theorem d289_l4_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 4 d289_l4 = true := checkDesubChildren_cons_of d290_ok d289_tl_ok
private def d291 : DesubTree := (DG 0 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h284_st ((A0.setP 0 2).setS 1 3) d291 = true := rfl
private def d289_l3 : List DesubTree := d291 :: d289_l4
private theorem d289_l3_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 3 d289_l3 = true := checkDesubChildren_cons_of d291_ok d289_l4_ok
private def d292 : DesubTree := (DG 0 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h284_st ((A0.setP 0 2).setS 1 2) d292 = true := rfl
private def d289_l2 : List DesubTree := d292 :: d289_l3
private theorem d289_l2_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 2 d289_l2 = true := checkDesubChildren_cons_of d292_ok d289_l3_ok
private def d293 : DesubTree := (DG 0 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h284_st ((A0.setP 0 2).setS 1 1) d293 = true := rfl
private def d289_l1 : List DesubTree := d293 :: d289_l2
private theorem d289_l1_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 1 d289_l1 = true := checkDesubChildren_cons_of d293_ok d289_l2_ok
private def d294 : DesubTree := (DG 0 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h284_st ((A0.setP 0 2).setS 1 0) d294 = true := rfl
private def d289_l0 : List DesubTree := d294 :: d289_l1
private theorem d289_l0_ok : checkDesubChildren certSigmaS1Tbl h284_st (A0.setP 0 2) 1 T 0 d289_l0 = true := checkDesubChildren_cons_of d294_ok d289_l1_ok
private def d289 : DesubTree := BS 1 d289_l0
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 2) d289 = true := checkDesubTree_branchS_of rfl d289_l0_ok
private def d285_l2 : List DesubTree := d289 :: d285_l3
private theorem d285_l2_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 2 d285_l2 = true := checkDesubChildren_cons_of d289_ok d285_l3_ok
private def d295 : DesubTree := (DR 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 1) d295 = true := rfl
private def d285_l1 : List DesubTree := d295 :: d285_l2
private theorem d285_l1_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 1 d285_l1 = true := checkDesubChildren_cons_of d295_ok d285_l2_ok
private def d296 : DesubTree := (DR 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h284_st (A0.setP 0 0) d296 = true := rfl
private def d285_l0 : List DesubTree := d296 :: d285_l1
private theorem d285_l0_ok : checkDesubChildren certSigmaS1Tbl h284_st A0 0 F 0 d285_l0 = true := checkDesubChildren_cons_of d296_ok d285_l1_ok
private def d285 : DesubTree := BP 0 d285_l0
private theorem d285_ok : checkDesubTree certSigmaS1Tbl h284_st A0 d285 = true := checkDesubTree_branchP_of rfl d285_l0_ok
private def h284 : HereWit := HD d285
private theorem h284_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F] h284 = true := checkHereWit_deadDesub_of (st' := h284_st) rfl d285_ok
private def h298 : HereWit := (DF 2)
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F] h298 = true := rfl
private def t299 : ShortTree := PF
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,F] t299 = true := rfl
private def h301_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d302_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 6 d302_tl = true := rfl
private def d303 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 5) d303 = true := rfl
private def d302_l5 : List DesubTree := d303 :: d302_tl
private theorem d302_l5_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 5 d302_l5 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d304 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 4) d304 = true := rfl
private def d302_l4 : List DesubTree := d304 :: d302_l5
private theorem d302_l4_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 4 d302_l4 = true := checkDesubChildren_cons_of d304_ok d302_l5_ok
private def d305 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 3) d305 = true := rfl
private def d302_l3 : List DesubTree := d305 :: d302_l4
private theorem d302_l3_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 3 d302_l3 = true := checkDesubChildren_cons_of d305_ok d302_l4_ok
private def d306_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d306_tl_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 5 d306_tl = true := rfl
private def d307 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 2).setS 1 4) d307 = true := rfl
private def d306_l4 : List DesubTree := d307 :: d306_tl
private theorem d306_l4_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 4 d306_l4 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d308 : DesubTree := (DG 0 0)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 2).setS 1 3) d308 = true := rfl
private def d306_l3 : List DesubTree := d308 :: d306_l4
private theorem d306_l3_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 3 d306_l3 = true := checkDesubChildren_cons_of d308_ok d306_l4_ok
private def d309 : DesubTree := (DG 0 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 2).setS 1 2) d309 = true := rfl
private def d306_l2 : List DesubTree := d309 :: d306_l3
private theorem d306_l2_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 2 d306_l2 = true := checkDesubChildren_cons_of d309_ok d306_l3_ok
private def d310 : DesubTree := (DG 0 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 2).setS 1 1) d310 = true := rfl
private def d306_l1 : List DesubTree := d310 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 1 d306_l1 = true := checkDesubChildren_cons_of d310_ok d306_l2_ok
private def d311 : DesubTree := (DG 0 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 2).setS 1 0) d311 = true := rfl
private def d306_l0 : List DesubTree := d311 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 2) 1 T 0 d306_l0 = true := checkDesubChildren_cons_of d311_ok d306_l1_ok
private def d306 : DesubTree := BS 1 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 2) d306 = true := checkDesubTree_branchS_of rfl d306_l0_ok
private def d302_l2 : List DesubTree := d306 :: d302_l3
private theorem d302_l2_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 2 d302_l2 = true := checkDesubChildren_cons_of d306_ok d302_l3_ok
private def d312 : DesubTree := (DR 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 1) d312 = true := rfl
private def d302_l1 : List DesubTree := d312 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 1 d302_l1 = true := checkDesubChildren_cons_of d312_ok d302_l2_ok
private def d313 : DesubTree := (DR 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 0) d313 = true := rfl
private def d302_l0 : List DesubTree := d313 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 0 d302_l0 = true := checkDesubChildren_cons_of d313_ok d302_l1_ok
private def d302 : DesubTree := BP 0 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h301_st A0 d302 = true := checkDesubTree_branchP_of rfl d302_l0_ok
private def h301 : HereWit := HD d302
private theorem h301_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T] h301 = true := checkHereWit_deadDesub_of (st' := h301_st) rfl d302_ok
private def h315_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d316_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d316_tl_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 6 d316_tl = true := rfl
private def d317 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 5) d317 = true := rfl
private def d316_l5 : List DesubTree := d317 :: d316_tl
private theorem d316_l5_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 5 d316_l5 = true := checkDesubChildren_cons_of d317_ok d316_tl_ok
private def d318 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 4) d318 = true := rfl
private def d316_l4 : List DesubTree := d318 :: d316_l5
private theorem d316_l4_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 4 d316_l4 = true := checkDesubChildren_cons_of d318_ok d316_l5_ok
private def d319 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 3) d319 = true := rfl
private def d316_l3 : List DesubTree := d319 :: d316_l4
private theorem d316_l3_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 3 d316_l3 = true := checkDesubChildren_cons_of d319_ok d316_l4_ok
private def d320_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d320_tl_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 5 d320_tl = true := rfl
private def d321 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h315_st ((A0.setP 0 2).setS 1 4) d321 = true := rfl
private def d320_l4 : List DesubTree := d321 :: d320_tl
private theorem d320_l4_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 4 d320_l4 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d322 : DesubTree := (DG 0 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h315_st ((A0.setP 0 2).setS 1 3) d322 = true := rfl
private def d320_l3 : List DesubTree := d322 :: d320_l4
private theorem d320_l3_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 3 d320_l3 = true := checkDesubChildren_cons_of d322_ok d320_l4_ok
private def d323 : DesubTree := (DG 0 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl h315_st ((A0.setP 0 2).setS 1 2) d323 = true := rfl
private def d320_l2 : List DesubTree := d323 :: d320_l3
private theorem d320_l2_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 2 d320_l2 = true := checkDesubChildren_cons_of d323_ok d320_l3_ok
private def d324 : DesubTree := (DG 0 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl h315_st ((A0.setP 0 2).setS 1 1) d324 = true := rfl
private def d320_l1 : List DesubTree := d324 :: d320_l2
private theorem d320_l1_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 1 d320_l1 = true := checkDesubChildren_cons_of d324_ok d320_l2_ok
private def d325 : DesubTree := (DG 0 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl h315_st ((A0.setP 0 2).setS 1 0) d325 = true := rfl
private def d320_l0 : List DesubTree := d325 :: d320_l1
private theorem d320_l0_ok : checkDesubChildren certSigmaS1Tbl h315_st (A0.setP 0 2) 1 T 0 d320_l0 = true := checkDesubChildren_cons_of d325_ok d320_l1_ok
private def d320 : DesubTree := BS 1 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 2) d320 = true := checkDesubTree_branchS_of rfl d320_l0_ok
private def d316_l2 : List DesubTree := d320 :: d316_l3
private theorem d316_l2_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 2 d316_l2 = true := checkDesubChildren_cons_of d320_ok d316_l3_ok
private def d326 : DesubTree := (DR 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 1) d326 = true := rfl
private def d316_l1 : List DesubTree := d326 :: d316_l2
private theorem d316_l1_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 1 d316_l1 = true := checkDesubChildren_cons_of d326_ok d316_l2_ok
private def d327 : DesubTree := (DR 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl h315_st (A0.setP 0 0) d327 = true := rfl
private def d316_l0 : List DesubTree := d327 :: d316_l1
private theorem d316_l0_ok : checkDesubChildren certSigmaS1Tbl h315_st A0 0 F 0 d316_l0 = true := checkDesubChildren_cons_of d327_ok d316_l1_ok
private def d316 : DesubTree := BP 0 d316_l0
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h315_st A0 d316 = true := checkDesubTree_branchP_of rfl d316_l0_ok
private def h315 : HereWit := HD d316
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T,F] h315 = true := checkHereWit_deadDesub_of (st' := h315_st) rfl d316_ok
private def h329 : HereWit := (DF 2)
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T,F,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,F] t330 = true := rfl
private def h332_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [T])] 7)
private def d333_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d333_tl_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 6 d333_tl = true := rfl
private def d334 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d334_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 5) d334 = true := rfl
private def d333_l5 : List DesubTree := d334 :: d333_tl
private theorem d333_l5_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 5 d333_l5 = true := checkDesubChildren_cons_of d334_ok d333_tl_ok
private def d335 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 4) d335 = true := rfl
private def d333_l4 : List DesubTree := d335 :: d333_l5
private theorem d333_l4_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 4 d333_l4 = true := checkDesubChildren_cons_of d335_ok d333_l5_ok
private def d336 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 3) d336 = true := rfl
private def d333_l3 : List DesubTree := d336 :: d333_l4
private theorem d333_l3_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 3 d333_l3 = true := checkDesubChildren_cons_of d336_ok d333_l4_ok
private def d337_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 5 d337_tl = true := rfl
private def d338 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h332_st ((A0.setP 0 2).setS 1 4) d338 = true := rfl
private def d337_l4 : List DesubTree := d338 :: d337_tl
private theorem d337_l4_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 4 d337_l4 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DG 0 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h332_st ((A0.setP 0 2).setS 1 3) d339 = true := rfl
private def d337_l3 : List DesubTree := d339 :: d337_l4
private theorem d337_l3_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 3 d337_l3 = true := checkDesubChildren_cons_of d339_ok d337_l4_ok
private def d340 : DesubTree := (DG 0 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h332_st ((A0.setP 0 2).setS 1 2) d340 = true := rfl
private def d337_l2 : List DesubTree := d340 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 2 d337_l2 = true := checkDesubChildren_cons_of d340_ok d337_l3_ok
private def d341 : DesubTree := (DG 0 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h332_st ((A0.setP 0 2).setS 1 1) d341 = true := rfl
private def d337_l1 : List DesubTree := d341 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 1 d337_l1 = true := checkDesubChildren_cons_of d341_ok d337_l2_ok
private def d342 : DesubTree := (DG 0 0)
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h332_st ((A0.setP 0 2).setS 1 0) d342 = true := rfl
private def d337_l0 : List DesubTree := d342 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS1Tbl h332_st (A0.setP 0 2) 1 T 0 d337_l0 = true := checkDesubChildren_cons_of d342_ok d337_l1_ok
private def d337 : DesubTree := BS 1 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 2) d337 = true := checkDesubTree_branchS_of rfl d337_l0_ok
private def d333_l2 : List DesubTree := d337 :: d333_l3
private theorem d333_l2_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 2 d333_l2 = true := checkDesubChildren_cons_of d337_ok d333_l3_ok
private def d343 : DesubTree := (DR 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 1) d343 = true := rfl
private def d333_l1 : List DesubTree := d343 :: d333_l2
private theorem d333_l1_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 1 d333_l1 = true := checkDesubChildren_cons_of d343_ok d333_l2_ok
private def d344 : DesubTree := (DR 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h332_st (A0.setP 0 0) d344 = true := rfl
private def d333_l0 : List DesubTree := d344 :: d333_l1
private theorem d333_l0_ok : checkDesubChildren certSigmaS1Tbl h332_st A0 0 F 0 d333_l0 = true := checkDesubChildren_cons_of d344_ok d333_l1_ok
private def d333 : DesubTree := BP 0 d333_l0
private theorem d333_ok : checkDesubTree certSigmaS1Tbl h332_st A0 d333 = true := checkDesubTree_branchP_of rfl d333_l0_ok
private def h332 : HereWit := HD d333
private theorem h332_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T,F,F,T] h332 = true := checkHereWit_deadDesub_of (st' := h332_st) rfl d333_ok
private def t345 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,T,F] t345 = true := rfl
private def h347_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T])] 7)
private def d348_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d348_tl_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 6 d348_tl = true := rfl
private def d349 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d349_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 5) d349 = true := rfl
private def d348_l5 : List DesubTree := d349 :: d348_tl
private theorem d348_l5_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 5 d348_l5 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d350_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 4) d350 = true := rfl
private def d348_l4 : List DesubTree := d350 :: d348_l5
private theorem d348_l4_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 4 d348_l4 = true := checkDesubChildren_cons_of d350_ok d348_l5_ok
private def d351 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 3) d351 = true := rfl
private def d348_l3 : List DesubTree := d351 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 3 d348_l3 = true := checkDesubChildren_cons_of d351_ok d348_l4_ok
private def d352_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d352_tl_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 5 d352_tl = true := rfl
private def d353 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d353_ok : checkDesubTree certSigmaS1Tbl h347_st ((A0.setP 0 2).setS 1 4) d353 = true := rfl
private def d352_l4 : List DesubTree := d353 :: d352_tl
private theorem d352_l4_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 4 d352_l4 = true := checkDesubChildren_cons_of d353_ok d352_tl_ok
private def d354 : DesubTree := (DG 0 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl h347_st ((A0.setP 0 2).setS 1 3) d354 = true := rfl
private def d352_l3 : List DesubTree := d354 :: d352_l4
private theorem d352_l3_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 3 d352_l3 = true := checkDesubChildren_cons_of d354_ok d352_l4_ok
private def d355 : DesubTree := (DG 0 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl h347_st ((A0.setP 0 2).setS 1 2) d355 = true := rfl
private def d352_l2 : List DesubTree := d355 :: d352_l3
private theorem d352_l2_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 2 d352_l2 = true := checkDesubChildren_cons_of d355_ok d352_l3_ok
private def d356 : DesubTree := (DG 0 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl h347_st ((A0.setP 0 2).setS 1 1) d356 = true := rfl
private def d352_l1 : List DesubTree := d356 :: d352_l2
private theorem d352_l1_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 1 d352_l1 = true := checkDesubChildren_cons_of d356_ok d352_l2_ok
private def d357 : DesubTree := (DG 0 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl h347_st ((A0.setP 0 2).setS 1 0) d357 = true := rfl
private def d352_l0 : List DesubTree := d357 :: d352_l1
private theorem d352_l0_ok : checkDesubChildren certSigmaS1Tbl h347_st (A0.setP 0 2) 1 T 0 d352_l0 = true := checkDesubChildren_cons_of d357_ok d352_l1_ok
private def d352 : DesubTree := BS 1 d352_l0
private theorem d352_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 2) d352 = true := checkDesubTree_branchS_of rfl d352_l0_ok
private def d348_l2 : List DesubTree := d352 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 2 d348_l2 = true := checkDesubChildren_cons_of d352_ok d348_l3_ok
private def d358 : DesubTree := (DR 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 1) d358 = true := rfl
private def d348_l1 : List DesubTree := d358 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 1 d348_l1 = true := checkDesubChildren_cons_of d358_ok d348_l2_ok
private def d359 : DesubTree := (DR 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setP 0 0) d359 = true := rfl
private def d348_l0 : List DesubTree := d359 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 F 0 d348_l0 = true := checkDesubChildren_cons_of d359_ok d348_l1_ok
private def d348 : DesubTree := BP 0 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS1Tbl h347_st A0 d348 = true := checkDesubTree_branchP_of rfl d348_l0_ok
private def h347 : HereWit := HD d348
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T,F,F,T,T] h347 = true := checkHereWit_deadDesub_of (st' := h347_st) rfl d348_ok
private def h361_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [T])] 7)
private def d362_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d362_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 6 d362_tl = true := rfl
private def d363 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 5) d363 = true := rfl
private def d362_l5 : List DesubTree := d363 :: d362_tl
private theorem d362_l5_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 5 d362_l5 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d364 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 4) d364 = true := rfl
private def d362_l4 : List DesubTree := d364 :: d362_l5
private theorem d362_l4_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 4 d362_l4 = true := checkDesubChildren_cons_of d364_ok d362_l5_ok
private def d365 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 3) d365 = true := rfl
private def d362_l3 : List DesubTree := d365 :: d362_l4
private theorem d362_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 3 d362_l3 = true := checkDesubChildren_cons_of d365_ok d362_l4_ok
private def d366_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d366_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 5 d366_tl = true := rfl
private def d367 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 2).setS 1 4) d367 = true := rfl
private def d366_l4 : List DesubTree := d367 :: d366_tl
private theorem d366_l4_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 4 d366_l4 = true := checkDesubChildren_cons_of d367_ok d366_tl_ok
private def d368 : DesubTree := (DG 0 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 2).setS 1 3) d368 = true := rfl
private def d366_l3 : List DesubTree := d368 :: d366_l4
private theorem d366_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 3 d366_l3 = true := checkDesubChildren_cons_of d368_ok d366_l4_ok
private def d369 : DesubTree := (DG 0 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 2).setS 1 2) d369 = true := rfl
private def d366_l2 : List DesubTree := d369 :: d366_l3
private theorem d366_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 2 d366_l2 = true := checkDesubChildren_cons_of d369_ok d366_l3_ok
private def d370 : DesubTree := (DG 0 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 2).setS 1 1) d370 = true := rfl
private def d366_l1 : List DesubTree := d370 :: d366_l2
private theorem d366_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 1 d366_l1 = true := checkDesubChildren_cons_of d370_ok d366_l2_ok
private def d371 : DesubTree := (DG 0 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 2).setS 1 0) d371 = true := rfl
private def d366_l0 : List DesubTree := d371 :: d366_l1
private theorem d366_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 2) 1 T 0 d366_l0 = true := checkDesubChildren_cons_of d371_ok d366_l1_ok
private def d366 : DesubTree := BS 1 d366_l0
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 2) d366 = true := checkDesubTree_branchS_of rfl d366_l0_ok
private def d362_l2 : List DesubTree := d366 :: d362_l3
private theorem d362_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 2 d362_l2 = true := checkDesubChildren_cons_of d366_ok d362_l3_ok
private def d372 : DesubTree := (DR 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 1) d372 = true := rfl
private def d362_l1 : List DesubTree := d372 :: d362_l2
private theorem d362_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 1 d362_l1 = true := checkDesubChildren_cons_of d372_ok d362_l2_ok
private def d373 : DesubTree := (DR 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 0) d373 = true := rfl
private def d362_l0 : List DesubTree := d373 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 0 d362_l0 = true := checkDesubChildren_cons_of d373_ok d362_l1_ok
private def d362 : DesubTree := BP 0 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h361_st A0 d362 = true := checkDesubTree_branchP_of rfl d362_l0_ok
private def h361 : HereWit := HD d362
private theorem h361_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,F,T,T,F,F,T,F,F,T,T,F] h361 = true := checkHereWit_deadDesub_of (st' := h361_st) rfl d362_ok
private def t360 : ShortTree := SL h361
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t360 = true := checkShortTree_leaf_of rfl h361_ok
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t374 = true := rfl
private def t346 : ShortTree := SN (some h347) t360 t374
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,T,T] t346 = true := checkShortTree_node_of h347_ok t360_ok t374_ok
private def t331 : ShortTree := SN (some h332) t345 t346
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F,T] t331 = true := checkShortTree_node_of h332_ok t345_ok t346_ok
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F,T] t375 = true := rfl
private def t314 : ShortTree := SN (some h315) t328 t375
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,F] t314 = true := checkShortTree_node_of h315_ok t328_ok t375_ok
private def t376 : ShortTree := PF
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T,T] t376 = true := rfl
private def t300 : ShortTree := SN (some h301) t314 t376
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F,T] t300 = true := checkShortTree_node_of h301_ok t314_ok t376_ok
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,F] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F,T] t377 = true := rfl
private def t283 : ShortTree := SN (some h284) t297 t377
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,F] t283 = true := checkShortTree_node_of h284_ok t297_ok t377_ok
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T,T] t378 = true := rfl
private def t269 : ShortTree := SN (some h270) t283 t378
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T,T] t269 = true := checkShortTree_node_of h270_ok t283_ok t378_ok
private def t6 : ShortTree := SN (some h7) t20 t269
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t20_ok t269_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h380 : HereWit := (DF 2)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T] h380 = true := rfl
private def t381 : ShortTree := (PL 2 1)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,F] t381 = true := rfl
private def h383_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T])] 7)
private def d384_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d384_tl_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 6 d384_tl = true := rfl
private def d385 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d385_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 5) d385 = true := rfl
private def d384_l5 : List DesubTree := d385 :: d384_tl
private theorem d384_l5_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 5 d384_l5 = true := checkDesubChildren_cons_of d385_ok d384_tl_ok
private def d386 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d386_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 4) d386 = true := rfl
private def d384_l4 : List DesubTree := d386 :: d384_l5
private theorem d384_l4_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 4 d384_l4 = true := checkDesubChildren_cons_of d386_ok d384_l5_ok
private def d387 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 3) d387 = true := rfl
private def d384_l3 : List DesubTree := d387 :: d384_l4
private theorem d384_l3_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 3 d384_l3 = true := checkDesubChildren_cons_of d387_ok d384_l4_ok
private def d388_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d388_tl_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 5 d388_tl = true := rfl
private def d389 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h383_st ((A0.setP 0 2).setS 1 4) d389 = true := rfl
private def d388_l4 : List DesubTree := d389 :: d388_tl
private theorem d388_l4_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 4 d388_l4 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DG 0 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h383_st ((A0.setP 0 2).setS 1 3) d390 = true := rfl
private def d388_l3 : List DesubTree := d390 :: d388_l4
private theorem d388_l3_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 3 d388_l3 = true := checkDesubChildren_cons_of d390_ok d388_l4_ok
private def d391 : DesubTree := (DG 0 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h383_st ((A0.setP 0 2).setS 1 2) d391 = true := rfl
private def d388_l2 : List DesubTree := d391 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 2 d388_l2 = true := checkDesubChildren_cons_of d391_ok d388_l3_ok
private def d392 : DesubTree := (DG 0 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h383_st ((A0.setP 0 2).setS 1 1) d392 = true := rfl
private def d388_l1 : List DesubTree := d392 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 1 d388_l1 = true := checkDesubChildren_cons_of d392_ok d388_l2_ok
private def d393 : DesubTree := (DG 0 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h383_st ((A0.setP 0 2).setS 1 0) d393 = true := rfl
private def d388_l0 : List DesubTree := d393 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS1Tbl h383_st (A0.setP 0 2) 1 T 0 d388_l0 = true := checkDesubChildren_cons_of d393_ok d388_l1_ok
private def d388 : DesubTree := BS 1 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 2) d388 = true := checkDesubTree_branchS_of rfl d388_l0_ok
private def d384_l2 : List DesubTree := d388 :: d384_l3
private theorem d384_l2_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 2 d384_l2 = true := checkDesubChildren_cons_of d388_ok d384_l3_ok
private def d394 : DesubTree := (DR 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 1) d394 = true := rfl
private def d384_l1 : List DesubTree := d394 :: d384_l2
private theorem d384_l1_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 1 d384_l1 = true := checkDesubChildren_cons_of d394_ok d384_l2_ok
private def d395 : DesubTree := (DR 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h383_st (A0.setP 0 0) d395 = true := rfl
private def d384_l0 : List DesubTree := d395 :: d384_l1
private theorem d384_l0_ok : checkDesubChildren certSigmaS1Tbl h383_st A0 0 F 0 d384_l0 = true := checkDesubChildren_cons_of d395_ok d384_l1_ok
private def d384 : DesubTree := BP 0 d384_l0
private theorem d384_ok : checkDesubTree certSigmaS1Tbl h383_st A0 d384 = true := checkDesubTree_branchP_of rfl d384_l0_ok
private def h383 : HereWit := HD d384
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T] h383 = true := checkHereWit_deadDesub_of (st' := h383_st) rfl d384_ok
private def h397_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 7)
private def d398_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d398_tl_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 6 d398_tl = true := rfl
private def d399 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 5) d399 = true := rfl
private def d398_l5 : List DesubTree := d399 :: d398_tl
private theorem d398_l5_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 5 d398_l5 = true := checkDesubChildren_cons_of d399_ok d398_tl_ok
private def d400 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d400_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 4) d400 = true := rfl
private def d398_l4 : List DesubTree := d400 :: d398_l5
private theorem d398_l4_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 4 d398_l4 = true := checkDesubChildren_cons_of d400_ok d398_l5_ok
private def d401 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d401_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 3) d401 = true := rfl
private def d398_l3 : List DesubTree := d401 :: d398_l4
private theorem d398_l3_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 3 d398_l3 = true := checkDesubChildren_cons_of d401_ok d398_l4_ok
private def d402_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 5 d402_tl = true := rfl
private def d403 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d403_ok : checkDesubTree certSigmaS1Tbl h397_st ((A0.setP 0 2).setS 1 4) d403 = true := rfl
private def d402_l4 : List DesubTree := d403 :: d402_tl
private theorem d402_l4_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 4 d402_l4 = true := checkDesubChildren_cons_of d403_ok d402_tl_ok
private def d404 : DesubTree := (DG 0 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl h397_st ((A0.setP 0 2).setS 1 3) d404 = true := rfl
private def d402_l3 : List DesubTree := d404 :: d402_l4
private theorem d402_l3_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 3 d402_l3 = true := checkDesubChildren_cons_of d404_ok d402_l4_ok
private def d405 : DesubTree := (DG 0 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl h397_st ((A0.setP 0 2).setS 1 2) d405 = true := rfl
private def d402_l2 : List DesubTree := d405 :: d402_l3
private theorem d402_l2_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 2 d402_l2 = true := checkDesubChildren_cons_of d405_ok d402_l3_ok
private def d406 : DesubTree := (DG 0 0)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl h397_st ((A0.setP 0 2).setS 1 1) d406 = true := rfl
private def d402_l1 : List DesubTree := d406 :: d402_l2
private theorem d402_l1_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 1 d402_l1 = true := checkDesubChildren_cons_of d406_ok d402_l2_ok
private def d407 : DesubTree := (DG 0 0)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl h397_st ((A0.setP 0 2).setS 1 0) d407 = true := rfl
private def d402_l0 : List DesubTree := d407 :: d402_l1
private theorem d402_l0_ok : checkDesubChildren certSigmaS1Tbl h397_st (A0.setP 0 2) 1 T 0 d402_l0 = true := checkDesubChildren_cons_of d407_ok d402_l1_ok
private def d402 : DesubTree := BS 1 d402_l0
private theorem d402_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 2) d402 = true := checkDesubTree_branchS_of rfl d402_l0_ok
private def d398_l2 : List DesubTree := d402 :: d398_l3
private theorem d398_l2_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 2 d398_l2 = true := checkDesubChildren_cons_of d402_ok d398_l3_ok
private def d408 : DesubTree := (DR 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 1) d408 = true := rfl
private def d398_l1 : List DesubTree := d408 :: d398_l2
private theorem d398_l1_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 1 d398_l1 = true := checkDesubChildren_cons_of d408_ok d398_l2_ok
private def d409 : DesubTree := (DR 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h397_st (A0.setP 0 0) d409 = true := rfl
private def d398_l0 : List DesubTree := d409 :: d398_l1
private theorem d398_l0_ok : checkDesubChildren certSigmaS1Tbl h397_st A0 0 F 0 d398_l0 = true := checkDesubChildren_cons_of d409_ok d398_l1_ok
private def d398 : DesubTree := BP 0 d398_l0
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h397_st A0 d398 = true := checkDesubTree_branchP_of rfl d398_l0_ok
private def h397 : HereWit := HD d398
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F] h397 = true := checkHereWit_deadDesub_of (st' := h397_st) rfl d398_ok
private def h411 : HereWit := (DF 2)
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,F] t412 = true := rfl
private def h414_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [T])] 7)
private def d415_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d415_tl_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 6 d415_tl = true := rfl
private def d416 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 5) d416 = true := rfl
private def d415_l5 : List DesubTree := d416 :: d415_tl
private theorem d415_l5_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 5 d415_l5 = true := checkDesubChildren_cons_of d416_ok d415_tl_ok
private def d417 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 4) d417 = true := rfl
private def d415_l4 : List DesubTree := d417 :: d415_l5
private theorem d415_l4_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 4 d415_l4 = true := checkDesubChildren_cons_of d417_ok d415_l5_ok
private def d418 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 3) d418 = true := rfl
private def d415_l3 : List DesubTree := d418 :: d415_l4
private theorem d415_l3_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 3 d415_l3 = true := checkDesubChildren_cons_of d418_ok d415_l4_ok
private def d419_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 5 d419_tl = true := rfl
private def d420 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h414_st ((A0.setP 0 2).setS 1 4) d420 = true := rfl
private def d419_l4 : List DesubTree := d420 :: d419_tl
private theorem d419_l4_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 4 d419_l4 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d421 : DesubTree := (DG 0 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl h414_st ((A0.setP 0 2).setS 1 3) d421 = true := rfl
private def d419_l3 : List DesubTree := d421 :: d419_l4
private theorem d419_l3_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 3 d419_l3 = true := checkDesubChildren_cons_of d421_ok d419_l4_ok
private def d422 : DesubTree := (DG 0 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl h414_st ((A0.setP 0 2).setS 1 2) d422 = true := rfl
private def d419_l2 : List DesubTree := d422 :: d419_l3
private theorem d419_l2_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 2 d419_l2 = true := checkDesubChildren_cons_of d422_ok d419_l3_ok
private def d423 : DesubTree := (DG 0 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl h414_st ((A0.setP 0 2).setS 1 1) d423 = true := rfl
private def d419_l1 : List DesubTree := d423 :: d419_l2
private theorem d419_l1_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 1 d419_l1 = true := checkDesubChildren_cons_of d423_ok d419_l2_ok
private def d424 : DesubTree := (DG 0 0)
private theorem d424_ok : checkDesubTree certSigmaS1Tbl h414_st ((A0.setP 0 2).setS 1 0) d424 = true := rfl
private def d419_l0 : List DesubTree := d424 :: d419_l1
private theorem d419_l0_ok : checkDesubChildren certSigmaS1Tbl h414_st (A0.setP 0 2) 1 T 0 d419_l0 = true := checkDesubChildren_cons_of d424_ok d419_l1_ok
private def d419 : DesubTree := BS 1 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 2) d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private def d415_l2 : List DesubTree := d419 :: d415_l3
private theorem d415_l2_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 2 d415_l2 = true := checkDesubChildren_cons_of d419_ok d415_l3_ok
private def d425 : DesubTree := (DR 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 1) d425 = true := rfl
private def d415_l1 : List DesubTree := d425 :: d415_l2
private theorem d415_l1_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 1 d415_l1 = true := checkDesubChildren_cons_of d425_ok d415_l2_ok
private def d426 : DesubTree := (DR 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl h414_st (A0.setP 0 0) d426 = true := rfl
private def d415_l0 : List DesubTree := d426 :: d415_l1
private theorem d415_l0_ok : checkDesubChildren certSigmaS1Tbl h414_st A0 0 F 0 d415_l0 = true := checkDesubChildren_cons_of d426_ok d415_l1_ok
private def d415 : DesubTree := BP 0 d415_l0
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h414_st A0 d415 = true := checkDesubTree_branchP_of rfl d415_l0_ok
private def h414 : HereWit := HD d415
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T] h414 = true := checkHereWit_deadDesub_of (st' := h414_st) rfl d415_ok
private def h428 : HereWit := (DF 2)
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,F] h428 = true := rfl
private def t429 : ShortTree := (PL 2 1)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,F] t429 = true := rfl
private def h431 : HereWit := (DF 2)
private theorem h431_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,F,T] h431 = true := rfl
private def t432 : ShortTree := PF
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,F] t432 = true := rfl
private def h434_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d435_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d435_tl_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 6 d435_tl = true := rfl
private def d436 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 5) d436 = true := rfl
private def d435_l5 : List DesubTree := d436 :: d435_tl
private theorem d435_l5_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 5 d435_l5 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d437 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d437_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 4) d437 = true := rfl
private def d435_l4 : List DesubTree := d437 :: d435_l5
private theorem d435_l4_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 4 d435_l4 = true := checkDesubChildren_cons_of d437_ok d435_l5_ok
private def d438 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d438_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 3) d438 = true := rfl
private def d435_l3 : List DesubTree := d438 :: d435_l4
private theorem d435_l3_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 3 d435_l3 = true := checkDesubChildren_cons_of d438_ok d435_l4_ok
private def d439_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d439_tl_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 5 d439_tl = true := rfl
private def d440 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d440_ok : checkDesubTree certSigmaS1Tbl h434_st ((A0.setP 0 2).setS 1 4) d440 = true := rfl
private def d439_l4 : List DesubTree := d440 :: d439_tl
private theorem d439_l4_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 4 d439_l4 = true := checkDesubChildren_cons_of d440_ok d439_tl_ok
private def d441 : DesubTree := (DG 0 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl h434_st ((A0.setP 0 2).setS 1 3) d441 = true := rfl
private def d439_l3 : List DesubTree := d441 :: d439_l4
private theorem d439_l3_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 3 d439_l3 = true := checkDesubChildren_cons_of d441_ok d439_l4_ok
private def d442 : DesubTree := (DG 0 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl h434_st ((A0.setP 0 2).setS 1 2) d442 = true := rfl
private def d439_l2 : List DesubTree := d442 :: d439_l3
private theorem d439_l2_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 2 d439_l2 = true := checkDesubChildren_cons_of d442_ok d439_l3_ok
private def d443 : DesubTree := (DG 0 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl h434_st ((A0.setP 0 2).setS 1 1) d443 = true := rfl
private def d439_l1 : List DesubTree := d443 :: d439_l2
private theorem d439_l1_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 1 d439_l1 = true := checkDesubChildren_cons_of d443_ok d439_l2_ok
private def d444 : DesubTree := (DG 0 0)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl h434_st ((A0.setP 0 2).setS 1 0) d444 = true := rfl
private def d439_l0 : List DesubTree := d444 :: d439_l1
private theorem d439_l0_ok : checkDesubChildren certSigmaS1Tbl h434_st (A0.setP 0 2) 1 T 0 d439_l0 = true := checkDesubChildren_cons_of d444_ok d439_l1_ok
private def d439 : DesubTree := BS 1 d439_l0
private theorem d439_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 2) d439 = true := checkDesubTree_branchS_of rfl d439_l0_ok
private def d435_l2 : List DesubTree := d439 :: d435_l3
private theorem d435_l2_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 2 d435_l2 = true := checkDesubChildren_cons_of d439_ok d435_l3_ok
private def d445 : DesubTree := (DR 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 1) d445 = true := rfl
private def d435_l1 : List DesubTree := d445 :: d435_l2
private theorem d435_l1_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 1 d435_l1 = true := checkDesubChildren_cons_of d445_ok d435_l2_ok
private def d446 : DesubTree := (DR 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h434_st (A0.setP 0 0) d446 = true := rfl
private def d435_l0 : List DesubTree := d446 :: d435_l1
private theorem d435_l0_ok : checkDesubChildren certSigmaS1Tbl h434_st A0 0 F 0 d435_l0 = true := checkDesubChildren_cons_of d446_ok d435_l1_ok
private def d435 : DesubTree := BP 0 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h434_st A0 d435 = true := checkDesubTree_branchP_of rfl d435_l0_ok
private def h434 : HereWit := HD d435
private theorem h434_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,F,T,T] h434 = true := checkHereWit_deadDesub_of (st' := h434_st) rfl d435_ok
private def h448_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d449_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d449_tl_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 6 d449_tl = true := rfl
private def d450 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 5) d450 = true := rfl
private def d449_l5 : List DesubTree := d450 :: d449_tl
private theorem d449_l5_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 5 d449_l5 = true := checkDesubChildren_cons_of d450_ok d449_tl_ok
private def d451 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 4) d451 = true := rfl
private def d449_l4 : List DesubTree := d451 :: d449_l5
private theorem d449_l4_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 4 d449_l4 = true := checkDesubChildren_cons_of d451_ok d449_l5_ok
private def d452 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d452_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 3) d452 = true := rfl
private def d449_l3 : List DesubTree := d452 :: d449_l4
private theorem d449_l3_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 3 d449_l3 = true := checkDesubChildren_cons_of d452_ok d449_l4_ok
private def d453_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 5 d453_tl = true := rfl
private def d454 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h448_st ((A0.setP 0 2).setS 1 4) d454 = true := rfl
private def d453_l4 : List DesubTree := d454 :: d453_tl
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 4 d453_l4 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DG 0 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h448_st ((A0.setP 0 2).setS 1 3) d455 = true := rfl
private def d453_l3 : List DesubTree := d455 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 3 d453_l3 = true := checkDesubChildren_cons_of d455_ok d453_l4_ok
private def d456 : DesubTree := (DG 0 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h448_st ((A0.setP 0 2).setS 1 2) d456 = true := rfl
private def d453_l2 : List DesubTree := d456 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 2 d453_l2 = true := checkDesubChildren_cons_of d456_ok d453_l3_ok
private def d457 : DesubTree := (DG 0 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h448_st ((A0.setP 0 2).setS 1 1) d457 = true := rfl
private def d453_l1 : List DesubTree := d457 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 1 d453_l1 = true := checkDesubChildren_cons_of d457_ok d453_l2_ok
private def d458 : DesubTree := (DG 0 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h448_st ((A0.setP 0 2).setS 1 0) d458 = true := rfl
private def d453_l0 : List DesubTree := d458 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl h448_st (A0.setP 0 2) 1 T 0 d453_l0 = true := checkDesubChildren_cons_of d458_ok d453_l1_ok
private def d453 : DesubTree := BS 1 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 2) d453 = true := checkDesubTree_branchS_of rfl d453_l0_ok
private def d449_l2 : List DesubTree := d453 :: d449_l3
private theorem d449_l2_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 2 d449_l2 = true := checkDesubChildren_cons_of d453_ok d449_l3_ok
private def d459 : DesubTree := (DR 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 1) d459 = true := rfl
private def d449_l1 : List DesubTree := d459 :: d449_l2
private theorem d449_l1_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 1 d449_l1 = true := checkDesubChildren_cons_of d459_ok d449_l2_ok
private def d460 : DesubTree := (DR 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h448_st (A0.setP 0 0) d460 = true := rfl
private def d449_l0 : List DesubTree := d460 :: d449_l1
private theorem d449_l0_ok : checkDesubChildren certSigmaS1Tbl h448_st A0 0 F 0 d449_l0 = true := checkDesubChildren_cons_of d460_ok d449_l1_ok
private def d449 : DesubTree := BP 0 d449_l0
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h448_st A0 d449 = true := checkDesubTree_branchP_of rfl d449_l0_ok
private def h448 : HereWit := HD d449
private theorem h448_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,F,T,T,F] h448 = true := checkHereWit_deadDesub_of (st' := h448_st) rfl d449_ok
private def t461 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,T,F,F] t461 = true := rfl
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,T,F,T] t462 = true := rfl
private def t447 : ShortTree := SN (some h448) t461 t462
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,T,F] t447 = true := checkShortTree_node_of h448_ok t461_ok t462_ok
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,T,T] t463 = true := rfl
private def t433 : ShortTree := SN (some h434) t447 t463
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T,T] t433 = true := checkShortTree_node_of h434_ok t447_ok t463_ok
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def h465_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F]] [] [T])] 7)
private def d466_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d466_tl_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 6 d466_tl = true := rfl
private def d467 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d467_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 5) d467 = true := rfl
private def d466_l5 : List DesubTree := d467 :: d466_tl
private theorem d466_l5_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 5 d466_l5 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d468 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 4) d468 = true := rfl
private def d466_l4 : List DesubTree := d468 :: d466_l5
private theorem d466_l4_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 4 d466_l4 = true := checkDesubChildren_cons_of d468_ok d466_l5_ok
private def d469 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 3) d469 = true := rfl
private def d466_l3 : List DesubTree := d469 :: d466_l4
private theorem d466_l3_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 3 d466_l3 = true := checkDesubChildren_cons_of d469_ok d466_l4_ok
private def d470_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 5 d470_tl = true := rfl
private def d471 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h465_st ((A0.setP 0 2).setS 1 4) d471 = true := rfl
private def d470_l4 : List DesubTree := d471 :: d470_tl
private theorem d470_l4_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 4 d470_l4 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d472 : DesubTree := (DG 0 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h465_st ((A0.setP 0 2).setS 1 3) d472 = true := rfl
private def d470_l3 : List DesubTree := d472 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 3 d470_l3 = true := checkDesubChildren_cons_of d472_ok d470_l4_ok
private def d473 : DesubTree := (DG 0 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h465_st ((A0.setP 0 2).setS 1 2) d473 = true := rfl
private def d470_l2 : List DesubTree := d473 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 2 d470_l2 = true := checkDesubChildren_cons_of d473_ok d470_l3_ok
private def d474 : DesubTree := (DG 0 0)
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h465_st ((A0.setP 0 2).setS 1 1) d474 = true := rfl
private def d470_l1 : List DesubTree := d474 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 1 d470_l1 = true := checkDesubChildren_cons_of d474_ok d470_l2_ok
private def d475 : DesubTree := (DG 0 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h465_st ((A0.setP 0 2).setS 1 0) d475 = true := rfl
private def d470_l0 : List DesubTree := d475 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS1Tbl h465_st (A0.setP 0 2) 1 T 0 d470_l0 = true := checkDesubChildren_cons_of d475_ok d470_l1_ok
private def d470 : DesubTree := BS 1 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 2) d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private def d466_l2 : List DesubTree := d470 :: d466_l3
private theorem d466_l2_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 2 d466_l2 = true := checkDesubChildren_cons_of d470_ok d466_l3_ok
private def d476 : DesubTree := (DR 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 1) d476 = true := rfl
private def d466_l1 : List DesubTree := d476 :: d466_l2
private theorem d466_l1_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 1 d466_l1 = true := checkDesubChildren_cons_of d476_ok d466_l2_ok
private def d477 : DesubTree := (DR 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h465_st (A0.setP 0 0) d477 = true := rfl
private def d466_l0 : List DesubTree := d477 :: d466_l1
private theorem d466_l0_ok : checkDesubChildren certSigmaS1Tbl h465_st A0 0 F 0 d466_l0 = true := checkDesubChildren_cons_of d477_ok d466_l1_ok
private def d466 : DesubTree := BP 0 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS1Tbl h465_st A0 d466 = true := checkDesubTree_branchP_of rfl d466_l0_ok
private def h465 : HereWit := HD d466
private theorem h465_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,T] h465 = true := checkHereWit_deadDesub_of (st' := h465_st) rfl d466_ok
private def h479_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d480_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d480_tl_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 6 d480_tl = true := rfl
private def d481 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 5) d481 = true := rfl
private def d480_l5 : List DesubTree := d481 :: d480_tl
private theorem d480_l5_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 5 d480_l5 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d482 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 4) d482 = true := rfl
private def d480_l4 : List DesubTree := d482 :: d480_l5
private theorem d480_l4_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 4 d480_l4 = true := checkDesubChildren_cons_of d482_ok d480_l5_ok
private def d483 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d483_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 3) d483 = true := rfl
private def d480_l3 : List DesubTree := d483 :: d480_l4
private theorem d480_l3_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 3 d480_l3 = true := checkDesubChildren_cons_of d483_ok d480_l4_ok
private def d484_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 5 d484_tl = true := rfl
private def d485 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d485_ok : checkDesubTree certSigmaS1Tbl h479_st ((A0.setP 0 2).setS 1 4) d485 = true := rfl
private def d484_l4 : List DesubTree := d485 :: d484_tl
private theorem d484_l4_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 4 d484_l4 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d486 : DesubTree := (DG 0 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl h479_st ((A0.setP 0 2).setS 1 3) d486 = true := rfl
private def d484_l3 : List DesubTree := d486 :: d484_l4
private theorem d484_l3_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 3 d484_l3 = true := checkDesubChildren_cons_of d486_ok d484_l4_ok
private def d487 : DesubTree := (DG 0 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h479_st ((A0.setP 0 2).setS 1 2) d487 = true := rfl
private def d484_l2 : List DesubTree := d487 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 2 d484_l2 = true := checkDesubChildren_cons_of d487_ok d484_l3_ok
private def d488 : DesubTree := (DG 0 0)
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h479_st ((A0.setP 0 2).setS 1 1) d488 = true := rfl
private def d484_l1 : List DesubTree := d488 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 1 d484_l1 = true := checkDesubChildren_cons_of d488_ok d484_l2_ok
private def d489 : DesubTree := (DG 0 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h479_st ((A0.setP 0 2).setS 1 0) d489 = true := rfl
private def d484_l0 : List DesubTree := d489 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS1Tbl h479_st (A0.setP 0 2) 1 T 0 d484_l0 = true := checkDesubChildren_cons_of d489_ok d484_l1_ok
private def d484 : DesubTree := BS 1 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 2) d484 = true := checkDesubTree_branchS_of rfl d484_l0_ok
private def d480_l2 : List DesubTree := d484 :: d480_l3
private theorem d480_l2_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 2 d480_l2 = true := checkDesubChildren_cons_of d484_ok d480_l3_ok
private def d490 : DesubTree := (DR 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 1) d490 = true := rfl
private def d480_l1 : List DesubTree := d490 :: d480_l2
private theorem d480_l1_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 1 d480_l1 = true := checkDesubChildren_cons_of d490_ok d480_l2_ok
private def d491 : DesubTree := (DR 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h479_st (A0.setP 0 0) d491 = true := rfl
private def d480_l0 : List DesubTree := d491 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS1Tbl h479_st A0 0 F 0 d480_l0 = true := checkDesubChildren_cons_of d491_ok d480_l1_ok
private def d480 : DesubTree := BP 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h479_st A0 d480 = true := checkDesubTree_branchP_of rfl d480_l0_ok
private def h479 : HereWit := HD d480
private theorem h479_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,T,F] h479 = true := checkHereWit_deadDesub_of (st' := h479_st) rfl d480_ok
private def h493 : HereWit := (DF 2)
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,T,F,F] h493 = true := rfl
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,F] t494 = true := rfl
private def h496_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d497_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d497_tl_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 6 d497_tl = true := rfl
private def d498 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 5) d498 = true := rfl
private def d497_l5 : List DesubTree := d498 :: d497_tl
private theorem d497_l5_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 5 d497_l5 = true := checkDesubChildren_cons_of d498_ok d497_tl_ok
private def d499 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d499_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 4) d499 = true := rfl
private def d497_l4 : List DesubTree := d499 :: d497_l5
private theorem d497_l4_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 4 d497_l4 = true := checkDesubChildren_cons_of d499_ok d497_l5_ok
private def d500 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d500_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 3) d500 = true := rfl
private def d497_l3 : List DesubTree := d500 :: d497_l4
private theorem d497_l3_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 3 d497_l3 = true := checkDesubChildren_cons_of d500_ok d497_l4_ok
private def d501_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 5 d501_tl = true := rfl
private def d502 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h496_st ((A0.setP 0 2).setS 1 4) d502 = true := rfl
private def d501_l4 : List DesubTree := d502 :: d501_tl
private theorem d501_l4_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 4 d501_l4 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 0 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h496_st ((A0.setP 0 2).setS 1 3) d503 = true := rfl
private def d501_l3 : List DesubTree := d503 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 3 d501_l3 = true := checkDesubChildren_cons_of d503_ok d501_l4_ok
private def d504 : DesubTree := (DG 0 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h496_st ((A0.setP 0 2).setS 1 2) d504 = true := rfl
private def d501_l2 : List DesubTree := d504 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 2 d501_l2 = true := checkDesubChildren_cons_of d504_ok d501_l3_ok
private def d505 : DesubTree := (DG 0 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h496_st ((A0.setP 0 2).setS 1 1) d505 = true := rfl
private def d501_l1 : List DesubTree := d505 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 1 d501_l1 = true := checkDesubChildren_cons_of d505_ok d501_l2_ok
private def d506 : DesubTree := (DG 0 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h496_st ((A0.setP 0 2).setS 1 0) d506 = true := rfl
private def d501_l0 : List DesubTree := d506 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS1Tbl h496_st (A0.setP 0 2) 1 T 0 d501_l0 = true := checkDesubChildren_cons_of d506_ok d501_l1_ok
private def d501 : DesubTree := BS 1 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 2) d501 = true := checkDesubTree_branchS_of rfl d501_l0_ok
private def d497_l2 : List DesubTree := d501 :: d497_l3
private theorem d497_l2_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 2 d497_l2 = true := checkDesubChildren_cons_of d501_ok d497_l3_ok
private def d507 : DesubTree := (DR 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 1) d507 = true := rfl
private def d497_l1 : List DesubTree := d507 :: d497_l2
private theorem d497_l1_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 1 d497_l1 = true := checkDesubChildren_cons_of d507_ok d497_l2_ok
private def d508 : DesubTree := (DR 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h496_st (A0.setP 0 0) d508 = true := rfl
private def d497_l0 : List DesubTree := d508 :: d497_l1
private theorem d497_l0_ok : checkDesubChildren certSigmaS1Tbl h496_st A0 0 F 0 d497_l0 = true := checkDesubChildren_cons_of d508_ok d497_l1_ok
private def d497 : DesubTree := BP 0 d497_l0
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h496_st A0 d497 = true := checkDesubTree_branchP_of rfl d497_l0_ok
private def h496 : HereWit := HD d497
private theorem h496_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,T,F,F,T] h496 = true := checkHereWit_deadDesub_of (st' := h496_st) rfl d497_ok
private def h510_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d511_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d511_tl_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 6 d511_tl = true := rfl
private def d512 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 5) d512 = true := rfl
private def d511_l5 : List DesubTree := d512 :: d511_tl
private theorem d511_l5_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 5 d511_l5 = true := checkDesubChildren_cons_of d512_ok d511_tl_ok
private def d513 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d513_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 4) d513 = true := rfl
private def d511_l4 : List DesubTree := d513 :: d511_l5
private theorem d511_l4_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 4 d511_l4 = true := checkDesubChildren_cons_of d513_ok d511_l5_ok
private def d514 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d514_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 3) d514 = true := rfl
private def d511_l3 : List DesubTree := d514 :: d511_l4
private theorem d511_l3_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 3 d511_l3 = true := checkDesubChildren_cons_of d514_ok d511_l4_ok
private def d515_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 5 d515_tl = true := rfl
private def d516 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h510_st ((A0.setP 0 2).setS 1 4) d516 = true := rfl
private def d515_l4 : List DesubTree := d516 :: d515_tl
private theorem d515_l4_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 4 d515_l4 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DG 0 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h510_st ((A0.setP 0 2).setS 1 3) d517 = true := rfl
private def d515_l3 : List DesubTree := d517 :: d515_l4
private theorem d515_l3_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 3 d515_l3 = true := checkDesubChildren_cons_of d517_ok d515_l4_ok
private def d518 : DesubTree := (DG 0 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h510_st ((A0.setP 0 2).setS 1 2) d518 = true := rfl
private def d515_l2 : List DesubTree := d518 :: d515_l3
private theorem d515_l2_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 2 d515_l2 = true := checkDesubChildren_cons_of d518_ok d515_l3_ok
private def d519 : DesubTree := (DG 0 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h510_st ((A0.setP 0 2).setS 1 1) d519 = true := rfl
private def d515_l1 : List DesubTree := d519 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 1 d515_l1 = true := checkDesubChildren_cons_of d519_ok d515_l2_ok
private def d520 : DesubTree := (DG 0 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h510_st ((A0.setP 0 2).setS 1 0) d520 = true := rfl
private def d515_l0 : List DesubTree := d520 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS1Tbl h510_st (A0.setP 0 2) 1 T 0 d515_l0 = true := checkDesubChildren_cons_of d520_ok d515_l1_ok
private def d515 : DesubTree := BS 1 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 2) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d511_l2 : List DesubTree := d515 :: d511_l3
private theorem d511_l2_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 2 d511_l2 = true := checkDesubChildren_cons_of d515_ok d511_l3_ok
private def d521 : DesubTree := (DR 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 1) d521 = true := rfl
private def d511_l1 : List DesubTree := d521 :: d511_l2
private theorem d511_l1_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 1 d511_l1 = true := checkDesubChildren_cons_of d521_ok d511_l2_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h510_st (A0.setP 0 0) d522 = true := rfl
private def d511_l0 : List DesubTree := d522 :: d511_l1
private theorem d511_l0_ok : checkDesubChildren certSigmaS1Tbl h510_st A0 0 F 0 d511_l0 = true := checkDesubChildren_cons_of d522_ok d511_l1_ok
private def d511 : DesubTree := BP 0 d511_l0
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h510_st A0 d511 = true := checkDesubTree_branchP_of rfl d511_l0_ok
private def h510 : HereWit := HD d511
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_2115 3 [F,T,T,F,F,T,T,F,F,T,F] h510 = true := checkHereWit_deadDesub_of (st' := h510_st) rfl d511_ok
private def t523 : ShortTree := (SL (DF 2))
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,T,F,F] t523 = true := rfl
private def t524 : ShortTree := PF
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,T,F,T] t524 = true := rfl
private def t509 : ShortTree := SN (some h510) t523 t524
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,T,F] t509 = true := checkShortTree_node_of h510_ok t523_ok t524_ok
private def t525 : ShortTree := PF
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,T,T] t525 = true := rfl
private def t495 : ShortTree := SN (some h496) t509 t525
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F,T] t495 = true := checkShortTree_node_of h496_ok t509_ok t525_ok
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,F] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t526 : ShortTree := PF
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F,T] t526 = true := rfl
private def t478 : ShortTree := SN (some h479) t492 t526
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,F] t478 = true := checkShortTree_node_of h479_ok t492_ok t526_ok
private def t527 : ShortTree := PF
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T,T] t527 = true := rfl
private def t464 : ShortTree := SN (some h465) t478 t527
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T,T] t464 = true := checkShortTree_node_of h465_ok t478_ok t527_ok
private def t413 : ShortTree := SN (some h414) t427 t464
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F,T] t413 = true := checkShortTree_node_of h414_ok t427_ok t464_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F,T] t528 = true := rfl
private def t396 : ShortTree := SN (some h397) t410 t528
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,F] t396 = true := checkShortTree_node_of h397_ok t410_ok t528_ok
private def t529 : ShortTree := PF
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T,T] t529 = true := rfl
private def t382 : ShortTree := SN (some h383) t396 t529
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T,T] t382 = true := checkShortTree_node_of h383_ok t396_ok t529_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t1 : ShortTree := SN (some h2) t3 t379
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t379_ok
private def h531 : HereWit := (HS (SW 2719 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T] h531 = true := rfl
private def h533_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 7)
private def d534_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d534_tl_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 6 d534_tl = true := rfl
private def d535 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d535_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 5) d535 = true := rfl
private def d534_l5 : List DesubTree := d535 :: d534_tl
private theorem d534_l5_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 5 d534_l5 = true := checkDesubChildren_cons_of d535_ok d534_tl_ok
private def d536 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 4) d536 = true := rfl
private def d534_l4 : List DesubTree := d536 :: d534_l5
private theorem d534_l4_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 4 d534_l4 = true := checkDesubChildren_cons_of d536_ok d534_l5_ok
private def d537 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 3) d537 = true := rfl
private def d534_l3 : List DesubTree := d537 :: d534_l4
private theorem d534_l3_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 3 d534_l3 = true := checkDesubChildren_cons_of d537_ok d534_l4_ok
private def d538_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d538_tl_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 5 d538_tl = true := rfl
private def d539 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 2).setS 1 4) d539 = true := rfl
private def d538_l4 : List DesubTree := d539 :: d538_tl
private theorem d538_l4_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 4 d538_l4 = true := checkDesubChildren_cons_of d539_ok d538_tl_ok
private def d540 : DesubTree := (DG 0 0)
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 2).setS 1 3) d540 = true := rfl
private def d538_l3 : List DesubTree := d540 :: d538_l4
private theorem d538_l3_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 3 d538_l3 = true := checkDesubChildren_cons_of d540_ok d538_l4_ok
private def d541 : DesubTree := (DG 0 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 2).setS 1 2) d541 = true := rfl
private def d538_l2 : List DesubTree := d541 :: d538_l3
private theorem d538_l2_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 2 d538_l2 = true := checkDesubChildren_cons_of d541_ok d538_l3_ok
private def d542 : DesubTree := (DG 0 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 2).setS 1 1) d542 = true := rfl
private def d538_l1 : List DesubTree := d542 :: d538_l2
private theorem d538_l1_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 1 d538_l1 = true := checkDesubChildren_cons_of d542_ok d538_l2_ok
private def d543 : DesubTree := (DG 0 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 2).setS 1 0) d543 = true := rfl
private def d538_l0 : List DesubTree := d543 :: d538_l1
private theorem d538_l0_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 2) 1 T 0 d538_l0 = true := checkDesubChildren_cons_of d543_ok d538_l1_ok
private def d538 : DesubTree := BS 1 d538_l0
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 2) d538 = true := checkDesubTree_branchS_of rfl d538_l0_ok
private def d534_l2 : List DesubTree := d538 :: d534_l3
private theorem d534_l2_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 2 d534_l2 = true := checkDesubChildren_cons_of d538_ok d534_l3_ok
private def d544 : DesubTree := (DR 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 1) d544 = true := rfl
private def d534_l1 : List DesubTree := d544 :: d534_l2
private theorem d534_l1_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 1 d534_l1 = true := checkDesubChildren_cons_of d544_ok d534_l2_ok
private def d545 : DesubTree := (DR 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 0) d545 = true := rfl
private def d534_l0 : List DesubTree := d545 :: d534_l1
private theorem d534_l0_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 0 d534_l0 = true := checkDesubChildren_cons_of d545_ok d534_l1_ok
private def d534 : DesubTree := BP 0 d534_l0
private theorem d534_ok : checkDesubTree certSigmaS1Tbl h533_st A0 d534 = true := checkDesubTree_branchP_of rfl d534_l0_ok
private def h533 : HereWit := HD d534
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F] h533 = true := checkHereWit_deadDesub_of (st' := h533_st) rfl d534_ok
private def h547 : HereWit := (DF 2)
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,F] t548 = true := rfl
private def h550_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 7)
private def d551_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d551_tl_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 6 d551_tl = true := rfl
private def d552 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d552_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 5) d552 = true := rfl
private def d551_l5 : List DesubTree := d552 :: d551_tl
private theorem d551_l5_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 5 d551_l5 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d553_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 4) d553 = true := rfl
private def d551_l4 : List DesubTree := d553 :: d551_l5
private theorem d551_l4_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 4 d551_l4 = true := checkDesubChildren_cons_of d553_ok d551_l5_ok
private def d554 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 3) d554 = true := rfl
private def d551_l3 : List DesubTree := d554 :: d551_l4
private theorem d551_l3_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 3 d551_l3 = true := checkDesubChildren_cons_of d554_ok d551_l4_ok
private def d555_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d555_tl_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 5 d555_tl = true := rfl
private def d556 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h550_st ((A0.setP 0 2).setS 1 4) d556 = true := rfl
private def d555_l4 : List DesubTree := d556 :: d555_tl
private theorem d555_l4_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 4 d555_l4 = true := checkDesubChildren_cons_of d556_ok d555_tl_ok
private def d557 : DesubTree := (DG 0 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h550_st ((A0.setP 0 2).setS 1 3) d557 = true := rfl
private def d555_l3 : List DesubTree := d557 :: d555_l4
private theorem d555_l3_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 3 d555_l3 = true := checkDesubChildren_cons_of d557_ok d555_l4_ok
private def d558 : DesubTree := (DG 0 0)
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h550_st ((A0.setP 0 2).setS 1 2) d558 = true := rfl
private def d555_l2 : List DesubTree := d558 :: d555_l3
private theorem d555_l2_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 2 d555_l2 = true := checkDesubChildren_cons_of d558_ok d555_l3_ok
private def d559 : DesubTree := (DG 0 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h550_st ((A0.setP 0 2).setS 1 1) d559 = true := rfl
private def d555_l1 : List DesubTree := d559 :: d555_l2
private theorem d555_l1_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 1 d555_l1 = true := checkDesubChildren_cons_of d559_ok d555_l2_ok
private def d560 : DesubTree := (DG 0 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h550_st ((A0.setP 0 2).setS 1 0) d560 = true := rfl
private def d555_l0 : List DesubTree := d560 :: d555_l1
private theorem d555_l0_ok : checkDesubChildren certSigmaS1Tbl h550_st (A0.setP 0 2) 1 T 0 d555_l0 = true := checkDesubChildren_cons_of d560_ok d555_l1_ok
private def d555 : DesubTree := BS 1 d555_l0
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 2) d555 = true := checkDesubTree_branchS_of rfl d555_l0_ok
private def d551_l2 : List DesubTree := d555 :: d551_l3
private theorem d551_l2_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 2 d551_l2 = true := checkDesubChildren_cons_of d555_ok d551_l3_ok
private def d561 : DesubTree := (DR 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 1) d561 = true := rfl
private def d551_l1 : List DesubTree := d561 :: d551_l2
private theorem d551_l1_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 1 d551_l1 = true := checkDesubChildren_cons_of d561_ok d551_l2_ok
private def d562 : DesubTree := (DR 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setP 0 0) d562 = true := rfl
private def d551_l0 : List DesubTree := d562 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 F 0 d551_l0 = true := checkDesubChildren_cons_of d562_ok d551_l1_ok
private def d551 : DesubTree := BP 0 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS1Tbl h550_st A0 d551 = true := checkDesubTree_branchP_of rfl d551_l0_ok
private def h550 : HereWit := HD d551
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T] h550 = true := checkHereWit_deadDesub_of (st' := h550_st) rfl d551_ok
private def h564_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F]] [] [T])] 7)
private def d565_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d565_tl_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 6 d565_tl = true := rfl
private def d566 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 5) d566 = true := rfl
private def d565_l5 : List DesubTree := d566 :: d565_tl
private theorem d565_l5_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 5 d565_l5 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d567 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 4) d567 = true := rfl
private def d565_l4 : List DesubTree := d567 :: d565_l5
private theorem d565_l4_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 4 d565_l4 = true := checkDesubChildren_cons_of d567_ok d565_l5_ok
private def d568 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 3) d568 = true := rfl
private def d565_l3 : List DesubTree := d568 :: d565_l4
private theorem d565_l3_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 3 d565_l3 = true := checkDesubChildren_cons_of d568_ok d565_l4_ok
private def d569_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 5 d569_tl = true := rfl
private def d570 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 2).setS 1 4) d570 = true := rfl
private def d569_l4 : List DesubTree := d570 :: d569_tl
private theorem d569_l4_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 4 d569_l4 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DG 0 0)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 2).setS 1 3) d571 = true := rfl
private def d569_l3 : List DesubTree := d571 :: d569_l4
private theorem d569_l3_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 3 d569_l3 = true := checkDesubChildren_cons_of d571_ok d569_l4_ok
private def d572 : DesubTree := (DG 0 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 2).setS 1 2) d572 = true := rfl
private def d569_l2 : List DesubTree := d572 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 2 d569_l2 = true := checkDesubChildren_cons_of d572_ok d569_l3_ok
private def d573 : DesubTree := (DG 0 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 2).setS 1 1) d573 = true := rfl
private def d569_l1 : List DesubTree := d573 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 1 d569_l1 = true := checkDesubChildren_cons_of d573_ok d569_l2_ok
private def d574 : DesubTree := (DG 0 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 2).setS 1 0) d574 = true := rfl
private def d569_l0 : List DesubTree := d574 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 2) 1 T 0 d569_l0 = true := checkDesubChildren_cons_of d574_ok d569_l1_ok
private def d569 : DesubTree := BS 1 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 2) d569 = true := checkDesubTree_branchS_of rfl d569_l0_ok
private def d565_l2 : List DesubTree := d569 :: d565_l3
private theorem d565_l2_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 2 d565_l2 = true := checkDesubChildren_cons_of d569_ok d565_l3_ok
private def d575 : DesubTree := (DR 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 1) d575 = true := rfl
private def d565_l1 : List DesubTree := d575 :: d565_l2
private theorem d565_l1_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 1 d565_l1 = true := checkDesubChildren_cons_of d575_ok d565_l2_ok
private def d576 : DesubTree := (DR 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 0) d576 = true := rfl
private def d565_l0 : List DesubTree := d576 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 0 d565_l0 = true := checkDesubChildren_cons_of d576_ok d565_l1_ok
private def d565 : DesubTree := BP 0 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h564_st A0 d565 = true := checkDesubTree_branchP_of rfl d565_l0_ok
private def h564 : HereWit := HD d565
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F] h564 = true := checkHereWit_deadDesub_of (st' := h564_st) rfl d565_ok
private def h578 : HereWit := (DF 2)
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F] h578 = true := rfl
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,F] t579 = true := rfl
private def h581_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [] [T])] 7)
private def d582_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d582_tl_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 6 d582_tl = true := rfl
private def d583 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 5) d583 = true := rfl
private def d582_l5 : List DesubTree := d583 :: d582_tl
private theorem d582_l5_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 5 d582_l5 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d584 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 4) d584 = true := rfl
private def d582_l4 : List DesubTree := d584 :: d582_l5
private theorem d582_l4_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 4 d582_l4 = true := checkDesubChildren_cons_of d584_ok d582_l5_ok
private def d585 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 3) d585 = true := rfl
private def d582_l3 : List DesubTree := d585 :: d582_l4
private theorem d582_l3_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 3 d582_l3 = true := checkDesubChildren_cons_of d585_ok d582_l4_ok
private def d586_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 5 d586_tl = true := rfl
private def d587 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h581_st ((A0.setP 0 2).setS 1 4) d587 = true := rfl
private def d586_l4 : List DesubTree := d587 :: d586_tl
private theorem d586_l4_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 4 d586_l4 = true := checkDesubChildren_cons_of d587_ok d586_tl_ok
private def d588 : DesubTree := (DG 0 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h581_st ((A0.setP 0 2).setS 1 3) d588 = true := rfl
private def d586_l3 : List DesubTree := d588 :: d586_l4
private theorem d586_l3_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 3 d586_l3 = true := checkDesubChildren_cons_of d588_ok d586_l4_ok
private def d589 : DesubTree := (DG 0 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h581_st ((A0.setP 0 2).setS 1 2) d589 = true := rfl
private def d586_l2 : List DesubTree := d589 :: d586_l3
private theorem d586_l2_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 2 d586_l2 = true := checkDesubChildren_cons_of d589_ok d586_l3_ok
private def d590 : DesubTree := (DG 0 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h581_st ((A0.setP 0 2).setS 1 1) d590 = true := rfl
private def d586_l1 : List DesubTree := d590 :: d586_l2
private theorem d586_l1_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 1 d586_l1 = true := checkDesubChildren_cons_of d590_ok d586_l2_ok
private def d591 : DesubTree := (DG 0 0)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h581_st ((A0.setP 0 2).setS 1 0) d591 = true := rfl
private def d586_l0 : List DesubTree := d591 :: d586_l1
private theorem d586_l0_ok : checkDesubChildren certSigmaS1Tbl h581_st (A0.setP 0 2) 1 T 0 d586_l0 = true := checkDesubChildren_cons_of d591_ok d586_l1_ok
private def d586 : DesubTree := BS 1 d586_l0
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 2) d586 = true := checkDesubTree_branchS_of rfl d586_l0_ok
private def d582_l2 : List DesubTree := d586 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 2 d582_l2 = true := checkDesubChildren_cons_of d586_ok d582_l3_ok
private def d592 : DesubTree := (DR 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 1) d592 = true := rfl
private def d582_l1 : List DesubTree := d592 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 1 d582_l1 = true := checkDesubChildren_cons_of d592_ok d582_l2_ok
private def d593 : DesubTree := (DR 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h581_st (A0.setP 0 0) d593 = true := rfl
private def d582_l0 : List DesubTree := d593 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS1Tbl h581_st A0 0 F 0 d582_l0 = true := checkDesubChildren_cons_of d593_ok d582_l1_ok
private def d582 : DesubTree := BP 0 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h581_st A0 d582 = true := checkDesubTree_branchP_of rfl d582_l0_ok
private def h581 : HereWit := HD d582
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T] h581 = true := checkHereWit_deadDesub_of (st' := h581_st) rfl d582_ok
private def h595 : HereWit := (DF 2)
private theorem h595_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,F] h595 = true := rfl
private def t596 : ShortTree := PF
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,F] t596 = true := rfl
private def h598 : HereWit := (DF 2)
private theorem h598_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,F,T] h598 = true := rfl
private def t599 : ShortTree := PF
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,F] t599 = true := rfl
private def h601_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d602_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d602_tl_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 6 d602_tl = true := rfl
private def d603 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d603_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 5) d603 = true := rfl
private def d602_l5 : List DesubTree := d603 :: d602_tl
private theorem d602_l5_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 5 d602_l5 = true := checkDesubChildren_cons_of d603_ok d602_tl_ok
private def d604 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d604_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 4) d604 = true := rfl
private def d602_l4 : List DesubTree := d604 :: d602_l5
private theorem d602_l4_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 4 d602_l4 = true := checkDesubChildren_cons_of d604_ok d602_l5_ok
private def d605 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d605_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 3) d605 = true := rfl
private def d602_l3 : List DesubTree := d605 :: d602_l4
private theorem d602_l3_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 3 d602_l3 = true := checkDesubChildren_cons_of d605_ok d602_l4_ok
private def d606_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d606_tl_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 5 d606_tl = true := rfl
private def d607 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d607_ok : checkDesubTree certSigmaS1Tbl h601_st ((A0.setP 0 2).setS 1 4) d607 = true := rfl
private def d606_l4 : List DesubTree := d607 :: d606_tl
private theorem d606_l4_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 4 d606_l4 = true := checkDesubChildren_cons_of d607_ok d606_tl_ok
private def d608 : DesubTree := (DG 0 0)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl h601_st ((A0.setP 0 2).setS 1 3) d608 = true := rfl
private def d606_l3 : List DesubTree := d608 :: d606_l4
private theorem d606_l3_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 3 d606_l3 = true := checkDesubChildren_cons_of d608_ok d606_l4_ok
private def d609 : DesubTree := (DG 0 0)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl h601_st ((A0.setP 0 2).setS 1 2) d609 = true := rfl
private def d606_l2 : List DesubTree := d609 :: d606_l3
private theorem d606_l2_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 2 d606_l2 = true := checkDesubChildren_cons_of d609_ok d606_l3_ok
private def d610 : DesubTree := (DG 0 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h601_st ((A0.setP 0 2).setS 1 1) d610 = true := rfl
private def d606_l1 : List DesubTree := d610 :: d606_l2
private theorem d606_l1_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 1 d606_l1 = true := checkDesubChildren_cons_of d610_ok d606_l2_ok
private def d611 : DesubTree := (DG 0 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h601_st ((A0.setP 0 2).setS 1 0) d611 = true := rfl
private def d606_l0 : List DesubTree := d611 :: d606_l1
private theorem d606_l0_ok : checkDesubChildren certSigmaS1Tbl h601_st (A0.setP 0 2) 1 T 0 d606_l0 = true := checkDesubChildren_cons_of d611_ok d606_l1_ok
private def d606 : DesubTree := BS 1 d606_l0
private theorem d606_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 2) d606 = true := checkDesubTree_branchS_of rfl d606_l0_ok
private def d602_l2 : List DesubTree := d606 :: d602_l3
private theorem d602_l2_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 2 d602_l2 = true := checkDesubChildren_cons_of d606_ok d602_l3_ok
private def d612 : DesubTree := (DR 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 1) d612 = true := rfl
private def d602_l1 : List DesubTree := d612 :: d602_l2
private theorem d602_l1_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 1 d602_l1 = true := checkDesubChildren_cons_of d612_ok d602_l2_ok
private def d613 : DesubTree := (DR 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h601_st (A0.setP 0 0) d613 = true := rfl
private def d602_l0 : List DesubTree := d613 :: d602_l1
private theorem d602_l0_ok : checkDesubChildren certSigmaS1Tbl h601_st A0 0 F 0 d602_l0 = true := checkDesubChildren_cons_of d613_ok d602_l1_ok
private def d602 : DesubTree := BP 0 d602_l0
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h601_st A0 d602 = true := checkDesubTree_branchP_of rfl d602_l0_ok
private def h601 : HereWit := HD d602
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,F,T,T] h601 = true := checkHereWit_deadDesub_of (st' := h601_st) rfl d602_ok
private def h615_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d616_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 6 d616_tl = true := rfl
private def d617 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 5) d617 = true := rfl
private def d616_l5 : List DesubTree := d617 :: d616_tl
private theorem d616_l5_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 5 d616_l5 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d618 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 4) d618 = true := rfl
private def d616_l4 : List DesubTree := d618 :: d616_l5
private theorem d616_l4_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 4 d616_l4 = true := checkDesubChildren_cons_of d618_ok d616_l5_ok
private def d619 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 3) d619 = true := rfl
private def d616_l3 : List DesubTree := d619 :: d616_l4
private theorem d616_l3_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 3 d616_l3 = true := checkDesubChildren_cons_of d619_ok d616_l4_ok
private def d620_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d620_tl_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 5 d620_tl = true := rfl
private def d621 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h615_st ((A0.setP 0 2).setS 1 4) d621 = true := rfl
private def d620_l4 : List DesubTree := d621 :: d620_tl
private theorem d620_l4_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 4 d620_l4 = true := checkDesubChildren_cons_of d621_ok d620_tl_ok
private def d622 : DesubTree := (DG 0 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h615_st ((A0.setP 0 2).setS 1 3) d622 = true := rfl
private def d620_l3 : List DesubTree := d622 :: d620_l4
private theorem d620_l3_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 3 d620_l3 = true := checkDesubChildren_cons_of d622_ok d620_l4_ok
private def d623 : DesubTree := (DG 0 0)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h615_st ((A0.setP 0 2).setS 1 2) d623 = true := rfl
private def d620_l2 : List DesubTree := d623 :: d620_l3
private theorem d620_l2_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 2 d620_l2 = true := checkDesubChildren_cons_of d623_ok d620_l3_ok
private def d624 : DesubTree := (DG 0 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h615_st ((A0.setP 0 2).setS 1 1) d624 = true := rfl
private def d620_l1 : List DesubTree := d624 :: d620_l2
private theorem d620_l1_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 1 d620_l1 = true := checkDesubChildren_cons_of d624_ok d620_l2_ok
private def d625 : DesubTree := (DG 0 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h615_st ((A0.setP 0 2).setS 1 0) d625 = true := rfl
private def d620_l0 : List DesubTree := d625 :: d620_l1
private theorem d620_l0_ok : checkDesubChildren certSigmaS1Tbl h615_st (A0.setP 0 2) 1 T 0 d620_l0 = true := checkDesubChildren_cons_of d625_ok d620_l1_ok
private def d620 : DesubTree := BS 1 d620_l0
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 2) d620 = true := checkDesubTree_branchS_of rfl d620_l0_ok
private def d616_l2 : List DesubTree := d620 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 2 d616_l2 = true := checkDesubChildren_cons_of d620_ok d616_l3_ok
private def d626 : DesubTree := (DR 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 1) d626 = true := rfl
private def d616_l1 : List DesubTree := d626 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 1 d616_l1 = true := checkDesubChildren_cons_of d626_ok d616_l2_ok
private def d627 : DesubTree := (DR 0)
private theorem d627_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setP 0 0) d627 = true := rfl
private def d616_l0 : List DesubTree := d627 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 F 0 d616_l0 = true := checkDesubChildren_cons_of d627_ok d616_l1_ok
private def d616 : DesubTree := BP 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h615_st A0 d616 = true := checkDesubTree_branchP_of rfl d616_l0_ok
private def h615 : HereWit := HD d616
private theorem h615_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,F,T,T,F] h615 = true := checkHereWit_deadDesub_of (st' := h615_st) rfl d616_ok
private def t628 : ShortTree := (SL (DF 2))
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,T,F,F] t628 = true := rfl
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,T,F,T] t629 = true := rfl
private def t614 : ShortTree := SN (some h615) t628 t629
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,T,F] t614 = true := checkShortTree_node_of h615_ok t628_ok t629_ok
private def t630 : ShortTree := PF
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,T,T] t630 = true := rfl
private def t600 : ShortTree := SN (some h601) t614 t630
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T,T] t600 = true := checkShortTree_node_of h601_ok t614_ok t630_ok
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F,T] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def h632_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F]] [] [T])] 7)
private def d633_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d633_tl_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 6 d633_tl = true := rfl
private def d634 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 5) d634 = true := rfl
private def d633_l5 : List DesubTree := d634 :: d633_tl
private theorem d633_l5_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 5 d633_l5 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d635 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 4) d635 = true := rfl
private def d633_l4 : List DesubTree := d635 :: d633_l5
private theorem d633_l4_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 4 d633_l4 = true := checkDesubChildren_cons_of d635_ok d633_l5_ok
private def d636 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 3) d636 = true := rfl
private def d633_l3 : List DesubTree := d636 :: d633_l4
private theorem d633_l3_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 3 d633_l3 = true := checkDesubChildren_cons_of d636_ok d633_l4_ok
private def d637_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d637_tl_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 5 d637_tl = true := rfl
private def d638 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h632_st ((A0.setP 0 2).setS 1 4) d638 = true := rfl
private def d637_l4 : List DesubTree := d638 :: d637_tl
private theorem d637_l4_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 4 d637_l4 = true := checkDesubChildren_cons_of d638_ok d637_tl_ok
private def d639 : DesubTree := (DG 0 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h632_st ((A0.setP 0 2).setS 1 3) d639 = true := rfl
private def d637_l3 : List DesubTree := d639 :: d637_l4
private theorem d637_l3_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 3 d637_l3 = true := checkDesubChildren_cons_of d639_ok d637_l4_ok
private def d640 : DesubTree := (DG 0 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h632_st ((A0.setP 0 2).setS 1 2) d640 = true := rfl
private def d637_l2 : List DesubTree := d640 :: d637_l3
private theorem d637_l2_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 2 d637_l2 = true := checkDesubChildren_cons_of d640_ok d637_l3_ok
private def d641 : DesubTree := (DG 0 0)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h632_st ((A0.setP 0 2).setS 1 1) d641 = true := rfl
private def d637_l1 : List DesubTree := d641 :: d637_l2
private theorem d637_l1_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 1 d637_l1 = true := checkDesubChildren_cons_of d641_ok d637_l2_ok
private def d642 : DesubTree := (DG 0 0)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h632_st ((A0.setP 0 2).setS 1 0) d642 = true := rfl
private def d637_l0 : List DesubTree := d642 :: d637_l1
private theorem d637_l0_ok : checkDesubChildren certSigmaS1Tbl h632_st (A0.setP 0 2) 1 T 0 d637_l0 = true := checkDesubChildren_cons_of d642_ok d637_l1_ok
private def d637 : DesubTree := BS 1 d637_l0
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 2) d637 = true := checkDesubTree_branchS_of rfl d637_l0_ok
private def d633_l2 : List DesubTree := d637 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 2 d633_l2 = true := checkDesubChildren_cons_of d637_ok d633_l3_ok
private def d643 : DesubTree := (DR 0)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 1) d643 = true := rfl
private def d633_l1 : List DesubTree := d643 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 1 d633_l1 = true := checkDesubChildren_cons_of d643_ok d633_l2_ok
private def d644 : DesubTree := (DR 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h632_st (A0.setP 0 0) d644 = true := rfl
private def d633_l0 : List DesubTree := d644 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS1Tbl h632_st A0 0 F 0 d633_l0 = true := checkDesubChildren_cons_of d644_ok d633_l1_ok
private def d633 : DesubTree := BP 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h632_st A0 d633 = true := checkDesubTree_branchP_of rfl d633_l0_ok
private def h632 : HereWit := HD d633
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,T] h632 = true := checkHereWit_deadDesub_of (st' := h632_st) rfl d633_ok
private def h646_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F]] [] [T])] 7)
private def d647_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 6 d647_tl = true := rfl
private def d648 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 5) d648 = true := rfl
private def d647_l5 : List DesubTree := d648 :: d647_tl
private theorem d647_l5_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 5 d647_l5 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 4) d649 = true := rfl
private def d647_l4 : List DesubTree := d649 :: d647_l5
private theorem d647_l4_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 4 d647_l4 = true := checkDesubChildren_cons_of d649_ok d647_l5_ok
private def d650 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 3) d650 = true := rfl
private def d647_l3 : List DesubTree := d650 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 3 d647_l3 = true := checkDesubChildren_cons_of d650_ok d647_l4_ok
private def d651_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 5 d651_tl = true := rfl
private def d652 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setP 0 2).setS 1 4) d652 = true := rfl
private def d651_l4 : List DesubTree := d652 :: d651_tl
private theorem d651_l4_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 4 d651_l4 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d653 : DesubTree := (DG 0 0)
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setP 0 2).setS 1 3) d653 = true := rfl
private def d651_l3 : List DesubTree := d653 :: d651_l4
private theorem d651_l3_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 3 d651_l3 = true := checkDesubChildren_cons_of d653_ok d651_l4_ok
private def d654 : DesubTree := (DG 0 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setP 0 2).setS 1 2) d654 = true := rfl
private def d651_l2 : List DesubTree := d654 :: d651_l3
private theorem d651_l2_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 2 d651_l2 = true := checkDesubChildren_cons_of d654_ok d651_l3_ok
private def d655 : DesubTree := (DG 0 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setP 0 2).setS 1 1) d655 = true := rfl
private def d651_l1 : List DesubTree := d655 :: d651_l2
private theorem d651_l1_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 1 d651_l1 = true := checkDesubChildren_cons_of d655_ok d651_l2_ok
private def d656 : DesubTree := (DG 0 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setP 0 2).setS 1 0) d656 = true := rfl
private def d651_l0 : List DesubTree := d656 :: d651_l1
private theorem d651_l0_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setP 0 2) 1 T 0 d651_l0 = true := checkDesubChildren_cons_of d656_ok d651_l1_ok
private def d651 : DesubTree := BS 1 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 2) d651 = true := checkDesubTree_branchS_of rfl d651_l0_ok
private def d647_l2 : List DesubTree := d651 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 2 d647_l2 = true := checkDesubChildren_cons_of d651_ok d647_l3_ok
private def d657 : DesubTree := (DR 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 1) d657 = true := rfl
private def d647_l1 : List DesubTree := d657 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 1 d647_l1 = true := checkDesubChildren_cons_of d657_ok d647_l2_ok
private def d658 : DesubTree := (DR 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setP 0 0) d658 = true := rfl
private def d647_l0 : List DesubTree := d658 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 F 0 d647_l0 = true := checkDesubChildren_cons_of d658_ok d647_l1_ok
private def d647 : DesubTree := BP 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h646_st A0 d647 = true := checkDesubTree_branchP_of rfl d647_l0_ok
private def h646 : HereWit := HD d647
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,T,F] h646 = true := checkHereWit_deadDesub_of (st' := h646_st) rfl d647_ok
private def h660 : HereWit := (DF 2)
private theorem h660_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,T,F,F] h660 = true := rfl
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,F,F] t661 = true := rfl
private def h663_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d664_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d664_tl_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 6 d664_tl = true := rfl
private def d665 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 5) d665 = true := rfl
private def d664_l5 : List DesubTree := d665 :: d664_tl
private theorem d664_l5_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 5 d664_l5 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d666 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d666_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 4) d666 = true := rfl
private def d664_l4 : List DesubTree := d666 :: d664_l5
private theorem d664_l4_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 4 d664_l4 = true := checkDesubChildren_cons_of d666_ok d664_l5_ok
private def d667 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d667_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 3) d667 = true := rfl
private def d664_l3 : List DesubTree := d667 :: d664_l4
private theorem d664_l3_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 3 d664_l3 = true := checkDesubChildren_cons_of d667_ok d664_l4_ok
private def d668_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d668_tl_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 5 d668_tl = true := rfl
private def d669 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d669_ok : checkDesubTree certSigmaS1Tbl h663_st ((A0.setP 0 2).setS 1 4) d669 = true := rfl
private def d668_l4 : List DesubTree := d669 :: d668_tl
private theorem d668_l4_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 4 d668_l4 = true := checkDesubChildren_cons_of d669_ok d668_tl_ok
private def d670 : DesubTree := (DG 0 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl h663_st ((A0.setP 0 2).setS 1 3) d670 = true := rfl
private def d668_l3 : List DesubTree := d670 :: d668_l4
private theorem d668_l3_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 3 d668_l3 = true := checkDesubChildren_cons_of d670_ok d668_l4_ok
private def d671 : DesubTree := (DG 0 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl h663_st ((A0.setP 0 2).setS 1 2) d671 = true := rfl
private def d668_l2 : List DesubTree := d671 :: d668_l3
private theorem d668_l2_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 2 d668_l2 = true := checkDesubChildren_cons_of d671_ok d668_l3_ok
private def d672 : DesubTree := (DG 0 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl h663_st ((A0.setP 0 2).setS 1 1) d672 = true := rfl
private def d668_l1 : List DesubTree := d672 :: d668_l2
private theorem d668_l1_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 1 d668_l1 = true := checkDesubChildren_cons_of d672_ok d668_l2_ok
private def d673 : DesubTree := (DG 0 0)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl h663_st ((A0.setP 0 2).setS 1 0) d673 = true := rfl
private def d668_l0 : List DesubTree := d673 :: d668_l1
private theorem d668_l0_ok : checkDesubChildren certSigmaS1Tbl h663_st (A0.setP 0 2) 1 T 0 d668_l0 = true := checkDesubChildren_cons_of d673_ok d668_l1_ok
private def d668 : DesubTree := BS 1 d668_l0
private theorem d668_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 2) d668 = true := checkDesubTree_branchS_of rfl d668_l0_ok
private def d664_l2 : List DesubTree := d668 :: d664_l3
private theorem d664_l2_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 2 d664_l2 = true := checkDesubChildren_cons_of d668_ok d664_l3_ok
private def d674 : DesubTree := (DR 0)
private theorem d674_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 1) d674 = true := rfl
private def d664_l1 : List DesubTree := d674 :: d664_l2
private theorem d664_l1_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 1 d664_l1 = true := checkDesubChildren_cons_of d674_ok d664_l2_ok
private def d675 : DesubTree := (DR 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl h663_st (A0.setP 0 0) d675 = true := rfl
private def d664_l0 : List DesubTree := d675 :: d664_l1
private theorem d664_l0_ok : checkDesubChildren certSigmaS1Tbl h663_st A0 0 F 0 d664_l0 = true := checkDesubChildren_cons_of d675_ok d664_l1_ok
private def d664 : DesubTree := BP 0 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h663_st A0 d664 = true := checkDesubTree_branchP_of rfl d664_l0_ok
private def h663 : HereWit := HD d664
private theorem h663_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,T,F,F,T] h663 = true := checkHereWit_deadDesub_of (st' := h663_st) rfl d664_ok
private def h677_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d678_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d678_tl_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 6 d678_tl = true := rfl
private def d679 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 5) d679 = true := rfl
private def d678_l5 : List DesubTree := d679 :: d678_tl
private theorem d678_l5_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 5 d678_l5 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d680 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 4) d680 = true := rfl
private def d678_l4 : List DesubTree := d680 :: d678_l5
private theorem d678_l4_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 4 d678_l4 = true := checkDesubChildren_cons_of d680_ok d678_l5_ok
private def d681 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 3) d681 = true := rfl
private def d678_l3 : List DesubTree := d681 :: d678_l4
private theorem d678_l3_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 3 d678_l3 = true := checkDesubChildren_cons_of d681_ok d678_l4_ok
private def d682_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 5 d682_tl = true := rfl
private def d683 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setP 0 2).setS 1 4) d683 = true := rfl
private def d682_l4 : List DesubTree := d683 :: d682_tl
private theorem d682_l4_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 4 d682_l4 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DG 0 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setP 0 2).setS 1 3) d684 = true := rfl
private def d682_l3 : List DesubTree := d684 :: d682_l4
private theorem d682_l3_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 3 d682_l3 = true := checkDesubChildren_cons_of d684_ok d682_l4_ok
private def d685 : DesubTree := (DG 0 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setP 0 2).setS 1 2) d685 = true := rfl
private def d682_l2 : List DesubTree := d685 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 2 d682_l2 = true := checkDesubChildren_cons_of d685_ok d682_l3_ok
private def d686 : DesubTree := (DG 0 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setP 0 2).setS 1 1) d686 = true := rfl
private def d682_l1 : List DesubTree := d686 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 1 d682_l1 = true := checkDesubChildren_cons_of d686_ok d682_l2_ok
private def d687 : DesubTree := (DG 0 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setP 0 2).setS 1 0) d687 = true := rfl
private def d682_l0 : List DesubTree := d687 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setP 0 2) 1 T 0 d682_l0 = true := checkDesubChildren_cons_of d687_ok d682_l1_ok
private def d682 : DesubTree := BS 1 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 2) d682 = true := checkDesubTree_branchS_of rfl d682_l0_ok
private def d678_l2 : List DesubTree := d682 :: d678_l3
private theorem d678_l2_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 2 d678_l2 = true := checkDesubChildren_cons_of d682_ok d678_l3_ok
private def d688 : DesubTree := (DR 0)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 1) d688 = true := rfl
private def d678_l1 : List DesubTree := d688 :: d678_l2
private theorem d678_l1_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 1 d678_l1 = true := checkDesubChildren_cons_of d688_ok d678_l2_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setP 0 0) d689 = true := rfl
private def d678_l0 : List DesubTree := d689 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 F 0 d678_l0 = true := checkDesubChildren_cons_of d689_ok d678_l1_ok
private def d678 : DesubTree := BP 0 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h677_st A0 d678 = true := checkDesubTree_branchP_of rfl d678_l0_ok
private def h677 : HereWit := HD d678
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,F,T,T,F,F,T,F] h677 = true := checkHereWit_deadDesub_of (st' := h677_st) rfl d678_ok
private def t676 : ShortTree := SL h677
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t676 = true := checkShortTree_leaf_of rfl h677_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t690 = true := rfl
private def t662 : ShortTree := SN (some h663) t676 t690
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,F,T] t662 = true := checkShortTree_node_of h663_ok t676_ok t690_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F,T] t691 = true := rfl
private def t645 : ShortTree := SN (some h646) t659 t691
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,F] t645 = true := checkShortTree_node_of h646_ok t659_ok t691_ok
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T,T] t692 = true := rfl
private def t631 : ShortTree := SN (some h632) t645 t692
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T,T] t631 = true := checkShortTree_node_of h632_ok t645_ok t692_ok
private def t580 : ShortTree := SN (some h581) t594 t631
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t594_ok t631_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def h694 : HereWit := (DF 2)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T] h694 = true := rfl
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,F] t695 = true := rfl
private def h697_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 7)
private def d698_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 6 d698_tl = true := rfl
private def d699 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d699_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 5) d699 = true := rfl
private def d698_l5 : List DesubTree := d699 :: d698_tl
private theorem d698_l5_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 5 d698_l5 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d700 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d700_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 4) d700 = true := rfl
private def d698_l4 : List DesubTree := d700 :: d698_l5
private theorem d698_l4_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 4 d698_l4 = true := checkDesubChildren_cons_of d700_ok d698_l5_ok
private def d701 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d701_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 3) d701 = true := rfl
private def d698_l3 : List DesubTree := d701 :: d698_l4
private theorem d698_l3_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 3 d698_l3 = true := checkDesubChildren_cons_of d701_ok d698_l4_ok
private def d702_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 5 d702_tl = true := rfl
private def d703 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d703_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 2).setS 1 4) d703 = true := rfl
private def d702_l4 : List DesubTree := d703 :: d702_tl
private theorem d702_l4_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 4 d702_l4 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d704 : DesubTree := (DG 0 0)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 2).setS 1 3) d704 = true := rfl
private def d702_l3 : List DesubTree := d704 :: d702_l4
private theorem d702_l3_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 3 d702_l3 = true := checkDesubChildren_cons_of d704_ok d702_l4_ok
private def d705 : DesubTree := (DG 0 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 2).setS 1 2) d705 = true := rfl
private def d702_l2 : List DesubTree := d705 :: d702_l3
private theorem d702_l2_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 2 d702_l2 = true := checkDesubChildren_cons_of d705_ok d702_l3_ok
private def d706 : DesubTree := (DG 0 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 2).setS 1 1) d706 = true := rfl
private def d702_l1 : List DesubTree := d706 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 1 d702_l1 = true := checkDesubChildren_cons_of d706_ok d702_l2_ok
private def d707 : DesubTree := (DG 0 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 2).setS 1 0) d707 = true := rfl
private def d702_l0 : List DesubTree := d707 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 2) 1 T 0 d702_l0 = true := checkDesubChildren_cons_of d707_ok d702_l1_ok
private def d702 : DesubTree := BS 1 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 2) d702 = true := checkDesubTree_branchS_of rfl d702_l0_ok
private def d698_l2 : List DesubTree := d702 :: d698_l3
private theorem d698_l2_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 2 d698_l2 = true := checkDesubChildren_cons_of d702_ok d698_l3_ok
private def d708 : DesubTree := (DR 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 1) d708 = true := rfl
private def d698_l1 : List DesubTree := d708 :: d698_l2
private theorem d698_l1_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 1 d698_l1 = true := checkDesubChildren_cons_of d708_ok d698_l2_ok
private def d709 : DesubTree := (DR 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 0) d709 = true := rfl
private def d698_l0 : List DesubTree := d709 :: d698_l1
private theorem d698_l0_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 0 d698_l0 = true := checkDesubChildren_cons_of d709_ok d698_l1_ok
private def d698 : DesubTree := BP 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS1Tbl h697_st A0 d698 = true := checkDesubTree_branchP_of rfl d698_l0_ok
private def h697 : HereWit := HD d698
private theorem h697_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T,T] h697 = true := checkHereWit_deadDesub_of (st' := h697_st) rfl d698_ok
private def h711_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 7)
private def d712_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d712_tl_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 6 d712_tl = true := rfl
private def d713 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 5) d713 = true := rfl
private def d712_l5 : List DesubTree := d713 :: d712_tl
private theorem d712_l5_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 5 d712_l5 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 4) d714 = true := rfl
private def d712_l4 : List DesubTree := d714 :: d712_l5
private theorem d712_l4_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 4 d712_l4 = true := checkDesubChildren_cons_of d714_ok d712_l5_ok
private def d715 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 3) d715 = true := rfl
private def d712_l3 : List DesubTree := d715 :: d712_l4
private theorem d712_l3_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 3 d712_l3 = true := checkDesubChildren_cons_of d715_ok d712_l4_ok
private def d716_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 5 d716_tl = true := rfl
private def d717 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d717_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setP 0 2).setS 1 4) d717 = true := rfl
private def d716_l4 : List DesubTree := d717 :: d716_tl
private theorem d716_l4_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 4 d716_l4 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d718 : DesubTree := (DG 0 0)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setP 0 2).setS 1 3) d718 = true := rfl
private def d716_l3 : List DesubTree := d718 :: d716_l4
private theorem d716_l3_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 3 d716_l3 = true := checkDesubChildren_cons_of d718_ok d716_l4_ok
private def d719 : DesubTree := (DG 0 0)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setP 0 2).setS 1 2) d719 = true := rfl
private def d716_l2 : List DesubTree := d719 :: d716_l3
private theorem d716_l2_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 2 d716_l2 = true := checkDesubChildren_cons_of d719_ok d716_l3_ok
private def d720 : DesubTree := (DG 0 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setP 0 2).setS 1 1) d720 = true := rfl
private def d716_l1 : List DesubTree := d720 :: d716_l2
private theorem d716_l1_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 1 d716_l1 = true := checkDesubChildren_cons_of d720_ok d716_l2_ok
private def d721 : DesubTree := (DG 0 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setP 0 2).setS 1 0) d721 = true := rfl
private def d716_l0 : List DesubTree := d721 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setP 0 2) 1 T 0 d716_l0 = true := checkDesubChildren_cons_of d721_ok d716_l1_ok
private def d716 : DesubTree := BS 1 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 2) d716 = true := checkDesubTree_branchS_of rfl d716_l0_ok
private def d712_l2 : List DesubTree := d716 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 2 d712_l2 = true := checkDesubChildren_cons_of d716_ok d712_l3_ok
private def d722 : DesubTree := (DR 0)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 1) d722 = true := rfl
private def d712_l1 : List DesubTree := d722 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 1 d712_l1 = true := checkDesubChildren_cons_of d722_ok d712_l2_ok
private def d723 : DesubTree := (DR 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setP 0 0) d723 = true := rfl
private def d712_l0 : List DesubTree := d723 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 F 0 d712_l0 = true := checkDesubChildren_cons_of d723_ok d712_l1_ok
private def d712 : DesubTree := BP 0 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h711_st A0 d712 = true := checkDesubTree_branchP_of rfl d712_l0_ok
private def h711 : HereWit := HD d712
private theorem h711_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T,T,F] h711 = true := checkHereWit_deadDesub_of (st' := h711_st) rfl d712_ok
private def h725 : HereWit := (DF 2)
private theorem h725_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T,T,F,F] h725 = true := rfl
private def t726 : ShortTree := PF
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,F] t726 = true := rfl
private def h728 : HereWit := (DF 2)
private theorem h728_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T,T,F,F,T] h728 = true := rfl
private def t729 : ShortTree := (PL 2 1)
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,T,F] t729 = true := rfl
private def h731_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T])] 7)
private def d732_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d732_tl_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 6 d732_tl = true := rfl
private def d733 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d733_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 5) d733 = true := rfl
private def d732_l5 : List DesubTree := d733 :: d732_tl
private theorem d732_l5_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 5 d732_l5 = true := checkDesubChildren_cons_of d733_ok d732_tl_ok
private def d734 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d734_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 4) d734 = true := rfl
private def d732_l4 : List DesubTree := d734 :: d732_l5
private theorem d732_l4_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 4 d732_l4 = true := checkDesubChildren_cons_of d734_ok d732_l5_ok
private def d735 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d735_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 3) d735 = true := rfl
private def d732_l3 : List DesubTree := d735 :: d732_l4
private theorem d732_l3_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 3 d732_l3 = true := checkDesubChildren_cons_of d735_ok d732_l4_ok
private def d736_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d736_tl_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 5 d736_tl = true := rfl
private def d737 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d737_ok : checkDesubTree certSigmaS1Tbl h731_st ((A0.setP 0 2).setS 1 4) d737 = true := rfl
private def d736_l4 : List DesubTree := d737 :: d736_tl
private theorem d736_l4_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 4 d736_l4 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl h731_st ((A0.setP 0 2).setS 1 3) d738 = true := rfl
private def d736_l3 : List DesubTree := d738 :: d736_l4
private theorem d736_l3_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 3 d736_l3 = true := checkDesubChildren_cons_of d738_ok d736_l4_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl h731_st ((A0.setP 0 2).setS 1 2) d739 = true := rfl
private def d736_l2 : List DesubTree := d739 :: d736_l3
private theorem d736_l2_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 2 d736_l2 = true := checkDesubChildren_cons_of d739_ok d736_l3_ok
private def d740 : DesubTree := (DG 0 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl h731_st ((A0.setP 0 2).setS 1 1) d740 = true := rfl
private def d736_l1 : List DesubTree := d740 :: d736_l2
private theorem d736_l1_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 1 d736_l1 = true := checkDesubChildren_cons_of d740_ok d736_l2_ok
private def d741 : DesubTree := (DG 0 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl h731_st ((A0.setP 0 2).setS 1 0) d741 = true := rfl
private def d736_l0 : List DesubTree := d741 :: d736_l1
private theorem d736_l0_ok : checkDesubChildren certSigmaS1Tbl h731_st (A0.setP 0 2) 1 T 0 d736_l0 = true := checkDesubChildren_cons_of d741_ok d736_l1_ok
private def d736 : DesubTree := BS 1 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 2) d736 = true := checkDesubTree_branchS_of rfl d736_l0_ok
private def d732_l2 : List DesubTree := d736 :: d732_l3
private theorem d732_l2_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 2 d732_l2 = true := checkDesubChildren_cons_of d736_ok d732_l3_ok
private def d742 : DesubTree := (DR 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 1) d742 = true := rfl
private def d732_l1 : List DesubTree := d742 :: d732_l2
private theorem d732_l1_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 1 d732_l1 = true := checkDesubChildren_cons_of d742_ok d732_l2_ok
private def d743 : DesubTree := (DR 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl h731_st (A0.setP 0 0) d743 = true := rfl
private def d732_l0 : List DesubTree := d743 :: d732_l1
private theorem d732_l0_ok : checkDesubChildren certSigmaS1Tbl h731_st A0 0 F 0 d732_l0 = true := checkDesubChildren_cons_of d743_ok d732_l1_ok
private def d732 : DesubTree := BP 0 d732_l0
private theorem d732_ok : checkDesubTree certSigmaS1Tbl h731_st A0 d732 = true := checkDesubTree_branchP_of rfl d732_l0_ok
private def h731 : HereWit := HD d732
private theorem h731_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,F,T,T,F,F,T,T] h731 = true := checkHereWit_deadDesub_of (st' := h731_st) rfl d732_ok
private def t744 : ShortTree := (SL (HS (SW 2575 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t744 = true := rfl
private def t745 : ShortTree := PF
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t745 = true := rfl
private def t730 : ShortTree := SN (some h731) t744 t745
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,T,T] t730 = true := checkShortTree_node_of h731_ok t744_ok t745_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F,T] t746 = true := rfl
private def t710 : ShortTree := SN (some h711) t724 t746
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,F] t710 = true := checkShortTree_node_of h711_ok t724_ok t746_ok
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T,T] t747 = true := rfl
private def t696 : ShortTree := SN (some h697) t710 t747
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T,T] t696 = true := checkShortTree_node_of h697_ok t710_ok t747_ok
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t563 : ShortTree := SN (some h564) t577 t693
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,F] t563 = true := checkShortTree_node_of h564_ok t577_ok t693_ok
private def h749_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F]] [] [T])] 7)
private def d750_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d750_tl_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 6 d750_tl = true := rfl
private def d751 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 5) d751 = true := rfl
private def d750_l5 : List DesubTree := d751 :: d750_tl
private theorem d750_l5_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 5 d750_l5 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d752 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 4) d752 = true := rfl
private def d750_l4 : List DesubTree := d752 :: d750_l5
private theorem d750_l4_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 4 d750_l4 = true := checkDesubChildren_cons_of d752_ok d750_l5_ok
private def d753 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 3) d753 = true := rfl
private def d750_l3 : List DesubTree := d753 :: d750_l4
private theorem d750_l3_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 3 d750_l3 = true := checkDesubChildren_cons_of d753_ok d750_l4_ok
private def d754_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 5 d754_tl = true := rfl
private def d755 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d755_ok : checkDesubTree certSigmaS1Tbl h749_st ((A0.setP 0 2).setS 1 4) d755 = true := rfl
private def d754_l4 : List DesubTree := d755 :: d754_tl
private theorem d754_l4_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 4 d754_l4 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d756 : DesubTree := (DG 0 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h749_st ((A0.setP 0 2).setS 1 3) d756 = true := rfl
private def d754_l3 : List DesubTree := d756 :: d754_l4
private theorem d754_l3_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 3 d754_l3 = true := checkDesubChildren_cons_of d756_ok d754_l4_ok
private def d757 : DesubTree := (DG 0 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h749_st ((A0.setP 0 2).setS 1 2) d757 = true := rfl
private def d754_l2 : List DesubTree := d757 :: d754_l3
private theorem d754_l2_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 2 d754_l2 = true := checkDesubChildren_cons_of d757_ok d754_l3_ok
private def d758 : DesubTree := (DG 0 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h749_st ((A0.setP 0 2).setS 1 1) d758 = true := rfl
private def d754_l1 : List DesubTree := d758 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 1 d754_l1 = true := checkDesubChildren_cons_of d758_ok d754_l2_ok
private def d759 : DesubTree := (DG 0 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl h749_st ((A0.setP 0 2).setS 1 0) d759 = true := rfl
private def d754_l0 : List DesubTree := d759 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS1Tbl h749_st (A0.setP 0 2) 1 T 0 d754_l0 = true := checkDesubChildren_cons_of d759_ok d754_l1_ok
private def d754 : DesubTree := BS 1 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 2) d754 = true := checkDesubTree_branchS_of rfl d754_l0_ok
private def d750_l2 : List DesubTree := d754 :: d750_l3
private theorem d750_l2_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 2 d750_l2 = true := checkDesubChildren_cons_of d754_ok d750_l3_ok
private def d760 : DesubTree := (DR 0)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 1) d760 = true := rfl
private def d750_l1 : List DesubTree := d760 :: d750_l2
private theorem d750_l1_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 1 d750_l1 = true := checkDesubChildren_cons_of d760_ok d750_l2_ok
private def d761 : DesubTree := (DR 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h749_st (A0.setP 0 0) d761 = true := rfl
private def d750_l0 : List DesubTree := d761 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS1Tbl h749_st A0 0 F 0 d750_l0 = true := checkDesubChildren_cons_of d761_ok d750_l1_ok
private def d750 : DesubTree := BP 0 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h749_st A0 d750 = true := checkDesubTree_branchP_of rfl d750_l0_ok
private def h749 : HereWit := HD d750
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T] h749 = true := checkHereWit_deadDesub_of (st' := h749_st) rfl d750_ok
private def h763 : HereWit := (HS (SW 2576 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F] h763 = true := rfl
private def h765 : HereWit := (DF 2)
private theorem h765_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F] h765 = true := rfl
private def t766 : ShortTree := PF
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,F] t766 = true := rfl
private def h768_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 7)
private def d769_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d769_tl_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 6 d769_tl = true := rfl
private def d770 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d770_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 5) d770 = true := rfl
private def d769_l5 : List DesubTree := d770 :: d769_tl
private theorem d769_l5_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 5 d769_l5 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d771 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d771_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 4) d771 = true := rfl
private def d769_l4 : List DesubTree := d771 :: d769_l5
private theorem d769_l4_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 4 d769_l4 = true := checkDesubChildren_cons_of d771_ok d769_l5_ok
private def d772 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d772_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 3) d772 = true := rfl
private def d769_l3 : List DesubTree := d772 :: d769_l4
private theorem d769_l3_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 3 d769_l3 = true := checkDesubChildren_cons_of d772_ok d769_l4_ok
private def d773_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d773_tl_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 5 d773_tl = true := rfl
private def d774 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h768_st ((A0.setP 0 2).setS 1 4) d774 = true := rfl
private def d773_l4 : List DesubTree := d774 :: d773_tl
private theorem d773_l4_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 4 d773_l4 = true := checkDesubChildren_cons_of d774_ok d773_tl_ok
private def d775 : DesubTree := (DG 0 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h768_st ((A0.setP 0 2).setS 1 3) d775 = true := rfl
private def d773_l3 : List DesubTree := d775 :: d773_l4
private theorem d773_l3_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 3 d773_l3 = true := checkDesubChildren_cons_of d775_ok d773_l4_ok
private def d776 : DesubTree := (DG 0 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h768_st ((A0.setP 0 2).setS 1 2) d776 = true := rfl
private def d773_l2 : List DesubTree := d776 :: d773_l3
private theorem d773_l2_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 2 d773_l2 = true := checkDesubChildren_cons_of d776_ok d773_l3_ok
private def d777 : DesubTree := (DG 0 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h768_st ((A0.setP 0 2).setS 1 1) d777 = true := rfl
private def d773_l1 : List DesubTree := d777 :: d773_l2
private theorem d773_l1_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 1 d773_l1 = true := checkDesubChildren_cons_of d777_ok d773_l2_ok
private def d778 : DesubTree := (DG 0 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h768_st ((A0.setP 0 2).setS 1 0) d778 = true := rfl
private def d773_l0 : List DesubTree := d778 :: d773_l1
private theorem d773_l0_ok : checkDesubChildren certSigmaS1Tbl h768_st (A0.setP 0 2) 1 T 0 d773_l0 = true := checkDesubChildren_cons_of d778_ok d773_l1_ok
private def d773 : DesubTree := BS 1 d773_l0
private theorem d773_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 2) d773 = true := checkDesubTree_branchS_of rfl d773_l0_ok
private def d769_l2 : List DesubTree := d773 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 2 d769_l2 = true := checkDesubChildren_cons_of d773_ok d769_l3_ok
private def d779 : DesubTree := (DR 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 1) d779 = true := rfl
private def d769_l1 : List DesubTree := d779 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 1 d769_l1 = true := checkDesubChildren_cons_of d779_ok d769_l2_ok
private def d780 : DesubTree := (DR 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h768_st (A0.setP 0 0) d780 = true := rfl
private def d769_l0 : List DesubTree := d780 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS1Tbl h768_st A0 0 F 0 d769_l0 = true := checkDesubChildren_cons_of d780_ok d769_l1_ok
private def d769 : DesubTree := BP 0 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS1Tbl h768_st A0 d769 = true := checkDesubTree_branchP_of rfl d769_l0_ok
private def h768 : HereWit := HD d769
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F,T] h768 = true := checkHereWit_deadDesub_of (st' := h768_st) rfl d769_ok
private def h782_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T])] 7)
private def d783_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d783_tl_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 6 d783_tl = true := rfl
private def d784 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d784_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 5) d784 = true := rfl
private def d783_l5 : List DesubTree := d784 :: d783_tl
private theorem d783_l5_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 5 d783_l5 = true := checkDesubChildren_cons_of d784_ok d783_tl_ok
private def d785 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d785_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 4) d785 = true := rfl
private def d783_l4 : List DesubTree := d785 :: d783_l5
private theorem d783_l4_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 4 d783_l4 = true := checkDesubChildren_cons_of d785_ok d783_l5_ok
private def d786 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d786_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 3) d786 = true := rfl
private def d783_l3 : List DesubTree := d786 :: d783_l4
private theorem d783_l3_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 3 d783_l3 = true := checkDesubChildren_cons_of d786_ok d783_l4_ok
private def d787_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 5 d787_tl = true := rfl
private def d788 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d788_ok : checkDesubTree certSigmaS1Tbl h782_st ((A0.setP 0 2).setS 1 4) d788 = true := rfl
private def d787_l4 : List DesubTree := d788 :: d787_tl
private theorem d787_l4_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 4 d787_l4 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d789 : DesubTree := (DG 0 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl h782_st ((A0.setP 0 2).setS 1 3) d789 = true := rfl
private def d787_l3 : List DesubTree := d789 :: d787_l4
private theorem d787_l3_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 3 d787_l3 = true := checkDesubChildren_cons_of d789_ok d787_l4_ok
private def d790 : DesubTree := (DG 0 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl h782_st ((A0.setP 0 2).setS 1 2) d790 = true := rfl
private def d787_l2 : List DesubTree := d790 :: d787_l3
private theorem d787_l2_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 2 d787_l2 = true := checkDesubChildren_cons_of d790_ok d787_l3_ok
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl h782_st ((A0.setP 0 2).setS 1 1) d791 = true := rfl
private def d787_l1 : List DesubTree := d791 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 1 d787_l1 = true := checkDesubChildren_cons_of d791_ok d787_l2_ok
private def d792 : DesubTree := (DG 0 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h782_st ((A0.setP 0 2).setS 1 0) d792 = true := rfl
private def d787_l0 : List DesubTree := d792 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl h782_st (A0.setP 0 2) 1 T 0 d787_l0 = true := checkDesubChildren_cons_of d792_ok d787_l1_ok
private def d787 : DesubTree := BS 1 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 2) d787 = true := checkDesubTree_branchS_of rfl d787_l0_ok
private def d783_l2 : List DesubTree := d787 :: d783_l3
private theorem d783_l2_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 2 d783_l2 = true := checkDesubChildren_cons_of d787_ok d783_l3_ok
private def d793 : DesubTree := (DR 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 1) d793 = true := rfl
private def d783_l1 : List DesubTree := d793 :: d783_l2
private theorem d783_l1_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 1 d783_l1 = true := checkDesubChildren_cons_of d793_ok d783_l2_ok
private def d794 : DesubTree := (DR 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h782_st (A0.setP 0 0) d794 = true := rfl
private def d783_l0 : List DesubTree := d794 :: d783_l1
private theorem d783_l0_ok : checkDesubChildren certSigmaS1Tbl h782_st A0 0 F 0 d783_l0 = true := checkDesubChildren_cons_of d794_ok d783_l1_ok
private def d783 : DesubTree := BP 0 d783_l0
private theorem d783_ok : checkDesubTree certSigmaS1Tbl h782_st A0 d783 = true := checkDesubTree_branchP_of rfl d783_l0_ok
private def h782 : HereWit := HD d783
private theorem h782_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F,T,F] h782 = true := checkHereWit_deadDesub_of (st' := h782_st) rfl d783_ok
private def h796 : HereWit := (DF 2)
private theorem h796_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F,T,F,F] h796 = true := rfl
private def t797 : ShortTree := PF
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,F,F] t797 = true := rfl
private def h799_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T])] 7)
private def d800_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d800_tl_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 6 d800_tl = true := rfl
private def d801 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d801_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 5) d801 = true := rfl
private def d800_l5 : List DesubTree := d801 :: d800_tl
private theorem d800_l5_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 5 d800_l5 = true := checkDesubChildren_cons_of d801_ok d800_tl_ok
private def d802 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d802_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 4) d802 = true := rfl
private def d800_l4 : List DesubTree := d802 :: d800_l5
private theorem d800_l4_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 4 d800_l4 = true := checkDesubChildren_cons_of d802_ok d800_l5_ok
private def d803 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d803_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 3) d803 = true := rfl
private def d800_l3 : List DesubTree := d803 :: d800_l4
private theorem d800_l3_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 3 d800_l3 = true := checkDesubChildren_cons_of d803_ok d800_l4_ok
private def d804_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d804_tl_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 5 d804_tl = true := rfl
private def d805 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d805_ok : checkDesubTree certSigmaS1Tbl h799_st ((A0.setP 0 2).setS 1 4) d805 = true := rfl
private def d804_l4 : List DesubTree := d805 :: d804_tl
private theorem d804_l4_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 4 d804_l4 = true := checkDesubChildren_cons_of d805_ok d804_tl_ok
private def d806 : DesubTree := (DG 0 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl h799_st ((A0.setP 0 2).setS 1 3) d806 = true := rfl
private def d804_l3 : List DesubTree := d806 :: d804_l4
private theorem d804_l3_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 3 d804_l3 = true := checkDesubChildren_cons_of d806_ok d804_l4_ok
private def d807 : DesubTree := (DG 0 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl h799_st ((A0.setP 0 2).setS 1 2) d807 = true := rfl
private def d804_l2 : List DesubTree := d807 :: d804_l3
private theorem d804_l2_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 2 d804_l2 = true := checkDesubChildren_cons_of d807_ok d804_l3_ok
private def d808 : DesubTree := (DG 0 0)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl h799_st ((A0.setP 0 2).setS 1 1) d808 = true := rfl
private def d804_l1 : List DesubTree := d808 :: d804_l2
private theorem d804_l1_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 1 d804_l1 = true := checkDesubChildren_cons_of d808_ok d804_l2_ok
private def d809 : DesubTree := (DG 0 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl h799_st ((A0.setP 0 2).setS 1 0) d809 = true := rfl
private def d804_l0 : List DesubTree := d809 :: d804_l1
private theorem d804_l0_ok : checkDesubChildren certSigmaS1Tbl h799_st (A0.setP 0 2) 1 T 0 d804_l0 = true := checkDesubChildren_cons_of d809_ok d804_l1_ok
private def d804 : DesubTree := BS 1 d804_l0
private theorem d804_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 2) d804 = true := checkDesubTree_branchS_of rfl d804_l0_ok
private def d800_l2 : List DesubTree := d804 :: d800_l3
private theorem d800_l2_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 2 d800_l2 = true := checkDesubChildren_cons_of d804_ok d800_l3_ok
private def d810 : DesubTree := (DR 0)
private theorem d810_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 1) d810 = true := rfl
private def d800_l1 : List DesubTree := d810 :: d800_l2
private theorem d800_l1_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 1 d800_l1 = true := checkDesubChildren_cons_of d810_ok d800_l2_ok
private def d811 : DesubTree := (DR 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl h799_st (A0.setP 0 0) d811 = true := rfl
private def d800_l0 : List DesubTree := d811 :: d800_l1
private theorem d800_l0_ok : checkDesubChildren certSigmaS1Tbl h799_st A0 0 F 0 d800_l0 = true := checkDesubChildren_cons_of d811_ok d800_l1_ok
private def d800 : DesubTree := BP 0 d800_l0
private theorem d800_ok : checkDesubTree certSigmaS1Tbl h799_st A0 d800 = true := checkDesubTree_branchP_of rfl d800_l0_ok
private def h799 : HereWit := HD d800
private theorem h799_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F,T,F,F,T] h799 = true := checkHereWit_deadDesub_of (st' := h799_st) rfl d800_ok
private def t812 : ShortTree := (SL (DF 2))
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t812 = true := rfl
private def h814_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [] [T])] 7)
private def d815_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d815_tl_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 6 d815_tl = true := rfl
private def d816 : DesubTree := (BS 1 [(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d816_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 5) d816 = true := rfl
private def d815_l5 : List DesubTree := d816 :: d815_tl
private theorem d815_l5_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 5 d815_l5 = true := checkDesubChildren_cons_of d816_ok d815_tl_ok
private def d817 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d817_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 4) d817 = true := rfl
private def d815_l4 : List DesubTree := d817 :: d815_l5
private theorem d815_l4_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 4 d815_l4 = true := checkDesubChildren_cons_of d817_ok d815_l5_ok
private def d818 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d818_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 3) d818 = true := rfl
private def d815_l3 : List DesubTree := d818 :: d815_l4
private theorem d815_l3_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 3 d815_l3 = true := checkDesubChildren_cons_of d818_ok d815_l4_ok
private def d819_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 5 d819_tl = true := rfl
private def d820 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d820_ok : checkDesubTree certSigmaS1Tbl h814_st ((A0.setP 0 2).setS 1 4) d820 = true := rfl
private def d819_l4 : List DesubTree := d820 :: d819_tl
private theorem d819_l4_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 4 d819_l4 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d821 : DesubTree := (DG 0 0)
private theorem d821_ok : checkDesubTree certSigmaS1Tbl h814_st ((A0.setP 0 2).setS 1 3) d821 = true := rfl
private def d819_l3 : List DesubTree := d821 :: d819_l4
private theorem d819_l3_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 3 d819_l3 = true := checkDesubChildren_cons_of d821_ok d819_l4_ok
private def d822 : DesubTree := (DG 0 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl h814_st ((A0.setP 0 2).setS 1 2) d822 = true := rfl
private def d819_l2 : List DesubTree := d822 :: d819_l3
private theorem d819_l2_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 2 d819_l2 = true := checkDesubChildren_cons_of d822_ok d819_l3_ok
private def d823 : DesubTree := (DG 0 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl h814_st ((A0.setP 0 2).setS 1 1) d823 = true := rfl
private def d819_l1 : List DesubTree := d823 :: d819_l2
private theorem d819_l1_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 1 d819_l1 = true := checkDesubChildren_cons_of d823_ok d819_l2_ok
private def d824 : DesubTree := (DG 0 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl h814_st ((A0.setP 0 2).setS 1 0) d824 = true := rfl
private def d819_l0 : List DesubTree := d824 :: d819_l1
private theorem d819_l0_ok : checkDesubChildren certSigmaS1Tbl h814_st (A0.setP 0 2) 1 T 0 d819_l0 = true := checkDesubChildren_cons_of d824_ok d819_l1_ok
private def d819 : DesubTree := BS 1 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 2) d819 = true := checkDesubTree_branchS_of rfl d819_l0_ok
private def d815_l2 : List DesubTree := d819 :: d815_l3
private theorem d815_l2_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 2 d815_l2 = true := checkDesubChildren_cons_of d819_ok d815_l3_ok
private def d825 : DesubTree := (DR 0)
private theorem d825_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 1) d825 = true := rfl
private def d815_l1 : List DesubTree := d825 :: d815_l2
private theorem d815_l1_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 1 d815_l1 = true := checkDesubChildren_cons_of d825_ok d815_l2_ok
private def d826 : DesubTree := (DR 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl h814_st (A0.setP 0 0) d826 = true := rfl
private def d815_l0 : List DesubTree := d826 :: d815_l1
private theorem d815_l0_ok : checkDesubChildren certSigmaS1Tbl h814_st A0 0 F 0 d815_l0 = true := checkDesubChildren_cons_of d826_ok d815_l1_ok
private def d815 : DesubTree := BP 0 d815_l0
private theorem d815_ok : checkDesubTree certSigmaS1Tbl h814_st A0 d815 = true := checkDesubTree_branchP_of rfl d815_l0_ok
private def h814 : HereWit := HD d815
private theorem h814_ok : checkHereWit certSigmaS1Tbl st_2115 3 [T,F,F,T,T,F,F,T,F,F,T,T] h814 = true := checkHereWit_deadDesub_of (st' := h814_st) rfl d815_ok
private def t813 : ShortTree := SL h814
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t813 = true := checkShortTree_leaf_of rfl h814_ok
private def t798 : ShortTree := SN (some h799) t812 t813
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,F,T] t798 = true := checkShortTree_node_of h799_ok t812_ok t813_ok
private def t795 : ShortTree := SN (some h796) t797 t798
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,F] t795 = true := checkShortTree_node_of h796_ok t797_ok t798_ok
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F,T] t827 = true := rfl
private def t781 : ShortTree := SN (some h782) t795 t827
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,F] t781 = true := checkShortTree_node_of h782_ok t795_ok t827_ok
private def t828 : ShortTree := PF
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T,T] t828 = true := rfl
private def t767 : ShortTree := SN (some h768) t781 t828
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F,T] t767 = true := checkShortTree_node_of h768_ok t781_ok t828_ok
private def t764 : ShortTree := SN (some h765) t766 t767
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,F] t764 = true := checkShortTree_node_of h765_ok t766_ok t767_ok
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F,T] t829 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t829
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,F] t762 = true := checkShortTree_node_of h763_ok t764_ok t829_ok
private def t830 : ShortTree := PF
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T,T] t830 = true := rfl
private def t748 : ShortTree := SN (some h749) t762 t830
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T,T] t748 = true := checkShortTree_node_of h749_ok t762_ok t830_ok
private def t549 : ShortTree := SN (some h550) t563 t748
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F,T] t549 = true := checkShortTree_node_of h550_ok t563_ok t748_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t831 : ShortTree := (PL 2 1)
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F,T] t831 = true := rfl
private def t532 : ShortTree := SN (some h533) t546 t831
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,F] t532 = true := checkShortTree_node_of h533_ok t546_ok t831_ok
private def t832 : ShortTree := (PL 2 1)
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T,T] t832 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t832
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [T] t530 = true := checkShortTree_node_of h531_ok t532_ok t832_ok
private def t0 : ShortTree := SN none t1 t530
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2115 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t530_ok
private theorem st_2115_ok : ∃ st mv, certSigmaS1Tbl.get 2115 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2115) (mv := MF 3 T (LS (SW 2574 0 3 1 2 [2,0,1,3,5,4,6,8,7])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P29_ok :
    ∀ i, 2115 ≤ i → i < 2116 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 2115 = i) ▸ st_2115_ok

end SigmaS1P29

end XYXAvoid
