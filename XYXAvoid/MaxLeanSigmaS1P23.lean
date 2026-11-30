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
# Pure-Kernel `W_sigma` Verification Part 23 for `S1` (states 2005..2005)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P23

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

private def st_2005 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] [])] 7)
private def h2 : HereWit := (HS (SW 624 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T]] [T] [])] 7)
private def d8_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 7 d8_tl = true := rfl
private def d9 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 6) d9 = true := rfl
private def d8_l6 : List DesubTree := d9 :: d8_tl
private theorem d8_l6_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 6 d8_l6 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 5) d10 = true := rfl
private def d8_l5 : List DesubTree := d10 :: d8_l6
private theorem d8_l5_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 5 d8_l5 = true := checkDesubChildren_cons_of d10_ok d8_l6_ok
private def d11 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 4) d11 = true := rfl
private def d8_l4 : List DesubTree := d11 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 4 d8_l4 = true := checkDesubChildren_cons_of d11_ok d8_l5_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 3) d12 = true := rfl
private def d8_l3 : List DesubTree := d12 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 3 d8_l3 = true := checkDesubChildren_cons_of d12_ok d8_l4_ok
private def d13 : DesubTree := (DL 0)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 2) d13 = true := rfl
private def d8_l2 : List DesubTree := d13 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 2 d8_l2 = true := checkDesubChildren_cons_of d13_ok d8_l3_ok
private def d14 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 1) d14 = true := rfl
private def d8_l1 : List DesubTree := d14 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 1 d8_l1 = true := checkDesubChildren_cons_of d14_ok d8_l2_ok
private def d15_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d15_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setS 0 0) 1 F 4 d15_tl = true := rfl
private def d16 : DesubTree := (DG 0 1)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setS 0 0).setP 1 3) d16 = true := rfl
private def d15_l3 : List DesubTree := d16 :: d15_tl
private theorem d15_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setS 0 0) 1 F 3 d15_l3 = true := checkDesubChildren_cons_of d16_ok d15_tl_ok
private def d17 : DesubTree := (DG 0 1)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setS 0 0).setP 1 2) d17 = true := rfl
private def d15_l2 : List DesubTree := d17 :: d15_l3
private theorem d15_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setS 0 0) 1 F 2 d15_l2 = true := checkDesubChildren_cons_of d17_ok d15_l3_ok
private def d18 : DesubTree := (DG 0 1)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setS 0 0).setP 1 1) d18 = true := rfl
private def d15_l1 : List DesubTree := d18 :: d15_l2
private theorem d15_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setS 0 0) 1 F 1 d15_l1 = true := checkDesubChildren_cons_of d18_ok d15_l2_ok
private def d19 : DesubTree := (DG 0 1)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setS 0 0).setP 1 0) d19 = true := rfl
private def d15_l0 : List DesubTree := d19 :: d15_l1
private theorem d15_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setS 0 0) 1 F 0 d15_l0 = true := checkDesubChildren_cons_of d19_ok d15_l1_ok
private def d15 : DesubTree := BP 1 d15_l0
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 0) d15 = true := checkDesubTree_branchP_of rfl d15_l0_ok
private def d8_l0 : List DesubTree := d15 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 0 d8_l0 = true := checkDesubChildren_cons_of d15_ok d8_l1_ok
private def d8 : DesubTree := BS 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h7_st A0 d8 = true := checkDesubTree_branchS_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h21_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T]] [T] [])] 7)
private def d22_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d22_tl_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 7 d22_tl = true := rfl
private def d23 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 6) d23 = true := rfl
private def d22_l6 : List DesubTree := d23 :: d22_tl
private theorem d22_l6_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 6 d22_l6 = true := checkDesubChildren_cons_of d23_ok d22_tl_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 5) d24 = true := rfl
private def d22_l5 : List DesubTree := d24 :: d22_l6
private theorem d22_l5_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 5 d22_l5 = true := checkDesubChildren_cons_of d24_ok d22_l6_ok
private def d25 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 4) d25 = true := rfl
private def d22_l4 : List DesubTree := d25 :: d22_l5
private theorem d22_l4_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 4 d22_l4 = true := checkDesubChildren_cons_of d25_ok d22_l5_ok
private def d26 : DesubTree := (DL 0)
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 3) d26 = true := rfl
private def d22_l3 : List DesubTree := d26 :: d22_l4
private theorem d22_l3_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 3 d22_l3 = true := checkDesubChildren_cons_of d26_ok d22_l4_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 2) d27 = true := rfl
private def d22_l2 : List DesubTree := d27 :: d22_l3
private theorem d22_l2_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 2 d22_l2 = true := checkDesubChildren_cons_of d27_ok d22_l3_ok
private def d28 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 1) d28 = true := rfl
private def d22_l1 : List DesubTree := d28 :: d22_l2
private theorem d22_l1_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 1 d22_l1 = true := checkDesubChildren_cons_of d28_ok d22_l2_ok
private def d29_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d29_tl_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setS 0 0) 1 F 4 d29_tl = true := rfl
private def d30 : DesubTree := (DG 0 1)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setS 0 0).setP 1 3) d30 = true := rfl
private def d29_l3 : List DesubTree := d30 :: d29_tl
private theorem d29_l3_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setS 0 0) 1 F 3 d29_l3 = true := checkDesubChildren_cons_of d30_ok d29_tl_ok
private def d31 : DesubTree := (DG 0 1)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setS 0 0).setP 1 2) d31 = true := rfl
private def d29_l2 : List DesubTree := d31 :: d29_l3
private theorem d29_l2_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setS 0 0) 1 F 2 d29_l2 = true := checkDesubChildren_cons_of d31_ok d29_l3_ok
private def d32 : DesubTree := (DG 0 1)
private theorem d32_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setS 0 0).setP 1 1) d32 = true := rfl
private def d29_l1 : List DesubTree := d32 :: d29_l2
private theorem d29_l1_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setS 0 0) 1 F 1 d29_l1 = true := checkDesubChildren_cons_of d32_ok d29_l2_ok
private def d33 : DesubTree := (DG 0 1)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl h21_st ((A0.setS 0 0).setP 1 0) d33 = true := rfl
private def d29_l0 : List DesubTree := d33 :: d29_l1
private theorem d29_l0_ok : checkDesubChildren certSigmaS1Tbl h21_st (A0.setS 0 0) 1 F 0 d29_l0 = true := checkDesubChildren_cons_of d33_ok d29_l1_ok
private def d29 : DesubTree := BP 1 d29_l0
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h21_st (A0.setS 0 0) d29 = true := checkDesubTree_branchP_of rfl d29_l0_ok
private def d22_l0 : List DesubTree := d29 :: d22_l1
private theorem d22_l0_ok : checkDesubChildren certSigmaS1Tbl h21_st A0 0 T 0 d22_l0 = true := checkDesubChildren_cons_of d29_ok d22_l1_ok
private def d22 : DesubTree := BS 0 d22_l0
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h21_st A0 d22 = true := checkDesubTree_branchS_of rfl d22_l0_ok
private def h21 : HereWit := HD d22
private theorem h21_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F] h21 = true := checkHereWit_deadDesub_of (st' := h21_st) rfl d22_ok
private def h35 : HereWit := (DF 2)
private theorem h35_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,F] h35 = true := rfl
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,F] t36 = true := rfl
private def h38 : HereWit := (DF 2)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,F] h38 = true := rfl
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,F] t39 = true := rfl
private def h41_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d42_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d42_tl_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 7 d42_tl = true := rfl
private def d43 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 6) d43 = true := rfl
private def d42_l6 : List DesubTree := d43 :: d42_tl
private theorem d42_l6_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 6 d42_l6 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d44 : DesubTree := (DL 0)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 5) d44 = true := rfl
private def d42_l5 : List DesubTree := d44 :: d42_l6
private theorem d42_l5_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 5 d42_l5 = true := checkDesubChildren_cons_of d44_ok d42_l6_ok
private def d45 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 4) d45 = true := rfl
private def d42_l4 : List DesubTree := d45 :: d42_l5
private theorem d42_l4_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 4 d42_l4 = true := checkDesubChildren_cons_of d45_ok d42_l5_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 3) d46 = true := rfl
private def d42_l3 : List DesubTree := d46 :: d42_l4
private theorem d42_l3_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 3 d42_l3 = true := checkDesubChildren_cons_of d46_ok d42_l4_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 2) d47 = true := rfl
private def d42_l2 : List DesubTree := d47 :: d42_l3
private theorem d42_l2_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 2 d42_l2 = true := checkDesubChildren_cons_of d47_ok d42_l3_ok
private def d48 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d48_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 1) d48 = true := rfl
private def d42_l1 : List DesubTree := d48 :: d42_l2
private theorem d42_l1_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 1 d42_l1 = true := checkDesubChildren_cons_of d48_ok d42_l2_ok
private def d49_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d49_tl_ok : checkDesubChildren certSigmaS1Tbl h41_st (A0.setS 0 0) 1 F 4 d49_tl = true := rfl
private def d50 : DesubTree := (DG 0 1)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h41_st ((A0.setS 0 0).setP 1 3) d50 = true := rfl
private def d49_l3 : List DesubTree := d50 :: d49_tl
private theorem d49_l3_ok : checkDesubChildren certSigmaS1Tbl h41_st (A0.setS 0 0) 1 F 3 d49_l3 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 0 1)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl h41_st ((A0.setS 0 0).setP 1 2) d51 = true := rfl
private def d49_l2 : List DesubTree := d51 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS1Tbl h41_st (A0.setS 0 0) 1 F 2 d49_l2 = true := checkDesubChildren_cons_of d51_ok d49_l3_ok
private def d52 : DesubTree := (DG 0 1)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl h41_st ((A0.setS 0 0).setP 1 1) d52 = true := rfl
private def d49_l1 : List DesubTree := d52 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS1Tbl h41_st (A0.setS 0 0) 1 F 1 d49_l1 = true := checkDesubChildren_cons_of d52_ok d49_l2_ok
private def d53 : DesubTree := (DG 0 1)
private theorem d53_ok : checkDesubTree certSigmaS1Tbl h41_st ((A0.setS 0 0).setP 1 0) d53 = true := rfl
private def d49_l0 : List DesubTree := d53 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS1Tbl h41_st (A0.setS 0 0) 1 F 0 d49_l0 = true := checkDesubChildren_cons_of d53_ok d49_l1_ok
private def d49 : DesubTree := BP 1 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS1Tbl h41_st (A0.setS 0 0) d49 = true := checkDesubTree_branchP_of rfl d49_l0_ok
private def d42_l0 : List DesubTree := d49 :: d42_l1
private theorem d42_l0_ok : checkDesubChildren certSigmaS1Tbl h41_st A0 0 T 0 d42_l0 = true := checkDesubChildren_cons_of d49_ok d42_l1_ok
private def d42 : DesubTree := BS 0 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h41_st A0 d42 = true := checkDesubTree_branchS_of rfl d42_l0_ok
private def h41 : HereWit := HD d42
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,F] h41 = true := checkHereWit_deadDesub_of (st' := h41_st) rfl d42_ok
private def h55_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d56_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d56_tl_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 7 d56_tl = true := rfl
private def d57 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d57_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 6) d57 = true := rfl
private def d56_l6 : List DesubTree := d57 :: d56_tl
private theorem d56_l6_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 6 d56_l6 = true := checkDesubChildren_cons_of d57_ok d56_tl_ok
private def d58 : DesubTree := (DL 0)
private theorem d58_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 5) d58 = true := rfl
private def d56_l5 : List DesubTree := d58 :: d56_l6
private theorem d56_l5_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 5 d56_l5 = true := checkDesubChildren_cons_of d58_ok d56_l6_ok
private def d59 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d59_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 4) d59 = true := rfl
private def d56_l4 : List DesubTree := d59 :: d56_l5
private theorem d56_l4_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 4 d56_l4 = true := checkDesubChildren_cons_of d59_ok d56_l5_ok
private def d60 : DesubTree := (DL 0)
private theorem d60_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 3) d60 = true := rfl
private def d56_l3 : List DesubTree := d60 :: d56_l4
private theorem d56_l3_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 3 d56_l3 = true := checkDesubChildren_cons_of d60_ok d56_l4_ok
private def d61 : DesubTree := (DL 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 2) d61 = true := rfl
private def d56_l2 : List DesubTree := d61 :: d56_l3
private theorem d56_l2_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 2 d56_l2 = true := checkDesubChildren_cons_of d61_ok d56_l3_ok
private def d62 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 1) d62 = true := rfl
private def d56_l1 : List DesubTree := d62 :: d56_l2
private theorem d56_l1_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 1 d56_l1 = true := checkDesubChildren_cons_of d62_ok d56_l2_ok
private def d63_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d63_tl_ok : checkDesubChildren certSigmaS1Tbl h55_st (A0.setS 0 0) 1 F 4 d63_tl = true := rfl
private def d64 : DesubTree := (DG 0 1)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h55_st ((A0.setS 0 0).setP 1 3) d64 = true := rfl
private def d63_l3 : List DesubTree := d64 :: d63_tl
private theorem d63_l3_ok : checkDesubChildren certSigmaS1Tbl h55_st (A0.setS 0 0) 1 F 3 d63_l3 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DG 0 1)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h55_st ((A0.setS 0 0).setP 1 2) d65 = true := rfl
private def d63_l2 : List DesubTree := d65 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS1Tbl h55_st (A0.setS 0 0) 1 F 2 d63_l2 = true := checkDesubChildren_cons_of d65_ok d63_l3_ok
private def d66 : DesubTree := (DG 0 1)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h55_st ((A0.setS 0 0).setP 1 1) d66 = true := rfl
private def d63_l1 : List DesubTree := d66 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS1Tbl h55_st (A0.setS 0 0) 1 F 1 d63_l1 = true := checkDesubChildren_cons_of d66_ok d63_l2_ok
private def d67 : DesubTree := (DG 0 1)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h55_st ((A0.setS 0 0).setP 1 0) d67 = true := rfl
private def d63_l0 : List DesubTree := d67 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS1Tbl h55_st (A0.setS 0 0) 1 F 0 d63_l0 = true := checkDesubChildren_cons_of d67_ok d63_l1_ok
private def d63 : DesubTree := BP 1 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 0) d63 = true := checkDesubTree_branchP_of rfl d63_l0_ok
private def d56_l0 : List DesubTree := d63 :: d56_l1
private theorem d56_l0_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 0 d56_l0 = true := checkDesubChildren_cons_of d63_ok d56_l1_ok
private def d56 : DesubTree := BS 0 d56_l0
private theorem d56_ok : checkDesubTree certSigmaS1Tbl h55_st A0 d56 = true := checkDesubTree_branchS_of rfl d56_l0_ok
private def h55 : HereWit := HD d56
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,F] h55 = true := checkHereWit_deadDesub_of (st' := h55_st) rfl d56_ok
private def h69 : HereWit := (DF 2)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,T,F,F,T,F,F] h69 = true := rfl
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,T,F,F,T,F,F] t70 = true := rfl
private def h72_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d73_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d73_tl_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 7 d73_tl = true := rfl
private def d74 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 6) d74 = true := rfl
private def d73_l6 : List DesubTree := d74 :: d73_tl
private theorem d73_l6_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 6 d73_l6 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DL 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 5) d75 = true := rfl
private def d73_l5 : List DesubTree := d75 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 5 d73_l5 = true := checkDesubChildren_cons_of d75_ok d73_l6_ok
private def d76 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 4) d76 = true := rfl
private def d73_l4 : List DesubTree := d76 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 4 d73_l4 = true := checkDesubChildren_cons_of d76_ok d73_l5_ok
private def d77 : DesubTree := (DL 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 3) d77 = true := rfl
private def d73_l3 : List DesubTree := d77 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 3 d73_l3 = true := checkDesubChildren_cons_of d77_ok d73_l4_ok
private def d78 : DesubTree := (DL 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 2) d78 = true := rfl
private def d73_l2 : List DesubTree := d78 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 2 d73_l2 = true := checkDesubChildren_cons_of d78_ok d73_l3_ok
private def d79 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 1) d79 = true := rfl
private def d73_l1 : List DesubTree := d79 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 1 d73_l1 = true := checkDesubChildren_cons_of d79_ok d73_l2_ok
private def d80_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d80_tl_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setS 0 0) 1 F 4 d80_tl = true := rfl
private def d81 : DesubTree := (DG 0 1)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setS 0 0).setP 1 3) d81 = true := rfl
private def d80_l3 : List DesubTree := d81 :: d80_tl
private theorem d80_l3_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setS 0 0) 1 F 3 d80_l3 = true := checkDesubChildren_cons_of d81_ok d80_tl_ok
private def d82 : DesubTree := (DG 0 1)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setS 0 0).setP 1 2) d82 = true := rfl
private def d80_l2 : List DesubTree := d82 :: d80_l3
private theorem d80_l2_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setS 0 0) 1 F 2 d80_l2 = true := checkDesubChildren_cons_of d82_ok d80_l3_ok
private def d83 : DesubTree := (DG 0 1)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setS 0 0).setP 1 1) d83 = true := rfl
private def d80_l1 : List DesubTree := d83 :: d80_l2
private theorem d80_l1_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setS 0 0) 1 F 1 d80_l1 = true := checkDesubChildren_cons_of d83_ok d80_l2_ok
private def d84 : DesubTree := (DG 0 1)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h72_st ((A0.setS 0 0).setP 1 0) d84 = true := rfl
private def d80_l0 : List DesubTree := d84 :: d80_l1
private theorem d80_l0_ok : checkDesubChildren certSigmaS1Tbl h72_st (A0.setS 0 0) 1 F 0 d80_l0 = true := checkDesubChildren_cons_of d84_ok d80_l1_ok
private def d80 : DesubTree := BP 1 d80_l0
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h72_st (A0.setS 0 0) d80 = true := checkDesubTree_branchP_of rfl d80_l0_ok
private def d73_l0 : List DesubTree := d80 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS1Tbl h72_st A0 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d80_ok d73_l1_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h72_st A0 d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def h72 : HereWit := HD d73
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,T,F,F,T,F,F] h72 = true := checkHereWit_deadDesub_of (st' := h72_st) rfl d73_ok
private def h86_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d87_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 7 d87_tl = true := rfl
private def d88 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 6) d88 = true := rfl
private def d87_l6 : List DesubTree := d88 :: d87_tl
private theorem d87_l6_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 6 d87_l6 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (DL 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 5) d89 = true := rfl
private def d87_l5 : List DesubTree := d89 :: d87_l6
private theorem d87_l5_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 5 d87_l5 = true := checkDesubChildren_cons_of d89_ok d87_l6_ok
private def d90 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 4) d90 = true := rfl
private def d87_l4 : List DesubTree := d90 :: d87_l5
private theorem d87_l4_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 4 d87_l4 = true := checkDesubChildren_cons_of d90_ok d87_l5_ok
private def d91 : DesubTree := (DL 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 3) d91 = true := rfl
private def d87_l3 : List DesubTree := d91 :: d87_l4
private theorem d87_l3_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 3 d87_l3 = true := checkDesubChildren_cons_of d91_ok d87_l4_ok
private def d92 : DesubTree := (DL 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 2) d92 = true := rfl
private def d87_l2 : List DesubTree := d92 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 2 d87_l2 = true := checkDesubChildren_cons_of d92_ok d87_l3_ok
private def d93 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 1) d93 = true := rfl
private def d87_l1 : List DesubTree := d93 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 1 d87_l1 = true := checkDesubChildren_cons_of d93_ok d87_l2_ok
private def d94_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d94_tl_ok : checkDesubChildren certSigmaS1Tbl h86_st (A0.setS 0 0) 1 F 4 d94_tl = true := rfl
private def d95 : DesubTree := (DG 0 1)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl h86_st ((A0.setS 0 0).setP 1 3) d95 = true := rfl
private def d94_l3 : List DesubTree := d95 :: d94_tl
private theorem d94_l3_ok : checkDesubChildren certSigmaS1Tbl h86_st (A0.setS 0 0) 1 F 3 d94_l3 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d96 : DesubTree := (DG 0 1)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h86_st ((A0.setS 0 0).setP 1 2) d96 = true := rfl
private def d94_l2 : List DesubTree := d96 :: d94_l3
private theorem d94_l2_ok : checkDesubChildren certSigmaS1Tbl h86_st (A0.setS 0 0) 1 F 2 d94_l2 = true := checkDesubChildren_cons_of d96_ok d94_l3_ok
private def d97 : DesubTree := (DG 0 1)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h86_st ((A0.setS 0 0).setP 1 1) d97 = true := rfl
private def d94_l1 : List DesubTree := d97 :: d94_l2
private theorem d94_l1_ok : checkDesubChildren certSigmaS1Tbl h86_st (A0.setS 0 0) 1 F 1 d94_l1 = true := checkDesubChildren_cons_of d97_ok d94_l2_ok
private def d98 : DesubTree := (DG 0 1)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h86_st ((A0.setS 0 0).setP 1 0) d98 = true := rfl
private def d94_l0 : List DesubTree := d98 :: d94_l1
private theorem d94_l0_ok : checkDesubChildren certSigmaS1Tbl h86_st (A0.setS 0 0) 1 F 0 d94_l0 = true := checkDesubChildren_cons_of d98_ok d94_l1_ok
private def d94 : DesubTree := BP 1 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 0) d94 = true := checkDesubTree_branchP_of rfl d94_l0_ok
private def d87_l0 : List DesubTree := d94 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 0 d87_l0 = true := checkDesubChildren_cons_of d94_ok d87_l1_ok
private def d87 : DesubTree := BS 0 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h86_st A0 d87 = true := checkDesubTree_branchS_of rfl d87_l0_ok
private def h86 : HereWit := HD d87
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,T,F,F,T,F,F] h86 = true := checkHereWit_deadDesub_of (st' := h86_st) rfl d87_ok
private def t99 : ShortTree := (SL (DF 2))
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,T,F,F,T,F,F] t99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,T,F,F,T,F,F] t100 = true := rfl
private def t85 : ShortTree := SN (some h86) t99 t100
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,T,F,F,T,F,F] t85 = true := checkShortTree_node_of h86_ok t99_ok t100_ok
private def h102_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d103_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d103_tl_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 7 d103_tl = true := rfl
private def d104 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 6) d104 = true := rfl
private def d103_l6 : List DesubTree := d104 :: d103_tl
private theorem d103_l6_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 6 d103_l6 = true := checkDesubChildren_cons_of d104_ok d103_tl_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 5) d105 = true := rfl
private def d103_l5 : List DesubTree := d105 :: d103_l6
private theorem d103_l5_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 5 d103_l5 = true := checkDesubChildren_cons_of d105_ok d103_l6_ok
private def d106 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 4) d106 = true := rfl
private def d103_l4 : List DesubTree := d106 :: d103_l5
private theorem d103_l4_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 4 d103_l4 = true := checkDesubChildren_cons_of d106_ok d103_l5_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 3) d107 = true := rfl
private def d103_l3 : List DesubTree := d107 :: d103_l4
private theorem d103_l3_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 3 d103_l3 = true := checkDesubChildren_cons_of d107_ok d103_l4_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 2) d108 = true := rfl
private def d103_l2 : List DesubTree := d108 :: d103_l3
private theorem d103_l2_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 2 d103_l2 = true := checkDesubChildren_cons_of d108_ok d103_l3_ok
private def d109 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 1) d109 = true := rfl
private def d103_l1 : List DesubTree := d109 :: d103_l2
private theorem d103_l1_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 1 d103_l1 = true := checkDesubChildren_cons_of d109_ok d103_l2_ok
private def d110_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl h102_st (A0.setS 0 0) 1 F 4 d110_tl = true := rfl
private def d111 : DesubTree := (DG 0 1)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h102_st ((A0.setS 0 0).setP 1 3) d111 = true := rfl
private def d110_l3 : List DesubTree := d111 :: d110_tl
private theorem d110_l3_ok : checkDesubChildren certSigmaS1Tbl h102_st (A0.setS 0 0) 1 F 3 d110_l3 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DG 0 1)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h102_st ((A0.setS 0 0).setP 1 2) d112 = true := rfl
private def d110_l2 : List DesubTree := d112 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl h102_st (A0.setS 0 0) 1 F 2 d110_l2 = true := checkDesubChildren_cons_of d112_ok d110_l3_ok
private def d113 : DesubTree := (DG 0 1)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h102_st ((A0.setS 0 0).setP 1 1) d113 = true := rfl
private def d110_l1 : List DesubTree := d113 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl h102_st (A0.setS 0 0) 1 F 1 d110_l1 = true := checkDesubChildren_cons_of d113_ok d110_l2_ok
private def d114 : DesubTree := (DG 0 1)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h102_st ((A0.setS 0 0).setP 1 0) d114 = true := rfl
private def d110_l0 : List DesubTree := d114 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl h102_st (A0.setS 0 0) 1 F 0 d110_l0 = true := checkDesubChildren_cons_of d114_ok d110_l1_ok
private def d110 : DesubTree := BP 1 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 0) d110 = true := checkDesubTree_branchP_of rfl d110_l0_ok
private def d103_l0 : List DesubTree := d110 :: d103_l1
private theorem d103_l0_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 0 d103_l0 = true := checkDesubChildren_cons_of d110_ok d103_l1_ok
private def d103 : DesubTree := BS 0 d103_l0
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h102_st A0 d103 = true := checkDesubTree_branchS_of rfl d103_l0_ok
private def h102 : HereWit := HD d103
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,T,F,F,T,F,F] h102 = true := checkHereWit_deadDesub_of (st' := h102_st) rfl d103_ok
private def t115 : ShortTree := (SL (DF 2))
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,T,F,F,T,F,F] t115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,T,F,F,T,F,F] t116 = true := rfl
private def t101 : ShortTree := SN (some h102) t115 t116
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,T,F,F,T,F,F] t101 = true := checkShortTree_node_of h102_ok t115_ok t116_ok
private def t71 : ShortTree := SN (some h72) t85 t101
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,T,F,F,T,F,F] t71 = true := checkShortTree_node_of h72_ok t85_ok t101_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,F] t117 = true := rfl
private def t54 : ShortTree := SN (some h55) t68 t117
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,F] t54 = true := checkShortTree_node_of h55_ok t68_ok t117_ok
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,F] t118 = true := rfl
private def t40 : ShortTree := SN (some h41) t54 t118
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,F] t40 = true := checkShortTree_node_of h41_ok t54_ok t118_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,F] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F] t119 = true := rfl
private def t20 : ShortTree := SN (some h21) t34 t119
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F] t20 = true := checkShortTree_node_of h21_ok t34_ok t119_ok
private def h121_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T]] [T] [])] 7)
private def d122_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 7 d122_tl = true := rfl
private def d123 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 6) d123 = true := rfl
private def d122_l6 : List DesubTree := d123 :: d122_tl
private theorem d122_l6_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 6 d122_l6 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d124 : DesubTree := (DL 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 5) d124 = true := rfl
private def d122_l5 : List DesubTree := d124 :: d122_l6
private theorem d122_l5_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 5 d122_l5 = true := checkDesubChildren_cons_of d124_ok d122_l6_ok
private def d125 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 4) d125 = true := rfl
private def d122_l4 : List DesubTree := d125 :: d122_l5
private theorem d122_l4_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 4 d122_l4 = true := checkDesubChildren_cons_of d125_ok d122_l5_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 3) d126 = true := rfl
private def d122_l3 : List DesubTree := d126 :: d122_l4
private theorem d122_l3_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 3 d122_l3 = true := checkDesubChildren_cons_of d126_ok d122_l4_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 2) d127 = true := rfl
private def d122_l2 : List DesubTree := d127 :: d122_l3
private theorem d122_l2_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 2 d122_l2 = true := checkDesubChildren_cons_of d127_ok d122_l3_ok
private def d128 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 1) d128 = true := rfl
private def d122_l1 : List DesubTree := d128 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 1 d122_l1 = true := checkDesubChildren_cons_of d128_ok d122_l2_ok
private def d129_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d129_tl_ok : checkDesubChildren certSigmaS1Tbl h121_st (A0.setS 0 0) 1 F 4 d129_tl = true := rfl
private def d130 : DesubTree := (DG 0 1)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h121_st ((A0.setS 0 0).setP 1 3) d130 = true := rfl
private def d129_l3 : List DesubTree := d130 :: d129_tl
private theorem d129_l3_ok : checkDesubChildren certSigmaS1Tbl h121_st (A0.setS 0 0) 1 F 3 d129_l3 = true := checkDesubChildren_cons_of d130_ok d129_tl_ok
private def d131 : DesubTree := (DG 0 1)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h121_st ((A0.setS 0 0).setP 1 2) d131 = true := rfl
private def d129_l2 : List DesubTree := d131 :: d129_l3
private theorem d129_l2_ok : checkDesubChildren certSigmaS1Tbl h121_st (A0.setS 0 0) 1 F 2 d129_l2 = true := checkDesubChildren_cons_of d131_ok d129_l3_ok
private def d132 : DesubTree := (DG 0 1)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h121_st ((A0.setS 0 0).setP 1 1) d132 = true := rfl
private def d129_l1 : List DesubTree := d132 :: d129_l2
private theorem d129_l1_ok : checkDesubChildren certSigmaS1Tbl h121_st (A0.setS 0 0) 1 F 1 d129_l1 = true := checkDesubChildren_cons_of d132_ok d129_l2_ok
private def d133 : DesubTree := (DG 0 1)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h121_st ((A0.setS 0 0).setP 1 0) d133 = true := rfl
private def d129_l0 : List DesubTree := d133 :: d129_l1
private theorem d129_l0_ok : checkDesubChildren certSigmaS1Tbl h121_st (A0.setS 0 0) 1 F 0 d129_l0 = true := checkDesubChildren_cons_of d133_ok d129_l1_ok
private def d129 : DesubTree := BP 1 d129_l0
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setS 0 0) d129 = true := checkDesubTree_branchP_of rfl d129_l0_ok
private def d122_l0 : List DesubTree := d129 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 T 0 d122_l0 = true := checkDesubChildren_cons_of d129_ok d122_l1_ok
private def d122 : DesubTree := BS 0 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h121_st A0 d122 = true := checkDesubTree_branchS_of rfl d122_l0_ok
private def h121 : HereWit := HD d122
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F] h121 = true := checkHereWit_deadDesub_of (st' := h121_st) rfl d122_ok
private def h135_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T]] [T] [])] 7)
private def d136_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d136_tl_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 7 d136_tl = true := rfl
private def d137 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 6) d137 = true := rfl
private def d136_l6 : List DesubTree := d137 :: d136_tl
private theorem d136_l6_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 6 d136_l6 = true := checkDesubChildren_cons_of d137_ok d136_tl_ok
private def d138 : DesubTree := (DL 0)
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 5) d138 = true := rfl
private def d136_l5 : List DesubTree := d138 :: d136_l6
private theorem d136_l5_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 5 d136_l5 = true := checkDesubChildren_cons_of d138_ok d136_l6_ok
private def d139 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 4) d139 = true := rfl
private def d136_l4 : List DesubTree := d139 :: d136_l5
private theorem d136_l4_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 4 d136_l4 = true := checkDesubChildren_cons_of d139_ok d136_l5_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 3) d140 = true := rfl
private def d136_l3 : List DesubTree := d140 :: d136_l4
private theorem d136_l3_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 3 d136_l3 = true := checkDesubChildren_cons_of d140_ok d136_l4_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 2) d141 = true := rfl
private def d136_l2 : List DesubTree := d141 :: d136_l3
private theorem d136_l2_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 2 d136_l2 = true := checkDesubChildren_cons_of d141_ok d136_l3_ok
private def d142 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 1) d142 = true := rfl
private def d136_l1 : List DesubTree := d142 :: d136_l2
private theorem d136_l1_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 1 d136_l1 = true := checkDesubChildren_cons_of d142_ok d136_l2_ok
private def d143_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d143_tl_ok : checkDesubChildren certSigmaS1Tbl h135_st (A0.setS 0 0) 1 F 4 d143_tl = true := rfl
private def d144 : DesubTree := (DG 0 1)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h135_st ((A0.setS 0 0).setP 1 3) d144 = true := rfl
private def d143_l3 : List DesubTree := d144 :: d143_tl
private theorem d143_l3_ok : checkDesubChildren certSigmaS1Tbl h135_st (A0.setS 0 0) 1 F 3 d143_l3 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d145 : DesubTree := (DG 0 1)
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h135_st ((A0.setS 0 0).setP 1 2) d145 = true := rfl
private def d143_l2 : List DesubTree := d145 :: d143_l3
private theorem d143_l2_ok : checkDesubChildren certSigmaS1Tbl h135_st (A0.setS 0 0) 1 F 2 d143_l2 = true := checkDesubChildren_cons_of d145_ok d143_l3_ok
private def d146 : DesubTree := (DG 0 1)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h135_st ((A0.setS 0 0).setP 1 1) d146 = true := rfl
private def d143_l1 : List DesubTree := d146 :: d143_l2
private theorem d143_l1_ok : checkDesubChildren certSigmaS1Tbl h135_st (A0.setS 0 0) 1 F 1 d143_l1 = true := checkDesubChildren_cons_of d146_ok d143_l2_ok
private def d147 : DesubTree := (DG 0 1)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h135_st ((A0.setS 0 0).setP 1 0) d147 = true := rfl
private def d143_l0 : List DesubTree := d147 :: d143_l1
private theorem d143_l0_ok : checkDesubChildren certSigmaS1Tbl h135_st (A0.setS 0 0) 1 F 0 d143_l0 = true := checkDesubChildren_cons_of d147_ok d143_l1_ok
private def d143 : DesubTree := BP 1 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h135_st (A0.setS 0 0) d143 = true := checkDesubTree_branchP_of rfl d143_l0_ok
private def d136_l0 : List DesubTree := d143 :: d136_l1
private theorem d136_l0_ok : checkDesubChildren certSigmaS1Tbl h135_st A0 0 T 0 d136_l0 = true := checkDesubChildren_cons_of d143_ok d136_l1_ok
private def d136 : DesubTree := BS 0 d136_l0
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h135_st A0 d136 = true := checkDesubTree_branchS_of rfl d136_l0_ok
private def h135 : HereWit := HD d136
private theorem h135_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F] h135 = true := checkHereWit_deadDesub_of (st' := h135_st) rfl d136_ok
private def h149 : HereWit := (DF 2)
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,T,F,F] h149 = true := rfl
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,T,F,F] t150 = true := rfl
private def h152_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d153_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 7 d153_tl = true := rfl
private def d154 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 6) d154 = true := rfl
private def d153_l6 : List DesubTree := d154 :: d153_tl
private theorem d153_l6_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 6 d153_l6 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 5) d155 = true := rfl
private def d153_l5 : List DesubTree := d155 :: d153_l6
private theorem d153_l5_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 5 d153_l5 = true := checkDesubChildren_cons_of d155_ok d153_l6_ok
private def d156 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 4) d156 = true := rfl
private def d153_l4 : List DesubTree := d156 :: d153_l5
private theorem d153_l4_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 4 d153_l4 = true := checkDesubChildren_cons_of d156_ok d153_l5_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 3) d157 = true := rfl
private def d153_l3 : List DesubTree := d157 :: d153_l4
private theorem d153_l3_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 3 d153_l3 = true := checkDesubChildren_cons_of d157_ok d153_l4_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 2) d158 = true := rfl
private def d153_l2 : List DesubTree := d158 :: d153_l3
private theorem d153_l2_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 2 d153_l2 = true := checkDesubChildren_cons_of d158_ok d153_l3_ok
private def d159 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 1) d159 = true := rfl
private def d153_l1 : List DesubTree := d159 :: d153_l2
private theorem d153_l1_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 1 d153_l1 = true := checkDesubChildren_cons_of d159_ok d153_l2_ok
private def d160_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d160_tl_ok : checkDesubChildren certSigmaS1Tbl h152_st (A0.setS 0 0) 1 F 4 d160_tl = true := rfl
private def d161 : DesubTree := (DG 0 1)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h152_st ((A0.setS 0 0).setP 1 3) d161 = true := rfl
private def d160_l3 : List DesubTree := d161 :: d160_tl
private theorem d160_l3_ok : checkDesubChildren certSigmaS1Tbl h152_st (A0.setS 0 0) 1 F 3 d160_l3 = true := checkDesubChildren_cons_of d161_ok d160_tl_ok
private def d162 : DesubTree := (DG 0 1)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h152_st ((A0.setS 0 0).setP 1 2) d162 = true := rfl
private def d160_l2 : List DesubTree := d162 :: d160_l3
private theorem d160_l2_ok : checkDesubChildren certSigmaS1Tbl h152_st (A0.setS 0 0) 1 F 2 d160_l2 = true := checkDesubChildren_cons_of d162_ok d160_l3_ok
private def d163 : DesubTree := (DG 0 1)
private theorem d163_ok : checkDesubTree certSigmaS1Tbl h152_st ((A0.setS 0 0).setP 1 1) d163 = true := rfl
private def d160_l1 : List DesubTree := d163 :: d160_l2
private theorem d160_l1_ok : checkDesubChildren certSigmaS1Tbl h152_st (A0.setS 0 0) 1 F 1 d160_l1 = true := checkDesubChildren_cons_of d163_ok d160_l2_ok
private def d164 : DesubTree := (DG 0 1)
private theorem d164_ok : checkDesubTree certSigmaS1Tbl h152_st ((A0.setS 0 0).setP 1 0) d164 = true := rfl
private def d160_l0 : List DesubTree := d164 :: d160_l1
private theorem d160_l0_ok : checkDesubChildren certSigmaS1Tbl h152_st (A0.setS 0 0) 1 F 0 d160_l0 = true := checkDesubChildren_cons_of d164_ok d160_l1_ok
private def d160 : DesubTree := BP 1 d160_l0
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h152_st (A0.setS 0 0) d160 = true := checkDesubTree_branchP_of rfl d160_l0_ok
private def d153_l0 : List DesubTree := d160 :: d153_l1
private theorem d153_l0_ok : checkDesubChildren certSigmaS1Tbl h152_st A0 0 T 0 d153_l0 = true := checkDesubChildren_cons_of d160_ok d153_l1_ok
private def d153 : DesubTree := BS 0 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h152_st A0 d153 = true := checkDesubTree_branchS_of rfl d153_l0_ok
private def h152 : HereWit := HD d153
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,T,F,F] h152 = true := checkHereWit_deadDesub_of (st' := h152_st) rfl d153_ok
private def h166_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d167_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 7 d167_tl = true := rfl
private def d168 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 6) d168 = true := rfl
private def d167_l6 : List DesubTree := d168 :: d167_tl
private theorem d167_l6_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 6 d167_l6 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 5) d169 = true := rfl
private def d167_l5 : List DesubTree := d169 :: d167_l6
private theorem d167_l5_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 5 d167_l5 = true := checkDesubChildren_cons_of d169_ok d167_l6_ok
private def d170 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 4) d170 = true := rfl
private def d167_l4 : List DesubTree := d170 :: d167_l5
private theorem d167_l4_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 4 d167_l4 = true := checkDesubChildren_cons_of d170_ok d167_l5_ok
private def d171 : DesubTree := (DL 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 3) d171 = true := rfl
private def d167_l3 : List DesubTree := d171 :: d167_l4
private theorem d167_l3_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 3 d167_l3 = true := checkDesubChildren_cons_of d171_ok d167_l4_ok
private def d172 : DesubTree := (DL 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 2) d172 = true := rfl
private def d167_l2 : List DesubTree := d172 :: d167_l3
private theorem d167_l2_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 2 d167_l2 = true := checkDesubChildren_cons_of d172_ok d167_l3_ok
private def d173 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d173_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 1) d173 = true := rfl
private def d167_l1 : List DesubTree := d173 :: d167_l2
private theorem d167_l1_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 1 d167_l1 = true := checkDesubChildren_cons_of d173_ok d167_l2_ok
private def d174_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d174_tl_ok : checkDesubChildren certSigmaS1Tbl h166_st (A0.setS 0 0) 1 F 4 d174_tl = true := rfl
private def d175 : DesubTree := (DG 0 1)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl h166_st ((A0.setS 0 0).setP 1 3) d175 = true := rfl
private def d174_l3 : List DesubTree := d175 :: d174_tl
private theorem d174_l3_ok : checkDesubChildren certSigmaS1Tbl h166_st (A0.setS 0 0) 1 F 3 d174_l3 = true := checkDesubChildren_cons_of d175_ok d174_tl_ok
private def d176 : DesubTree := (DG 0 1)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl h166_st ((A0.setS 0 0).setP 1 2) d176 = true := rfl
private def d174_l2 : List DesubTree := d176 :: d174_l3
private theorem d174_l2_ok : checkDesubChildren certSigmaS1Tbl h166_st (A0.setS 0 0) 1 F 2 d174_l2 = true := checkDesubChildren_cons_of d176_ok d174_l3_ok
private def d177 : DesubTree := (DG 0 1)
private theorem d177_ok : checkDesubTree certSigmaS1Tbl h166_st ((A0.setS 0 0).setP 1 1) d177 = true := rfl
private def d174_l1 : List DesubTree := d177 :: d174_l2
private theorem d174_l1_ok : checkDesubChildren certSigmaS1Tbl h166_st (A0.setS 0 0) 1 F 1 d174_l1 = true := checkDesubChildren_cons_of d177_ok d174_l2_ok
private def d178 : DesubTree := (DG 0 1)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl h166_st ((A0.setS 0 0).setP 1 0) d178 = true := rfl
private def d174_l0 : List DesubTree := d178 :: d174_l1
private theorem d174_l0_ok : checkDesubChildren certSigmaS1Tbl h166_st (A0.setS 0 0) 1 F 0 d174_l0 = true := checkDesubChildren_cons_of d178_ok d174_l1_ok
private def d174 : DesubTree := BP 1 d174_l0
private theorem d174_ok : checkDesubTree certSigmaS1Tbl h166_st (A0.setS 0 0) d174 = true := checkDesubTree_branchP_of rfl d174_l0_ok
private def d167_l0 : List DesubTree := d174 :: d167_l1
private theorem d167_l0_ok : checkDesubChildren certSigmaS1Tbl h166_st A0 0 T 0 d167_l0 = true := checkDesubChildren_cons_of d174_ok d167_l1_ok
private def d167 : DesubTree := BS 0 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h166_st A0 d167 = true := checkDesubTree_branchS_of rfl d167_l0_ok
private def h166 : HereWit := HD d167
private theorem h166_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,T,F,F] h166 = true := checkHereWit_deadDesub_of (st' := h166_st) rfl d167_ok
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,F,T,T,F,F] h180 = true := rfl
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,F,T,T,F,F] t181 = true := rfl
private def h183 : HereWit := (DF 2)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,F,T,T,F,F] h183 = true := rfl
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,F,T,T,F,F] t184 = true := rfl
private def h186_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d187_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 7 d187_tl = true := rfl
private def d188 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 6) d188 = true := rfl
private def d187_l6 : List DesubTree := d188 :: d187_tl
private theorem d187_l6_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 6 d187_l6 = true := checkDesubChildren_cons_of d188_ok d187_tl_ok
private def d189 : DesubTree := (DL 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 5) d189 = true := rfl
private def d187_l5 : List DesubTree := d189 :: d187_l6
private theorem d187_l5_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 5 d187_l5 = true := checkDesubChildren_cons_of d189_ok d187_l6_ok
private def d190 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 4) d190 = true := rfl
private def d187_l4 : List DesubTree := d190 :: d187_l5
private theorem d187_l4_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 4 d187_l4 = true := checkDesubChildren_cons_of d190_ok d187_l5_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 3) d191 = true := rfl
private def d187_l3 : List DesubTree := d191 :: d187_l4
private theorem d187_l3_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 3 d187_l3 = true := checkDesubChildren_cons_of d191_ok d187_l4_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 2) d192 = true := rfl
private def d187_l2 : List DesubTree := d192 :: d187_l3
private theorem d187_l2_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 2 d187_l2 = true := checkDesubChildren_cons_of d192_ok d187_l3_ok
private def d193 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 1) d193 = true := rfl
private def d187_l1 : List DesubTree := d193 :: d187_l2
private theorem d187_l1_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 1 d187_l1 = true := checkDesubChildren_cons_of d193_ok d187_l2_ok
private def d194_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d194_tl_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setS 0 0) 1 F 4 d194_tl = true := rfl
private def d195 : DesubTree := (DG 0 1)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setS 0 0).setP 1 3) d195 = true := rfl
private def d194_l3 : List DesubTree := d195 :: d194_tl
private theorem d194_l3_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setS 0 0) 1 F 3 d194_l3 = true := checkDesubChildren_cons_of d195_ok d194_tl_ok
private def d196 : DesubTree := (DG 0 1)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setS 0 0).setP 1 2) d196 = true := rfl
private def d194_l2 : List DesubTree := d196 :: d194_l3
private theorem d194_l2_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setS 0 0) 1 F 2 d194_l2 = true := checkDesubChildren_cons_of d196_ok d194_l3_ok
private def d197 : DesubTree := (DG 0 1)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setS 0 0).setP 1 1) d197 = true := rfl
private def d194_l1 : List DesubTree := d197 :: d194_l2
private theorem d194_l1_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setS 0 0) 1 F 1 d194_l1 = true := checkDesubChildren_cons_of d197_ok d194_l2_ok
private def d198 : DesubTree := (DG 0 1)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h186_st ((A0.setS 0 0).setP 1 0) d198 = true := rfl
private def d194_l0 : List DesubTree := d198 :: d194_l1
private theorem d194_l0_ok : checkDesubChildren certSigmaS1Tbl h186_st (A0.setS 0 0) 1 F 0 d194_l0 = true := checkDesubChildren_cons_of d198_ok d194_l1_ok
private def d194 : DesubTree := BP 1 d194_l0
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h186_st (A0.setS 0 0) d194 = true := checkDesubTree_branchP_of rfl d194_l0_ok
private def d187_l0 : List DesubTree := d194 :: d187_l1
private theorem d187_l0_ok : checkDesubChildren certSigmaS1Tbl h186_st A0 0 T 0 d187_l0 = true := checkDesubChildren_cons_of d194_ok d187_l1_ok
private def d187 : DesubTree := BS 0 d187_l0
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h186_st A0 d187 = true := checkDesubTree_branchS_of rfl d187_l0_ok
private def h186 : HereWit := HD d187
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,F,T,T,F,F] h186 = true := checkHereWit_deadDesub_of (st' := h186_st) rfl d187_ok
private def h200_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d201_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 7 d201_tl = true := rfl
private def d202 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 6) d202 = true := rfl
private def d201_l6 : List DesubTree := d202 :: d201_tl
private theorem d201_l6_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 6 d201_l6 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d203 : DesubTree := (DL 0)
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 5) d203 = true := rfl
private def d201_l5 : List DesubTree := d203 :: d201_l6
private theorem d201_l5_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 5 d201_l5 = true := checkDesubChildren_cons_of d203_ok d201_l6_ok
private def d204 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 4) d204 = true := rfl
private def d201_l4 : List DesubTree := d204 :: d201_l5
private theorem d201_l4_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 4 d201_l4 = true := checkDesubChildren_cons_of d204_ok d201_l5_ok
private def d205 : DesubTree := (DL 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 3) d205 = true := rfl
private def d201_l3 : List DesubTree := d205 :: d201_l4
private theorem d201_l3_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 3 d201_l3 = true := checkDesubChildren_cons_of d205_ok d201_l4_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 2) d206 = true := rfl
private def d201_l2 : List DesubTree := d206 :: d201_l3
private theorem d201_l2_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 2 d201_l2 = true := checkDesubChildren_cons_of d206_ok d201_l3_ok
private def d207 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 1) d207 = true := rfl
private def d201_l1 : List DesubTree := d207 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 1 d201_l1 = true := checkDesubChildren_cons_of d207_ok d201_l2_ok
private def d208_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d208_tl_ok : checkDesubChildren certSigmaS1Tbl h200_st (A0.setS 0 0) 1 F 4 d208_tl = true := rfl
private def d209 : DesubTree := (DG 0 1)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h200_st ((A0.setS 0 0).setP 1 3) d209 = true := rfl
private def d208_l3 : List DesubTree := d209 :: d208_tl
private theorem d208_l3_ok : checkDesubChildren certSigmaS1Tbl h200_st (A0.setS 0 0) 1 F 3 d208_l3 = true := checkDesubChildren_cons_of d209_ok d208_tl_ok
private def d210 : DesubTree := (DG 0 1)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h200_st ((A0.setS 0 0).setP 1 2) d210 = true := rfl
private def d208_l2 : List DesubTree := d210 :: d208_l3
private theorem d208_l2_ok : checkDesubChildren certSigmaS1Tbl h200_st (A0.setS 0 0) 1 F 2 d208_l2 = true := checkDesubChildren_cons_of d210_ok d208_l3_ok
private def d211 : DesubTree := (DG 0 1)
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h200_st ((A0.setS 0 0).setP 1 1) d211 = true := rfl
private def d208_l1 : List DesubTree := d211 :: d208_l2
private theorem d208_l1_ok : checkDesubChildren certSigmaS1Tbl h200_st (A0.setS 0 0) 1 F 1 d208_l1 = true := checkDesubChildren_cons_of d211_ok d208_l2_ok
private def d212 : DesubTree := (DG 0 1)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h200_st ((A0.setS 0 0).setP 1 0) d212 = true := rfl
private def d208_l0 : List DesubTree := d212 :: d208_l1
private theorem d208_l0_ok : checkDesubChildren certSigmaS1Tbl h200_st (A0.setS 0 0) 1 F 0 d208_l0 = true := checkDesubChildren_cons_of d212_ok d208_l1_ok
private def d208 : DesubTree := BP 1 d208_l0
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h200_st (A0.setS 0 0) d208 = true := checkDesubTree_branchP_of rfl d208_l0_ok
private def d201_l0 : List DesubTree := d208 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS1Tbl h200_st A0 0 T 0 d201_l0 = true := checkDesubChildren_cons_of d208_ok d201_l1_ok
private def d201 : DesubTree := BS 0 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS1Tbl h200_st A0 d201 = true := checkDesubTree_branchS_of rfl d201_l0_ok
private def h200 : HereWit := HD d201
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,F,T,T,F,F] h200 = true := checkHereWit_deadDesub_of (st' := h200_st) rfl d201_ok
private def t199 : ShortTree := SL h200
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t199 = true := checkShortTree_leaf_of rfl h200_ok
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t213 = true := rfl
private def t185 : ShortTree := SN (some h186) t199 t213
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,F,T,T,F,F] t185 = true := checkShortTree_node_of h186_ok t199_ok t213_ok
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,F,T,T,F,F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,T,F,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,T,F,F] t214 = true := rfl
private def t165 : ShortTree := SN (some h166) t179 t214
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,T,F,F] t165 = true := checkShortTree_node_of h166_ok t179_ok t214_ok
private def h216_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d217_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d217_tl_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 7 d217_tl = true := rfl
private def d218 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d218_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 6) d218 = true := rfl
private def d217_l6 : List DesubTree := d218 :: d217_tl
private theorem d217_l6_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 6 d217_l6 = true := checkDesubChildren_cons_of d218_ok d217_tl_ok
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 5) d219 = true := rfl
private def d217_l5 : List DesubTree := d219 :: d217_l6
private theorem d217_l5_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 5 d217_l5 = true := checkDesubChildren_cons_of d219_ok d217_l6_ok
private def d220 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d220_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 4) d220 = true := rfl
private def d217_l4 : List DesubTree := d220 :: d217_l5
private theorem d217_l4_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 4 d217_l4 = true := checkDesubChildren_cons_of d220_ok d217_l5_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 3) d221 = true := rfl
private def d217_l3 : List DesubTree := d221 :: d217_l4
private theorem d217_l3_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 3 d217_l3 = true := checkDesubChildren_cons_of d221_ok d217_l4_ok
private def d222 : DesubTree := (DL 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 2) d222 = true := rfl
private def d217_l2 : List DesubTree := d222 :: d217_l3
private theorem d217_l2_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 2 d217_l2 = true := checkDesubChildren_cons_of d222_ok d217_l3_ok
private def d223 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d223_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 1) d223 = true := rfl
private def d217_l1 : List DesubTree := d223 :: d217_l2
private theorem d217_l1_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 1 d217_l1 = true := checkDesubChildren_cons_of d223_ok d217_l2_ok
private def d224_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d224_tl_ok : checkDesubChildren certSigmaS1Tbl h216_st (A0.setS 0 0) 1 F 4 d224_tl = true := rfl
private def d225 : DesubTree := (DG 0 1)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl h216_st ((A0.setS 0 0).setP 1 3) d225 = true := rfl
private def d224_l3 : List DesubTree := d225 :: d224_tl
private theorem d224_l3_ok : checkDesubChildren certSigmaS1Tbl h216_st (A0.setS 0 0) 1 F 3 d224_l3 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d226 : DesubTree := (DG 0 1)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl h216_st ((A0.setS 0 0).setP 1 2) d226 = true := rfl
private def d224_l2 : List DesubTree := d226 :: d224_l3
private theorem d224_l2_ok : checkDesubChildren certSigmaS1Tbl h216_st (A0.setS 0 0) 1 F 2 d224_l2 = true := checkDesubChildren_cons_of d226_ok d224_l3_ok
private def d227 : DesubTree := (DG 0 1)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h216_st ((A0.setS 0 0).setP 1 1) d227 = true := rfl
private def d224_l1 : List DesubTree := d227 :: d224_l2
private theorem d224_l1_ok : checkDesubChildren certSigmaS1Tbl h216_st (A0.setS 0 0) 1 F 1 d224_l1 = true := checkDesubChildren_cons_of d227_ok d224_l2_ok
private def d228 : DesubTree := (DG 0 1)
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h216_st ((A0.setS 0 0).setP 1 0) d228 = true := rfl
private def d224_l0 : List DesubTree := d228 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS1Tbl h216_st (A0.setS 0 0) 1 F 0 d224_l0 = true := checkDesubChildren_cons_of d228_ok d224_l1_ok
private def d224 : DesubTree := BP 1 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS1Tbl h216_st (A0.setS 0 0) d224 = true := checkDesubTree_branchP_of rfl d224_l0_ok
private def d217_l0 : List DesubTree := d224 :: d217_l1
private theorem d217_l0_ok : checkDesubChildren certSigmaS1Tbl h216_st A0 0 T 0 d217_l0 = true := checkDesubChildren_cons_of d224_ok d217_l1_ok
private def d217 : DesubTree := BS 0 d217_l0
private theorem d217_ok : checkDesubTree certSigmaS1Tbl h216_st A0 d217 = true := checkDesubTree_branchS_of rfl d217_l0_ok
private def h216 : HereWit := HD d217
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,T,F,F] h216 = true := checkHereWit_deadDesub_of (st' := h216_st) rfl d217_ok
private def h230 : HereWit := (DF 2)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,T,F,F] h230 = true := rfl
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,T,F,F] t231 = true := rfl
private def h233_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d234_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d234_tl_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 7 d234_tl = true := rfl
private def d235 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 6) d235 = true := rfl
private def d234_l6 : List DesubTree := d235 :: d234_tl
private theorem d234_l6_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 6 d234_l6 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 5) d236 = true := rfl
private def d234_l5 : List DesubTree := d236 :: d234_l6
private theorem d234_l5_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 5 d234_l5 = true := checkDesubChildren_cons_of d236_ok d234_l6_ok
private def d237 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 4) d237 = true := rfl
private def d234_l4 : List DesubTree := d237 :: d234_l5
private theorem d234_l4_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 4 d234_l4 = true := checkDesubChildren_cons_of d237_ok d234_l5_ok
private def d238 : DesubTree := (DL 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 3) d238 = true := rfl
private def d234_l3 : List DesubTree := d238 :: d234_l4
private theorem d234_l3_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 3 d234_l3 = true := checkDesubChildren_cons_of d238_ok d234_l4_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 2) d239 = true := rfl
private def d234_l2 : List DesubTree := d239 :: d234_l3
private theorem d234_l2_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 2 d234_l2 = true := checkDesubChildren_cons_of d239_ok d234_l3_ok
private def d240 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d240_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 1) d240 = true := rfl
private def d234_l1 : List DesubTree := d240 :: d234_l2
private theorem d234_l1_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 1 d234_l1 = true := checkDesubChildren_cons_of d240_ok d234_l2_ok
private def d241_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d241_tl_ok : checkDesubChildren certSigmaS1Tbl h233_st (A0.setS 0 0) 1 F 4 d241_tl = true := rfl
private def d242 : DesubTree := (DG 0 1)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h233_st ((A0.setS 0 0).setP 1 3) d242 = true := rfl
private def d241_l3 : List DesubTree := d242 :: d241_tl
private theorem d241_l3_ok : checkDesubChildren certSigmaS1Tbl h233_st (A0.setS 0 0) 1 F 3 d241_l3 = true := checkDesubChildren_cons_of d242_ok d241_tl_ok
private def d243 : DesubTree := (DG 0 1)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h233_st ((A0.setS 0 0).setP 1 2) d243 = true := rfl
private def d241_l2 : List DesubTree := d243 :: d241_l3
private theorem d241_l2_ok : checkDesubChildren certSigmaS1Tbl h233_st (A0.setS 0 0) 1 F 2 d241_l2 = true := checkDesubChildren_cons_of d243_ok d241_l3_ok
private def d244 : DesubTree := (DG 0 1)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h233_st ((A0.setS 0 0).setP 1 1) d244 = true := rfl
private def d241_l1 : List DesubTree := d244 :: d241_l2
private theorem d241_l1_ok : checkDesubChildren certSigmaS1Tbl h233_st (A0.setS 0 0) 1 F 1 d241_l1 = true := checkDesubChildren_cons_of d244_ok d241_l2_ok
private def d245 : DesubTree := (DG 0 1)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h233_st ((A0.setS 0 0).setP 1 0) d245 = true := rfl
private def d241_l0 : List DesubTree := d245 :: d241_l1
private theorem d241_l0_ok : checkDesubChildren certSigmaS1Tbl h233_st (A0.setS 0 0) 1 F 0 d241_l0 = true := checkDesubChildren_cons_of d245_ok d241_l1_ok
private def d241 : DesubTree := BP 1 d241_l0
private theorem d241_ok : checkDesubTree certSigmaS1Tbl h233_st (A0.setS 0 0) d241 = true := checkDesubTree_branchP_of rfl d241_l0_ok
private def d234_l0 : List DesubTree := d241 :: d234_l1
private theorem d234_l0_ok : checkDesubChildren certSigmaS1Tbl h233_st A0 0 T 0 d234_l0 = true := checkDesubChildren_cons_of d241_ok d234_l1_ok
private def d234 : DesubTree := BS 0 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h233_st A0 d234 = true := checkDesubTree_branchS_of rfl d234_l0_ok
private def h233 : HereWit := HD d234
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F,T,T,F,F] h233 = true := checkHereWit_deadDesub_of (st' := h233_st) rfl d234_ok
private def h247_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d248_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 7 d248_tl = true := rfl
private def d249 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 6) d249 = true := rfl
private def d248_l6 : List DesubTree := d249 :: d248_tl
private theorem d248_l6_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 6 d248_l6 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d250 : DesubTree := (DL 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 5) d250 = true := rfl
private def d248_l5 : List DesubTree := d250 :: d248_l6
private theorem d248_l5_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 5 d248_l5 = true := checkDesubChildren_cons_of d250_ok d248_l6_ok
private def d251 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 4) d251 = true := rfl
private def d248_l4 : List DesubTree := d251 :: d248_l5
private theorem d248_l4_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 4 d248_l4 = true := checkDesubChildren_cons_of d251_ok d248_l5_ok
private def d252 : DesubTree := (DL 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 3) d252 = true := rfl
private def d248_l3 : List DesubTree := d252 :: d248_l4
private theorem d248_l3_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 3 d248_l3 = true := checkDesubChildren_cons_of d252_ok d248_l4_ok
private def d253 : DesubTree := (DL 0)
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 2) d253 = true := rfl
private def d248_l2 : List DesubTree := d253 :: d248_l3
private theorem d248_l2_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 2 d248_l2 = true := checkDesubChildren_cons_of d253_ok d248_l3_ok
private def d254 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 1) d254 = true := rfl
private def d248_l1 : List DesubTree := d254 :: d248_l2
private theorem d248_l1_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 1 d248_l1 = true := checkDesubChildren_cons_of d254_ok d248_l2_ok
private def d255_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d255_tl_ok : checkDesubChildren certSigmaS1Tbl h247_st (A0.setS 0 0) 1 F 4 d255_tl = true := rfl
private def d256 : DesubTree := (DG 0 1)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h247_st ((A0.setS 0 0).setP 1 3) d256 = true := rfl
private def d255_l3 : List DesubTree := d256 :: d255_tl
private theorem d255_l3_ok : checkDesubChildren certSigmaS1Tbl h247_st (A0.setS 0 0) 1 F 3 d255_l3 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (DG 0 1)
private theorem d257_ok : checkDesubTree certSigmaS1Tbl h247_st ((A0.setS 0 0).setP 1 2) d257 = true := rfl
private def d255_l2 : List DesubTree := d257 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS1Tbl h247_st (A0.setS 0 0) 1 F 2 d255_l2 = true := checkDesubChildren_cons_of d257_ok d255_l3_ok
private def d258 : DesubTree := (DG 0 1)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h247_st ((A0.setS 0 0).setP 1 1) d258 = true := rfl
private def d255_l1 : List DesubTree := d258 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS1Tbl h247_st (A0.setS 0 0) 1 F 1 d255_l1 = true := checkDesubChildren_cons_of d258_ok d255_l2_ok
private def d259 : DesubTree := (DG 0 1)
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h247_st ((A0.setS 0 0).setP 1 0) d259 = true := rfl
private def d255_l0 : List DesubTree := d259 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS1Tbl h247_st (A0.setS 0 0) 1 F 0 d255_l0 = true := checkDesubChildren_cons_of d259_ok d255_l1_ok
private def d255 : DesubTree := BP 1 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS1Tbl h247_st (A0.setS 0 0) d255 = true := checkDesubTree_branchP_of rfl d255_l0_ok
private def d248_l0 : List DesubTree := d255 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS1Tbl h247_st A0 0 T 0 d248_l0 = true := checkDesubChildren_cons_of d255_ok d248_l1_ok
private def d248 : DesubTree := BS 0 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h247_st A0 d248 = true := checkDesubTree_branchS_of rfl d248_l0_ok
private def h247 : HereWit := HD d248
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T,T,F,F,T,T,F,F] h247 = true := checkHereWit_deadDesub_of (st' := h247_st) rfl d248_ok
private def t260 : ShortTree := (SL (DF 2))
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T,T,F,F,T,T,F,F] t260 = true := rfl
private def t261 : ShortTree := PF
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T,T,F,F,T,T,F,F] t261 = true := rfl
private def t246 : ShortTree := SN (some h247) t260 t261
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T,T,F,F,T,T,F,F] t246 = true := checkShortTree_node_of h247_ok t260_ok t261_ok
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T,T,F,F,T,T,F,F] t262 = true := rfl
private def t232 : ShortTree := SN (some h233) t246 t262
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,T,F,F] t232 = true := checkShortTree_node_of h233_ok t246_ok t262_ok
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,T,F,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,T,F,F] t263 = true := rfl
private def t215 : ShortTree := SN (some h216) t229 t263
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,T,F,F] t215 = true := checkShortTree_node_of h216_ok t229_ok t263_ok
private def t151 : ShortTree := SN (some h152) t165 t215
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,T,F,F] t151 = true := checkShortTree_node_of h152_ok t165_ok t215_ok
private def t148 : ShortTree := SN (some h149) t150 t151
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F] t148 = true := checkShortTree_node_of h149_ok t150_ok t151_ok
private def h265_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d266_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 7 d266_tl = true := rfl
private def d267 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 6) d267 = true := rfl
private def d266_l6 : List DesubTree := d267 :: d266_tl
private theorem d266_l6_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 6 d266_l6 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 5) d268 = true := rfl
private def d266_l5 : List DesubTree := d268 :: d266_l6
private theorem d266_l5_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 5 d266_l5 = true := checkDesubChildren_cons_of d268_ok d266_l6_ok
private def d269 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d269_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 4) d269 = true := rfl
private def d266_l4 : List DesubTree := d269 :: d266_l5
private theorem d266_l4_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 4 d266_l4 = true := checkDesubChildren_cons_of d269_ok d266_l5_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 3) d270 = true := rfl
private def d266_l3 : List DesubTree := d270 :: d266_l4
private theorem d266_l3_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 3 d266_l3 = true := checkDesubChildren_cons_of d270_ok d266_l4_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 2) d271 = true := rfl
private def d266_l2 : List DesubTree := d271 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 2 d266_l2 = true := checkDesubChildren_cons_of d271_ok d266_l3_ok
private def d272 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d272_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 1) d272 = true := rfl
private def d266_l1 : List DesubTree := d272 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 1 d266_l1 = true := checkDesubChildren_cons_of d272_ok d266_l2_ok
private def d273_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d273_tl_ok : checkDesubChildren certSigmaS1Tbl h265_st (A0.setS 0 0) 1 F 4 d273_tl = true := rfl
private def d274 : DesubTree := (DG 0 1)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h265_st ((A0.setS 0 0).setP 1 3) d274 = true := rfl
private def d273_l3 : List DesubTree := d274 :: d273_tl
private theorem d273_l3_ok : checkDesubChildren certSigmaS1Tbl h265_st (A0.setS 0 0) 1 F 3 d273_l3 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d275 : DesubTree := (DG 0 1)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h265_st ((A0.setS 0 0).setP 1 2) d275 = true := rfl
private def d273_l2 : List DesubTree := d275 :: d273_l3
private theorem d273_l2_ok : checkDesubChildren certSigmaS1Tbl h265_st (A0.setS 0 0) 1 F 2 d273_l2 = true := checkDesubChildren_cons_of d275_ok d273_l3_ok
private def d276 : DesubTree := (DG 0 1)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h265_st ((A0.setS 0 0).setP 1 1) d276 = true := rfl
private def d273_l1 : List DesubTree := d276 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS1Tbl h265_st (A0.setS 0 0) 1 F 1 d273_l1 = true := checkDesubChildren_cons_of d276_ok d273_l2_ok
private def d277 : DesubTree := (DG 0 1)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl h265_st ((A0.setS 0 0).setP 1 0) d277 = true := rfl
private def d273_l0 : List DesubTree := d277 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS1Tbl h265_st (A0.setS 0 0) 1 F 0 d273_l0 = true := checkDesubChildren_cons_of d277_ok d273_l1_ok
private def d273 : DesubTree := BP 1 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS1Tbl h265_st (A0.setS 0 0) d273 = true := checkDesubTree_branchP_of rfl d273_l0_ok
private def d266_l0 : List DesubTree := d273 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS1Tbl h265_st A0 0 T 0 d266_l0 = true := checkDesubChildren_cons_of d273_ok d266_l1_ok
private def d266 : DesubTree := BS 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h265_st A0 d266 = true := checkDesubTree_branchS_of rfl d266_l0_ok
private def h265 : HereWit := HD d266
private theorem h265_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F] h265 = true := checkHereWit_deadDesub_of (st' := h265_st) rfl d266_ok
private def h279_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d280_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d280_tl_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 7 d280_tl = true := rfl
private def d281 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 6) d281 = true := rfl
private def d280_l6 : List DesubTree := d281 :: d280_tl
private theorem d280_l6_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 6 d280_l6 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d282 : DesubTree := (DL 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 5) d282 = true := rfl
private def d280_l5 : List DesubTree := d282 :: d280_l6
private theorem d280_l5_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 5 d280_l5 = true := checkDesubChildren_cons_of d282_ok d280_l6_ok
private def d283 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d283_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 4) d283 = true := rfl
private def d280_l4 : List DesubTree := d283 :: d280_l5
private theorem d280_l4_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 4 d280_l4 = true := checkDesubChildren_cons_of d283_ok d280_l5_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 3) d284 = true := rfl
private def d280_l3 : List DesubTree := d284 :: d280_l4
private theorem d280_l3_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 3 d280_l3 = true := checkDesubChildren_cons_of d284_ok d280_l4_ok
private def d285 : DesubTree := (DL 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 2) d285 = true := rfl
private def d280_l2 : List DesubTree := d285 :: d280_l3
private theorem d280_l2_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 2 d280_l2 = true := checkDesubChildren_cons_of d285_ok d280_l3_ok
private def d286 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 1) d286 = true := rfl
private def d280_l1 : List DesubTree := d286 :: d280_l2
private theorem d280_l1_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 1 d280_l1 = true := checkDesubChildren_cons_of d286_ok d280_l2_ok
private def d287_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl h279_st (A0.setS 0 0) 1 F 4 d287_tl = true := rfl
private def d288 : DesubTree := (DG 0 1)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h279_st ((A0.setS 0 0).setP 1 3) d288 = true := rfl
private def d287_l3 : List DesubTree := d288 :: d287_tl
private theorem d287_l3_ok : checkDesubChildren certSigmaS1Tbl h279_st (A0.setS 0 0) 1 F 3 d287_l3 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DG 0 1)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h279_st ((A0.setS 0 0).setP 1 2) d289 = true := rfl
private def d287_l2 : List DesubTree := d289 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS1Tbl h279_st (A0.setS 0 0) 1 F 2 d287_l2 = true := checkDesubChildren_cons_of d289_ok d287_l3_ok
private def d290 : DesubTree := (DG 0 1)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h279_st ((A0.setS 0 0).setP 1 1) d290 = true := rfl
private def d287_l1 : List DesubTree := d290 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS1Tbl h279_st (A0.setS 0 0) 1 F 1 d287_l1 = true := checkDesubChildren_cons_of d290_ok d287_l2_ok
private def d291 : DesubTree := (DG 0 1)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h279_st ((A0.setS 0 0).setP 1 0) d291 = true := rfl
private def d287_l0 : List DesubTree := d291 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl h279_st (A0.setS 0 0) 1 F 0 d287_l0 = true := checkDesubChildren_cons_of d291_ok d287_l1_ok
private def d287 : DesubTree := BP 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h279_st (A0.setS 0 0) d287 = true := checkDesubTree_branchP_of rfl d287_l0_ok
private def d280_l0 : List DesubTree := d287 :: d280_l1
private theorem d280_l0_ok : checkDesubChildren certSigmaS1Tbl h279_st A0 0 T 0 d280_l0 = true := checkDesubChildren_cons_of d287_ok d280_l1_ok
private def d280 : DesubTree := BS 0 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS1Tbl h279_st A0 d280 = true := checkDesubTree_branchS_of rfl d280_l0_ok
private def h279 : HereWit := HD d280
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T,T,F,F] h279 = true := checkHereWit_deadDesub_of (st' := h279_st) rfl d280_ok
private def h293 : HereWit := (DF 2)
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,T,T,F,F] h293 = true := rfl
private def t294 : ShortTree := PF
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,T,T,F,F] t294 = true := rfl
private def h296_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d297_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d297_tl_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 7 d297_tl = true := rfl
private def d298 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d298_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 6) d298 = true := rfl
private def d297_l6 : List DesubTree := d298 :: d297_tl
private theorem d297_l6_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 6 d297_l6 = true := checkDesubChildren_cons_of d298_ok d297_tl_ok
private def d299 : DesubTree := (DL 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 5) d299 = true := rfl
private def d297_l5 : List DesubTree := d299 :: d297_l6
private theorem d297_l5_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 5 d297_l5 = true := checkDesubChildren_cons_of d299_ok d297_l6_ok
private def d300 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d300_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 4) d300 = true := rfl
private def d297_l4 : List DesubTree := d300 :: d297_l5
private theorem d297_l4_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 4 d297_l4 = true := checkDesubChildren_cons_of d300_ok d297_l5_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 3) d301 = true := rfl
private def d297_l3 : List DesubTree := d301 :: d297_l4
private theorem d297_l3_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 3 d297_l3 = true := checkDesubChildren_cons_of d301_ok d297_l4_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 2) d302 = true := rfl
private def d297_l2 : List DesubTree := d302 :: d297_l3
private theorem d297_l2_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 2 d297_l2 = true := checkDesubChildren_cons_of d302_ok d297_l3_ok
private def d303 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 1) d303 = true := rfl
private def d297_l1 : List DesubTree := d303 :: d297_l2
private theorem d297_l1_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 1 d297_l1 = true := checkDesubChildren_cons_of d303_ok d297_l2_ok
private def d304_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d304_tl_ok : checkDesubChildren certSigmaS1Tbl h296_st (A0.setS 0 0) 1 F 4 d304_tl = true := rfl
private def d305 : DesubTree := (DG 0 1)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h296_st ((A0.setS 0 0).setP 1 3) d305 = true := rfl
private def d304_l3 : List DesubTree := d305 :: d304_tl
private theorem d304_l3_ok : checkDesubChildren certSigmaS1Tbl h296_st (A0.setS 0 0) 1 F 3 d304_l3 = true := checkDesubChildren_cons_of d305_ok d304_tl_ok
private def d306 : DesubTree := (DG 0 1)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h296_st ((A0.setS 0 0).setP 1 2) d306 = true := rfl
private def d304_l2 : List DesubTree := d306 :: d304_l3
private theorem d304_l2_ok : checkDesubChildren certSigmaS1Tbl h296_st (A0.setS 0 0) 1 F 2 d304_l2 = true := checkDesubChildren_cons_of d306_ok d304_l3_ok
private def d307 : DesubTree := (DG 0 1)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h296_st ((A0.setS 0 0).setP 1 1) d307 = true := rfl
private def d304_l1 : List DesubTree := d307 :: d304_l2
private theorem d304_l1_ok : checkDesubChildren certSigmaS1Tbl h296_st (A0.setS 0 0) 1 F 1 d304_l1 = true := checkDesubChildren_cons_of d307_ok d304_l2_ok
private def d308 : DesubTree := (DG 0 1)
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h296_st ((A0.setS 0 0).setP 1 0) d308 = true := rfl
private def d304_l0 : List DesubTree := d308 :: d304_l1
private theorem d304_l0_ok : checkDesubChildren certSigmaS1Tbl h296_st (A0.setS 0 0) 1 F 0 d304_l0 = true := checkDesubChildren_cons_of d308_ok d304_l1_ok
private def d304 : DesubTree := BP 1 d304_l0
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h296_st (A0.setS 0 0) d304 = true := checkDesubTree_branchP_of rfl d304_l0_ok
private def d297_l0 : List DesubTree := d304 :: d297_l1
private theorem d297_l0_ok : checkDesubChildren certSigmaS1Tbl h296_st A0 0 T 0 d297_l0 = true := checkDesubChildren_cons_of d304_ok d297_l1_ok
private def d297 : DesubTree := BS 0 d297_l0
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h296_st A0 d297 = true := checkDesubTree_branchS_of rfl d297_l0_ok
private def h296 : HereWit := HD d297
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,T,T,F,F] h296 = true := checkHereWit_deadDesub_of (st' := h296_st) rfl d297_ok
private def h310_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d311_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d311_tl_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 7 d311_tl = true := rfl
private def d312 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 6) d312 = true := rfl
private def d311_l6 : List DesubTree := d312 :: d311_tl
private theorem d311_l6_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 6 d311_l6 = true := checkDesubChildren_cons_of d312_ok d311_tl_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 5) d313 = true := rfl
private def d311_l5 : List DesubTree := d313 :: d311_l6
private theorem d311_l5_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 5 d311_l5 = true := checkDesubChildren_cons_of d313_ok d311_l6_ok
private def d314 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d314_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 4) d314 = true := rfl
private def d311_l4 : List DesubTree := d314 :: d311_l5
private theorem d311_l4_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 4 d311_l4 = true := checkDesubChildren_cons_of d314_ok d311_l5_ok
private def d315 : DesubTree := (DL 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 3) d315 = true := rfl
private def d311_l3 : List DesubTree := d315 :: d311_l4
private theorem d311_l3_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 3 d311_l3 = true := checkDesubChildren_cons_of d315_ok d311_l4_ok
private def d316 : DesubTree := (DL 0)
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 2) d316 = true := rfl
private def d311_l2 : List DesubTree := d316 :: d311_l3
private theorem d311_l2_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 2 d311_l2 = true := checkDesubChildren_cons_of d316_ok d311_l3_ok
private def d317 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 1) d317 = true := rfl
private def d311_l1 : List DesubTree := d317 :: d311_l2
private theorem d311_l1_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 1 d311_l1 = true := checkDesubChildren_cons_of d317_ok d311_l2_ok
private def d318_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d318_tl_ok : checkDesubChildren certSigmaS1Tbl h310_st (A0.setS 0 0) 1 F 4 d318_tl = true := rfl
private def d319 : DesubTree := (DG 0 1)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h310_st ((A0.setS 0 0).setP 1 3) d319 = true := rfl
private def d318_l3 : List DesubTree := d319 :: d318_tl
private theorem d318_l3_ok : checkDesubChildren certSigmaS1Tbl h310_st (A0.setS 0 0) 1 F 3 d318_l3 = true := checkDesubChildren_cons_of d319_ok d318_tl_ok
private def d320 : DesubTree := (DG 0 1)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h310_st ((A0.setS 0 0).setP 1 2) d320 = true := rfl
private def d318_l2 : List DesubTree := d320 :: d318_l3
private theorem d318_l2_ok : checkDesubChildren certSigmaS1Tbl h310_st (A0.setS 0 0) 1 F 2 d318_l2 = true := checkDesubChildren_cons_of d320_ok d318_l3_ok
private def d321 : DesubTree := (DG 0 1)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h310_st ((A0.setS 0 0).setP 1 1) d321 = true := rfl
private def d318_l1 : List DesubTree := d321 :: d318_l2
private theorem d318_l1_ok : checkDesubChildren certSigmaS1Tbl h310_st (A0.setS 0 0) 1 F 1 d318_l1 = true := checkDesubChildren_cons_of d321_ok d318_l2_ok
private def d322 : DesubTree := (DG 0 1)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h310_st ((A0.setS 0 0).setP 1 0) d322 = true := rfl
private def d318_l0 : List DesubTree := d322 :: d318_l1
private theorem d318_l0_ok : checkDesubChildren certSigmaS1Tbl h310_st (A0.setS 0 0) 1 F 0 d318_l0 = true := checkDesubChildren_cons_of d322_ok d318_l1_ok
private def d318 : DesubTree := BP 1 d318_l0
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h310_st (A0.setS 0 0) d318 = true := checkDesubTree_branchP_of rfl d318_l0_ok
private def d311_l0 : List DesubTree := d318 :: d311_l1
private theorem d311_l0_ok : checkDesubChildren certSigmaS1Tbl h310_st A0 0 T 0 d311_l0 = true := checkDesubChildren_cons_of d318_ok d311_l1_ok
private def d311 : DesubTree := BS 0 d311_l0
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h310_st A0 d311 = true := checkDesubTree_branchS_of rfl d311_l0_ok
private def h310 : HereWit := HD d311
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,F,T,T,F,F] h310 = true := checkHereWit_deadDesub_of (st' := h310_st) rfl d311_ok
private def t323 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,F,T,T,F,F] t323 = true := rfl
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,F,T,T,F,F] t324 = true := rfl
private def t309 : ShortTree := SN (some h310) t323 t324
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,T,T,F,F] t309 = true := checkShortTree_node_of h310_ok t323_ok t324_ok
private def h326_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d327_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d327_tl_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 7 d327_tl = true := rfl
private def d328 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d328_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 6) d328 = true := rfl
private def d327_l6 : List DesubTree := d328 :: d327_tl
private theorem d327_l6_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 6 d327_l6 = true := checkDesubChildren_cons_of d328_ok d327_tl_ok
private def d329 : DesubTree := (DL 0)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 5) d329 = true := rfl
private def d327_l5 : List DesubTree := d329 :: d327_l6
private theorem d327_l5_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 5 d327_l5 = true := checkDesubChildren_cons_of d329_ok d327_l6_ok
private def d330 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d330_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 4) d330 = true := rfl
private def d327_l4 : List DesubTree := d330 :: d327_l5
private theorem d327_l4_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 4 d327_l4 = true := checkDesubChildren_cons_of d330_ok d327_l5_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 3) d331 = true := rfl
private def d327_l3 : List DesubTree := d331 :: d327_l4
private theorem d327_l3_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 3 d327_l3 = true := checkDesubChildren_cons_of d331_ok d327_l4_ok
private def d332 : DesubTree := (DL 0)
private theorem d332_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 2) d332 = true := rfl
private def d327_l2 : List DesubTree := d332 :: d327_l3
private theorem d327_l2_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 2 d327_l2 = true := checkDesubChildren_cons_of d332_ok d327_l3_ok
private def d333 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d333_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 1) d333 = true := rfl
private def d327_l1 : List DesubTree := d333 :: d327_l2
private theorem d327_l1_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 1 d327_l1 = true := checkDesubChildren_cons_of d333_ok d327_l2_ok
private def d334_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d334_tl_ok : checkDesubChildren certSigmaS1Tbl h326_st (A0.setS 0 0) 1 F 4 d334_tl = true := rfl
private def d335 : DesubTree := (DG 0 1)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h326_st ((A0.setS 0 0).setP 1 3) d335 = true := rfl
private def d334_l3 : List DesubTree := d335 :: d334_tl
private theorem d334_l3_ok : checkDesubChildren certSigmaS1Tbl h326_st (A0.setS 0 0) 1 F 3 d334_l3 = true := checkDesubChildren_cons_of d335_ok d334_tl_ok
private def d336 : DesubTree := (DG 0 1)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h326_st ((A0.setS 0 0).setP 1 2) d336 = true := rfl
private def d334_l2 : List DesubTree := d336 :: d334_l3
private theorem d334_l2_ok : checkDesubChildren certSigmaS1Tbl h326_st (A0.setS 0 0) 1 F 2 d334_l2 = true := checkDesubChildren_cons_of d336_ok d334_l3_ok
private def d337 : DesubTree := (DG 0 1)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h326_st ((A0.setS 0 0).setP 1 1) d337 = true := rfl
private def d334_l1 : List DesubTree := d337 :: d334_l2
private theorem d334_l1_ok : checkDesubChildren certSigmaS1Tbl h326_st (A0.setS 0 0) 1 F 1 d334_l1 = true := checkDesubChildren_cons_of d337_ok d334_l2_ok
private def d338 : DesubTree := (DG 0 1)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h326_st ((A0.setS 0 0).setP 1 0) d338 = true := rfl
private def d334_l0 : List DesubTree := d338 :: d334_l1
private theorem d334_l0_ok : checkDesubChildren certSigmaS1Tbl h326_st (A0.setS 0 0) 1 F 0 d334_l0 = true := checkDesubChildren_cons_of d338_ok d334_l1_ok
private def d334 : DesubTree := BP 1 d334_l0
private theorem d334_ok : checkDesubTree certSigmaS1Tbl h326_st (A0.setS 0 0) d334 = true := checkDesubTree_branchP_of rfl d334_l0_ok
private def d327_l0 : List DesubTree := d334 :: d327_l1
private theorem d327_l0_ok : checkDesubChildren certSigmaS1Tbl h326_st A0 0 T 0 d327_l0 = true := checkDesubChildren_cons_of d334_ok d327_l1_ok
private def d327 : DesubTree := BS 0 d327_l0
private theorem d327_ok : checkDesubTree certSigmaS1Tbl h326_st A0 d327 = true := checkDesubTree_branchS_of rfl d327_l0_ok
private def h326 : HereWit := HD d327
private theorem h326_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,T,T,F,F] h326 = true := checkHereWit_deadDesub_of (st' := h326_st) rfl d327_ok
private def h340 : HereWit := (DF 2)
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,T,T,F,F] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,T,T,F,F] t341 = true := rfl
private def h343_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d344_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d344_tl_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 7 d344_tl = true := rfl
private def d345 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 6) d345 = true := rfl
private def d344_l6 : List DesubTree := d345 :: d344_tl
private theorem d344_l6_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 6 d344_l6 = true := checkDesubChildren_cons_of d345_ok d344_tl_ok
private def d346 : DesubTree := (DL 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 5) d346 = true := rfl
private def d344_l5 : List DesubTree := d346 :: d344_l6
private theorem d344_l5_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 5 d344_l5 = true := checkDesubChildren_cons_of d346_ok d344_l6_ok
private def d347 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d347_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 4) d347 = true := rfl
private def d344_l4 : List DesubTree := d347 :: d344_l5
private theorem d344_l4_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 4 d344_l4 = true := checkDesubChildren_cons_of d347_ok d344_l5_ok
private def d348 : DesubTree := (DL 0)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 3) d348 = true := rfl
private def d344_l3 : List DesubTree := d348 :: d344_l4
private theorem d344_l3_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 3 d344_l3 = true := checkDesubChildren_cons_of d348_ok d344_l4_ok
private def d349 : DesubTree := (DL 0)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 2) d349 = true := rfl
private def d344_l2 : List DesubTree := d349 :: d344_l3
private theorem d344_l2_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 2 d344_l2 = true := checkDesubChildren_cons_of d349_ok d344_l3_ok
private def d350 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d350_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 1) d350 = true := rfl
private def d344_l1 : List DesubTree := d350 :: d344_l2
private theorem d344_l1_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 1 d344_l1 = true := checkDesubChildren_cons_of d350_ok d344_l2_ok
private def d351_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d351_tl_ok : checkDesubChildren certSigmaS1Tbl h343_st (A0.setS 0 0) 1 F 4 d351_tl = true := rfl
private def d352 : DesubTree := (DG 0 1)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl h343_st ((A0.setS 0 0).setP 1 3) d352 = true := rfl
private def d351_l3 : List DesubTree := d352 :: d351_tl
private theorem d351_l3_ok : checkDesubChildren certSigmaS1Tbl h343_st (A0.setS 0 0) 1 F 3 d351_l3 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d353 : DesubTree := (DG 0 1)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl h343_st ((A0.setS 0 0).setP 1 2) d353 = true := rfl
private def d351_l2 : List DesubTree := d353 :: d351_l3
private theorem d351_l2_ok : checkDesubChildren certSigmaS1Tbl h343_st (A0.setS 0 0) 1 F 2 d351_l2 = true := checkDesubChildren_cons_of d353_ok d351_l3_ok
private def d354 : DesubTree := (DG 0 1)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl h343_st ((A0.setS 0 0).setP 1 1) d354 = true := rfl
private def d351_l1 : List DesubTree := d354 :: d351_l2
private theorem d351_l1_ok : checkDesubChildren certSigmaS1Tbl h343_st (A0.setS 0 0) 1 F 1 d351_l1 = true := checkDesubChildren_cons_of d354_ok d351_l2_ok
private def d355 : DesubTree := (DG 0 1)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl h343_st ((A0.setS 0 0).setP 1 0) d355 = true := rfl
private def d351_l0 : List DesubTree := d355 :: d351_l1
private theorem d351_l0_ok : checkDesubChildren certSigmaS1Tbl h343_st (A0.setS 0 0) 1 F 0 d351_l0 = true := checkDesubChildren_cons_of d355_ok d351_l1_ok
private def d351 : DesubTree := BP 1 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h343_st (A0.setS 0 0) d351 = true := checkDesubTree_branchP_of rfl d351_l0_ok
private def d344_l0 : List DesubTree := d351 :: d344_l1
private theorem d344_l0_ok : checkDesubChildren certSigmaS1Tbl h343_st A0 0 T 0 d344_l0 = true := checkDesubChildren_cons_of d351_ok d344_l1_ok
private def d344 : DesubTree := BS 0 d344_l0
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h343_st A0 d344 = true := checkDesubTree_branchS_of rfl d344_l0_ok
private def h343 : HereWit := HD d344
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F,T,F,T,T,F,F] h343 = true := checkHereWit_deadDesub_of (st' := h343_st) rfl d344_ok
private def t342 : ShortTree := SL h343
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,T,T,F,F] t342 = true := checkShortTree_leaf_of rfl h343_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,T,T,F,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,T,T,F,F] t356 = true := rfl
private def t325 : ShortTree := SN (some h326) t339 t356
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,T,T,F,F] t325 = true := checkShortTree_node_of h326_ok t339_ok t356_ok
private def t295 : ShortTree := SN (some h296) t309 t325
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,T,T,F,F] t295 = true := checkShortTree_node_of h296_ok t309_ok t325_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T,T,F,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T,T,F,F] t357 = true := rfl
private def t278 : ShortTree := SN (some h279) t292 t357
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T,T,F,F] t278 = true := checkShortTree_node_of h279_ok t292_ok t357_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T,T,F,F] t358 = true := rfl
private def t264 : ShortTree := SN (some h265) t278 t358
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F] t264 = true := checkShortTree_node_of h265_ok t278_ok t358_ok
private def t134 : ShortTree := SN (some h135) t148 t264
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F] t134 = true := checkShortTree_node_of h135_ok t148_ok t264_ok
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F] t359 = true := rfl
private def t120 : ShortTree := SN (some h121) t134 t359
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F] t120 = true := checkShortTree_node_of h121_ok t134_ok t359_ok
private def t6 : ShortTree := SN (some h7) t20 t120
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t20_ok t120_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h361_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 7)
private def d362_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 7 d362_tl = true := rfl
private def d363 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 6) d363 = true := rfl
private def d362_l6 : List DesubTree := d363 :: d362_tl
private theorem d362_l6_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 6 d362_l6 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d364 : DesubTree := (DL 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 5) d364 = true := rfl
private def d362_l5 : List DesubTree := d364 :: d362_l6
private theorem d362_l5_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 5 d362_l5 = true := checkDesubChildren_cons_of d364_ok d362_l6_ok
private def d365 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 4) d365 = true := rfl
private def d362_l4 : List DesubTree := d365 :: d362_l5
private theorem d362_l4_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 4 d362_l4 = true := checkDesubChildren_cons_of d365_ok d362_l5_ok
private def d366 : DesubTree := (DL 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 3) d366 = true := rfl
private def d362_l3 : List DesubTree := d366 :: d362_l4
private theorem d362_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 3 d362_l3 = true := checkDesubChildren_cons_of d366_ok d362_l4_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 2) d367 = true := rfl
private def d362_l2 : List DesubTree := d367 :: d362_l3
private theorem d362_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 2 d362_l2 = true := checkDesubChildren_cons_of d367_ok d362_l3_ok
private def d368 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 1) d368 = true := rfl
private def d362_l1 : List DesubTree := d368 :: d362_l2
private theorem d362_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 1 d362_l1 = true := checkDesubChildren_cons_of d368_ok d362_l2_ok
private def d369_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d369_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setS 0 0) 1 F 4 d369_tl = true := rfl
private def d370 : DesubTree := (DG 0 1)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setS 0 0).setP 1 3) d370 = true := rfl
private def d369_l3 : List DesubTree := d370 :: d369_tl
private theorem d369_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setS 0 0) 1 F 3 d369_l3 = true := checkDesubChildren_cons_of d370_ok d369_tl_ok
private def d371 : DesubTree := (DG 0 1)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setS 0 0).setP 1 2) d371 = true := rfl
private def d369_l2 : List DesubTree := d371 :: d369_l3
private theorem d369_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setS 0 0) 1 F 2 d369_l2 = true := checkDesubChildren_cons_of d371_ok d369_l3_ok
private def d372 : DesubTree := (DG 0 1)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setS 0 0).setP 1 1) d372 = true := rfl
private def d369_l1 : List DesubTree := d372 :: d369_l2
private theorem d369_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setS 0 0) 1 F 1 d369_l1 = true := checkDesubChildren_cons_of d372_ok d369_l2_ok
private def d373 : DesubTree := (DG 0 1)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setS 0 0).setP 1 0) d373 = true := rfl
private def d369_l0 : List DesubTree := d373 :: d369_l1
private theorem d369_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setS 0 0) 1 F 0 d369_l0 = true := checkDesubChildren_cons_of d373_ok d369_l1_ok
private def d369 : DesubTree := BP 1 d369_l0
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setS 0 0) d369 = true := checkDesubTree_branchP_of rfl d369_l0_ok
private def d362_l0 : List DesubTree := d369 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 T 0 d362_l0 = true := checkDesubChildren_cons_of d369_ok d362_l1_ok
private def d362 : DesubTree := BS 0 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h361_st A0 d362 = true := checkDesubTree_branchS_of rfl d362_l0_ok
private def h361 : HereWit := HD d362
private theorem h361_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F] h361 = true := checkHereWit_deadDesub_of (st' := h361_st) rfl d362_ok
private def h375_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 7)
private def d376_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 7 d376_tl = true := rfl
private def d377 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 6) d377 = true := rfl
private def d376_l6 : List DesubTree := d377 :: d376_tl
private theorem d376_l6_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 6 d376_l6 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 5) d378 = true := rfl
private def d376_l5 : List DesubTree := d378 :: d376_l6
private theorem d376_l5_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 5 d376_l5 = true := checkDesubChildren_cons_of d378_ok d376_l6_ok
private def d379 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 4) d379 = true := rfl
private def d376_l4 : List DesubTree := d379 :: d376_l5
private theorem d376_l4_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 4 d376_l4 = true := checkDesubChildren_cons_of d379_ok d376_l5_ok
private def d380 : DesubTree := (DL 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 3) d380 = true := rfl
private def d376_l3 : List DesubTree := d380 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 3 d376_l3 = true := checkDesubChildren_cons_of d380_ok d376_l4_ok
private def d381 : DesubTree := (DL 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 2) d381 = true := rfl
private def d376_l2 : List DesubTree := d381 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 2 d376_l2 = true := checkDesubChildren_cons_of d381_ok d376_l3_ok
private def d382 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 1) d382 = true := rfl
private def d376_l1 : List DesubTree := d382 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 1 d376_l1 = true := checkDesubChildren_cons_of d382_ok d376_l2_ok
private def d383_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl h375_st (A0.setS 0 0) 1 F 4 d383_tl = true := rfl
private def d384 : DesubTree := (DG 0 1)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl h375_st ((A0.setS 0 0).setP 1 3) d384 = true := rfl
private def d383_l3 : List DesubTree := d384 :: d383_tl
private theorem d383_l3_ok : checkDesubChildren certSigmaS1Tbl h375_st (A0.setS 0 0) 1 F 3 d383_l3 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DG 0 1)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl h375_st ((A0.setS 0 0).setP 1 2) d385 = true := rfl
private def d383_l2 : List DesubTree := d385 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS1Tbl h375_st (A0.setS 0 0) 1 F 2 d383_l2 = true := checkDesubChildren_cons_of d385_ok d383_l3_ok
private def d386 : DesubTree := (DG 0 1)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl h375_st ((A0.setS 0 0).setP 1 1) d386 = true := rfl
private def d383_l1 : List DesubTree := d386 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS1Tbl h375_st (A0.setS 0 0) 1 F 1 d383_l1 = true := checkDesubChildren_cons_of d386_ok d383_l2_ok
private def d387 : DesubTree := (DG 0 1)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h375_st ((A0.setS 0 0).setP 1 0) d387 = true := rfl
private def d383_l0 : List DesubTree := d387 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS1Tbl h375_st (A0.setS 0 0) 1 F 0 d383_l0 = true := checkDesubChildren_cons_of d387_ok d383_l1_ok
private def d383 : DesubTree := BP 1 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h375_st (A0.setS 0 0) d383 = true := checkDesubTree_branchP_of rfl d383_l0_ok
private def d376_l0 : List DesubTree := d383 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS1Tbl h375_st A0 0 T 0 d376_l0 = true := checkDesubChildren_cons_of d383_ok d376_l1_ok
private def d376 : DesubTree := BS 0 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h375_st A0 d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def h375 : HereWit := HD d376
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F] h375 = true := checkHereWit_deadDesub_of (st' := h375_st) rfl d376_ok
private def h389 : HereWit := (DF 2)
private theorem h389_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F] h389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F] t390 = true := rfl
private def h392_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T]] [T] [])] 7)
private def d393_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 7 d393_tl = true := rfl
private def d394 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 6) d394 = true := rfl
private def d393_l6 : List DesubTree := d394 :: d393_tl
private theorem d393_l6_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 6 d393_l6 = true := checkDesubChildren_cons_of d394_ok d393_tl_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 5) d395 = true := rfl
private def d393_l5 : List DesubTree := d395 :: d393_l6
private theorem d393_l5_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 5 d393_l5 = true := checkDesubChildren_cons_of d395_ok d393_l6_ok
private def d396 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 4) d396 = true := rfl
private def d393_l4 : List DesubTree := d396 :: d393_l5
private theorem d393_l4_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 4 d393_l4 = true := checkDesubChildren_cons_of d396_ok d393_l5_ok
private def d397 : DesubTree := (DL 0)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 3) d397 = true := rfl
private def d393_l3 : List DesubTree := d397 :: d393_l4
private theorem d393_l3_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 3 d393_l3 = true := checkDesubChildren_cons_of d397_ok d393_l4_ok
private def d398 : DesubTree := (DL 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 2) d398 = true := rfl
private def d393_l2 : List DesubTree := d398 :: d393_l3
private theorem d393_l2_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 2 d393_l2 = true := checkDesubChildren_cons_of d398_ok d393_l3_ok
private def d399 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 1) d399 = true := rfl
private def d393_l1 : List DesubTree := d399 :: d393_l2
private theorem d393_l1_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 1 d393_l1 = true := checkDesubChildren_cons_of d399_ok d393_l2_ok
private def d400_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d400_tl_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setS 0 0) 1 F 4 d400_tl = true := rfl
private def d401 : DesubTree := (DG 0 1)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setS 0 0).setP 1 3) d401 = true := rfl
private def d400_l3 : List DesubTree := d401 :: d400_tl
private theorem d400_l3_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setS 0 0) 1 F 3 d400_l3 = true := checkDesubChildren_cons_of d401_ok d400_tl_ok
private def d402 : DesubTree := (DG 0 1)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setS 0 0).setP 1 2) d402 = true := rfl
private def d400_l2 : List DesubTree := d402 :: d400_l3
private theorem d400_l2_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setS 0 0) 1 F 2 d400_l2 = true := checkDesubChildren_cons_of d402_ok d400_l3_ok
private def d403 : DesubTree := (DG 0 1)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setS 0 0).setP 1 1) d403 = true := rfl
private def d400_l1 : List DesubTree := d403 :: d400_l2
private theorem d400_l1_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setS 0 0) 1 F 1 d400_l1 = true := checkDesubChildren_cons_of d403_ok d400_l2_ok
private def d404 : DesubTree := (DG 0 1)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setS 0 0).setP 1 0) d404 = true := rfl
private def d400_l0 : List DesubTree := d404 :: d400_l1
private theorem d400_l0_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setS 0 0) 1 F 0 d400_l0 = true := checkDesubChildren_cons_of d404_ok d400_l1_ok
private def d400 : DesubTree := BP 1 d400_l0
private theorem d400_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setS 0 0) d400 = true := checkDesubTree_branchP_of rfl d400_l0_ok
private def d393_l0 : List DesubTree := d400 :: d393_l1
private theorem d393_l0_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 T 0 d393_l0 = true := checkDesubChildren_cons_of d400_ok d393_l1_ok
private def d393 : DesubTree := BS 0 d393_l0
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h392_st A0 d393 = true := checkDesubTree_branchS_of rfl d393_l0_ok
private def h392 : HereWit := HD d393
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F] h392 = true := checkHereWit_deadDesub_of (st' := h392_st) rfl d393_ok
private def h406_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d407_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d407_tl_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 7 d407_tl = true := rfl
private def d408 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d408_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 6) d408 = true := rfl
private def d407_l6 : List DesubTree := d408 :: d407_tl
private theorem d407_l6_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 6 d407_l6 = true := checkDesubChildren_cons_of d408_ok d407_tl_ok
private def d409 : DesubTree := (DL 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 5) d409 = true := rfl
private def d407_l5 : List DesubTree := d409 :: d407_l6
private theorem d407_l5_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 5 d407_l5 = true := checkDesubChildren_cons_of d409_ok d407_l6_ok
private def d410 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 4) d410 = true := rfl
private def d407_l4 : List DesubTree := d410 :: d407_l5
private theorem d407_l4_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 4 d407_l4 = true := checkDesubChildren_cons_of d410_ok d407_l5_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 3) d411 = true := rfl
private def d407_l3 : List DesubTree := d411 :: d407_l4
private theorem d407_l3_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 3 d407_l3 = true := checkDesubChildren_cons_of d411_ok d407_l4_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 2) d412 = true := rfl
private def d407_l2 : List DesubTree := d412 :: d407_l3
private theorem d407_l2_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 2 d407_l2 = true := checkDesubChildren_cons_of d412_ok d407_l3_ok
private def d413 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d413_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 1) d413 = true := rfl
private def d407_l1 : List DesubTree := d413 :: d407_l2
private theorem d407_l1_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 1 d407_l1 = true := checkDesubChildren_cons_of d413_ok d407_l2_ok
private def d414_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d414_tl_ok : checkDesubChildren certSigmaS1Tbl h406_st (A0.setS 0 0) 1 F 4 d414_tl = true := rfl
private def d415 : DesubTree := (DG 0 1)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h406_st ((A0.setS 0 0).setP 1 3) d415 = true := rfl
private def d414_l3 : List DesubTree := d415 :: d414_tl
private theorem d414_l3_ok : checkDesubChildren certSigmaS1Tbl h406_st (A0.setS 0 0) 1 F 3 d414_l3 = true := checkDesubChildren_cons_of d415_ok d414_tl_ok
private def d416 : DesubTree := (DG 0 1)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h406_st ((A0.setS 0 0).setP 1 2) d416 = true := rfl
private def d414_l2 : List DesubTree := d416 :: d414_l3
private theorem d414_l2_ok : checkDesubChildren certSigmaS1Tbl h406_st (A0.setS 0 0) 1 F 2 d414_l2 = true := checkDesubChildren_cons_of d416_ok d414_l3_ok
private def d417 : DesubTree := (DG 0 1)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h406_st ((A0.setS 0 0).setP 1 1) d417 = true := rfl
private def d414_l1 : List DesubTree := d417 :: d414_l2
private theorem d414_l1_ok : checkDesubChildren certSigmaS1Tbl h406_st (A0.setS 0 0) 1 F 1 d414_l1 = true := checkDesubChildren_cons_of d417_ok d414_l2_ok
private def d418 : DesubTree := (DG 0 1)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h406_st ((A0.setS 0 0).setP 1 0) d418 = true := rfl
private def d414_l0 : List DesubTree := d418 :: d414_l1
private theorem d414_l0_ok : checkDesubChildren certSigmaS1Tbl h406_st (A0.setS 0 0) 1 F 0 d414_l0 = true := checkDesubChildren_cons_of d418_ok d414_l1_ok
private def d414 : DesubTree := BP 1 d414_l0
private theorem d414_ok : checkDesubTree certSigmaS1Tbl h406_st (A0.setS 0 0) d414 = true := checkDesubTree_branchP_of rfl d414_l0_ok
private def d407_l0 : List DesubTree := d414 :: d407_l1
private theorem d407_l0_ok : checkDesubChildren certSigmaS1Tbl h406_st A0 0 T 0 d407_l0 = true := checkDesubChildren_cons_of d414_ok d407_l1_ok
private def d407 : DesubTree := BS 0 d407_l0
private theorem d407_ok : checkDesubTree certSigmaS1Tbl h406_st A0 d407 = true := checkDesubTree_branchS_of rfl d407_l0_ok
private def h406 : HereWit := HD d407
private theorem h406_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,F] h406 = true := checkHereWit_deadDesub_of (st' := h406_st) rfl d407_ok
private def h420 : HereWit := (DF 2)
private theorem h420_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,F,T,F] h420 = true := rfl
private def t421 : ShortTree := PF
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,F,T,F] t421 = true := rfl
private def h423 : HereWit := (DF 2)
private theorem h423_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,F,T,F] h423 = true := rfl
private def t424 : ShortTree := PF
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,F,T,F] t424 = true := rfl
private def h426_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d427_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d427_tl_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 7 d427_tl = true := rfl
private def d428 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d428_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 6) d428 = true := rfl
private def d427_l6 : List DesubTree := d428 :: d427_tl
private theorem d427_l6_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 6 d427_l6 = true := checkDesubChildren_cons_of d428_ok d427_tl_ok
private def d429 : DesubTree := (DL 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 5) d429 = true := rfl
private def d427_l5 : List DesubTree := d429 :: d427_l6
private theorem d427_l5_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 5 d427_l5 = true := checkDesubChildren_cons_of d429_ok d427_l6_ok
private def d430 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 4) d430 = true := rfl
private def d427_l4 : List DesubTree := d430 :: d427_l5
private theorem d427_l4_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 4 d427_l4 = true := checkDesubChildren_cons_of d430_ok d427_l5_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 3) d431 = true := rfl
private def d427_l3 : List DesubTree := d431 :: d427_l4
private theorem d427_l3_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 3 d427_l3 = true := checkDesubChildren_cons_of d431_ok d427_l4_ok
private def d432 : DesubTree := (DL 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 2) d432 = true := rfl
private def d427_l2 : List DesubTree := d432 :: d427_l3
private theorem d427_l2_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 2 d427_l2 = true := checkDesubChildren_cons_of d432_ok d427_l3_ok
private def d433 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 1) d433 = true := rfl
private def d427_l1 : List DesubTree := d433 :: d427_l2
private theorem d427_l1_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 1 d427_l1 = true := checkDesubChildren_cons_of d433_ok d427_l2_ok
private def d434_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d434_tl_ok : checkDesubChildren certSigmaS1Tbl h426_st (A0.setS 0 0) 1 F 4 d434_tl = true := rfl
private def d435 : DesubTree := (DG 0 1)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h426_st ((A0.setS 0 0).setP 1 3) d435 = true := rfl
private def d434_l3 : List DesubTree := d435 :: d434_tl
private theorem d434_l3_ok : checkDesubChildren certSigmaS1Tbl h426_st (A0.setS 0 0) 1 F 3 d434_l3 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d436 : DesubTree := (DG 0 1)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h426_st ((A0.setS 0 0).setP 1 2) d436 = true := rfl
private def d434_l2 : List DesubTree := d436 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS1Tbl h426_st (A0.setS 0 0) 1 F 2 d434_l2 = true := checkDesubChildren_cons_of d436_ok d434_l3_ok
private def d437 : DesubTree := (DG 0 1)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl h426_st ((A0.setS 0 0).setP 1 1) d437 = true := rfl
private def d434_l1 : List DesubTree := d437 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS1Tbl h426_st (A0.setS 0 0) 1 F 1 d434_l1 = true := checkDesubChildren_cons_of d437_ok d434_l2_ok
private def d438 : DesubTree := (DG 0 1)
private theorem d438_ok : checkDesubTree certSigmaS1Tbl h426_st ((A0.setS 0 0).setP 1 0) d438 = true := rfl
private def d434_l0 : List DesubTree := d438 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS1Tbl h426_st (A0.setS 0 0) 1 F 0 d434_l0 = true := checkDesubChildren_cons_of d438_ok d434_l1_ok
private def d434 : DesubTree := BP 1 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h426_st (A0.setS 0 0) d434 = true := checkDesubTree_branchP_of rfl d434_l0_ok
private def d427_l0 : List DesubTree := d434 :: d427_l1
private theorem d427_l0_ok : checkDesubChildren certSigmaS1Tbl h426_st A0 0 T 0 d427_l0 = true := checkDesubChildren_cons_of d434_ok d427_l1_ok
private def d427 : DesubTree := BS 0 d427_l0
private theorem d427_ok : checkDesubTree certSigmaS1Tbl h426_st A0 d427 = true := checkDesubTree_branchS_of rfl d427_l0_ok
private def h426 : HereWit := HD d427
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,F,T,F] h426 = true := checkHereWit_deadDesub_of (st' := h426_st) rfl d427_ok
private def h440_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d441_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d441_tl_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 7 d441_tl = true := rfl
private def d442 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d442_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 6) d442 = true := rfl
private def d441_l6 : List DesubTree := d442 :: d441_tl
private theorem d441_l6_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 6 d441_l6 = true := checkDesubChildren_cons_of d442_ok d441_tl_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 5) d443 = true := rfl
private def d441_l5 : List DesubTree := d443 :: d441_l6
private theorem d441_l5_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 5 d441_l5 = true := checkDesubChildren_cons_of d443_ok d441_l6_ok
private def d444 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d444_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 4) d444 = true := rfl
private def d441_l4 : List DesubTree := d444 :: d441_l5
private theorem d441_l4_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 4 d441_l4 = true := checkDesubChildren_cons_of d444_ok d441_l5_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 3) d445 = true := rfl
private def d441_l3 : List DesubTree := d445 :: d441_l4
private theorem d441_l3_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 3 d441_l3 = true := checkDesubChildren_cons_of d445_ok d441_l4_ok
private def d446 : DesubTree := (DL 0)
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 2) d446 = true := rfl
private def d441_l2 : List DesubTree := d446 :: d441_l3
private theorem d441_l2_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 2 d441_l2 = true := checkDesubChildren_cons_of d446_ok d441_l3_ok
private def d447 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 1) d447 = true := rfl
private def d441_l1 : List DesubTree := d447 :: d441_l2
private theorem d441_l1_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 1 d441_l1 = true := checkDesubChildren_cons_of d447_ok d441_l2_ok
private def d448_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d448_tl_ok : checkDesubChildren certSigmaS1Tbl h440_st (A0.setS 0 0) 1 F 4 d448_tl = true := rfl
private def d449 : DesubTree := (DG 0 1)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h440_st ((A0.setS 0 0).setP 1 3) d449 = true := rfl
private def d448_l3 : List DesubTree := d449 :: d448_tl
private theorem d448_l3_ok : checkDesubChildren certSigmaS1Tbl h440_st (A0.setS 0 0) 1 F 3 d448_l3 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d450 : DesubTree := (DG 0 1)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h440_st ((A0.setS 0 0).setP 1 2) d450 = true := rfl
private def d448_l2 : List DesubTree := d450 :: d448_l3
private theorem d448_l2_ok : checkDesubChildren certSigmaS1Tbl h440_st (A0.setS 0 0) 1 F 2 d448_l2 = true := checkDesubChildren_cons_of d450_ok d448_l3_ok
private def d451 : DesubTree := (DG 0 1)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h440_st ((A0.setS 0 0).setP 1 1) d451 = true := rfl
private def d448_l1 : List DesubTree := d451 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS1Tbl h440_st (A0.setS 0 0) 1 F 1 d448_l1 = true := checkDesubChildren_cons_of d451_ok d448_l2_ok
private def d452 : DesubTree := (DG 0 1)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl h440_st ((A0.setS 0 0).setP 1 0) d452 = true := rfl
private def d448_l0 : List DesubTree := d452 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS1Tbl h440_st (A0.setS 0 0) 1 F 0 d448_l0 = true := checkDesubChildren_cons_of d452_ok d448_l1_ok
private def d448 : DesubTree := BP 1 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 0) d448 = true := checkDesubTree_branchP_of rfl d448_l0_ok
private def d441_l0 : List DesubTree := d448 :: d441_l1
private theorem d441_l0_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 0 d441_l0 = true := checkDesubChildren_cons_of d448_ok d441_l1_ok
private def d441 : DesubTree := BS 0 d441_l0
private theorem d441_ok : checkDesubTree certSigmaS1Tbl h440_st A0 d441 = true := checkDesubTree_branchS_of rfl d441_l0_ok
private def h440 : HereWit := HD d441
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,F,T,F] h440 = true := checkHereWit_deadDesub_of (st' := h440_st) rfl d441_ok
private def h454 : HereWit := (DF 2)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,T,F,F,T,F,F,T,F] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,T,F,F,T,F,F,T,F] t455 = true := rfl
private def h457_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d458_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d458_tl_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 7 d458_tl = true := rfl
private def d459 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 6) d459 = true := rfl
private def d458_l6 : List DesubTree := d459 :: d458_tl
private theorem d458_l6_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 6 d458_l6 = true := checkDesubChildren_cons_of d459_ok d458_tl_ok
private def d460 : DesubTree := (DL 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 5) d460 = true := rfl
private def d458_l5 : List DesubTree := d460 :: d458_l6
private theorem d458_l5_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 5 d458_l5 = true := checkDesubChildren_cons_of d460_ok d458_l6_ok
private def d461 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 4) d461 = true := rfl
private def d458_l4 : List DesubTree := d461 :: d458_l5
private theorem d458_l4_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 4 d458_l4 = true := checkDesubChildren_cons_of d461_ok d458_l5_ok
private def d462 : DesubTree := (DL 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 3) d462 = true := rfl
private def d458_l3 : List DesubTree := d462 :: d458_l4
private theorem d458_l3_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 3 d458_l3 = true := checkDesubChildren_cons_of d462_ok d458_l4_ok
private def d463 : DesubTree := (DL 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 2) d463 = true := rfl
private def d458_l2 : List DesubTree := d463 :: d458_l3
private theorem d458_l2_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 2 d458_l2 = true := checkDesubChildren_cons_of d463_ok d458_l3_ok
private def d464 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 1) d464 = true := rfl
private def d458_l1 : List DesubTree := d464 :: d458_l2
private theorem d458_l1_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 1 d458_l1 = true := checkDesubChildren_cons_of d464_ok d458_l2_ok
private def d465_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d465_tl_ok : checkDesubChildren certSigmaS1Tbl h457_st (A0.setS 0 0) 1 F 4 d465_tl = true := rfl
private def d466 : DesubTree := (DG 0 1)
private theorem d466_ok : checkDesubTree certSigmaS1Tbl h457_st ((A0.setS 0 0).setP 1 3) d466 = true := rfl
private def d465_l3 : List DesubTree := d466 :: d465_tl
private theorem d465_l3_ok : checkDesubChildren certSigmaS1Tbl h457_st (A0.setS 0 0) 1 F 3 d465_l3 = true := checkDesubChildren_cons_of d466_ok d465_tl_ok
private def d467 : DesubTree := (DG 0 1)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl h457_st ((A0.setS 0 0).setP 1 2) d467 = true := rfl
private def d465_l2 : List DesubTree := d467 :: d465_l3
private theorem d465_l2_ok : checkDesubChildren certSigmaS1Tbl h457_st (A0.setS 0 0) 1 F 2 d465_l2 = true := checkDesubChildren_cons_of d467_ok d465_l3_ok
private def d468 : DesubTree := (DG 0 1)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h457_st ((A0.setS 0 0).setP 1 1) d468 = true := rfl
private def d465_l1 : List DesubTree := d468 :: d465_l2
private theorem d465_l1_ok : checkDesubChildren certSigmaS1Tbl h457_st (A0.setS 0 0) 1 F 1 d465_l1 = true := checkDesubChildren_cons_of d468_ok d465_l2_ok
private def d469 : DesubTree := (DG 0 1)
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h457_st ((A0.setS 0 0).setP 1 0) d469 = true := rfl
private def d465_l0 : List DesubTree := d469 :: d465_l1
private theorem d465_l0_ok : checkDesubChildren certSigmaS1Tbl h457_st (A0.setS 0 0) 1 F 0 d465_l0 = true := checkDesubChildren_cons_of d469_ok d465_l1_ok
private def d465 : DesubTree := BP 1 d465_l0
private theorem d465_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 0) d465 = true := checkDesubTree_branchP_of rfl d465_l0_ok
private def d458_l0 : List DesubTree := d465 :: d458_l1
private theorem d458_l0_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 0 d458_l0 = true := checkDesubChildren_cons_of d465_ok d458_l1_ok
private def d458 : DesubTree := BS 0 d458_l0
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h457_st A0 d458 = true := checkDesubTree_branchS_of rfl d458_l0_ok
private def h457 : HereWit := HD d458
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,T,F,F,T,F,F,T,F] h457 = true := checkHereWit_deadDesub_of (st' := h457_st) rfl d458_ok
private def t456 : ShortTree := SL h457
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,T,F,F,T,F,F,T,F] t456 = true := checkShortTree_leaf_of rfl h457_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,F,T,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t470 : ShortTree := PF
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,F,T,F] t470 = true := rfl
private def t439 : ShortTree := SN (some h440) t453 t470
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,F,T,F] t439 = true := checkShortTree_node_of h440_ok t453_ok t470_ok
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,F,T,F] t471 = true := rfl
private def t425 : ShortTree := SN (some h426) t439 t471
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,F,T,F] t425 = true := checkShortTree_node_of h426_ok t439_ok t471_ok
private def t422 : ShortTree := SN (some h423) t424 t425
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,F,T,F] t422 = true := checkShortTree_node_of h423_ok t424_ok t425_ok
private def t419 : ShortTree := SN (some h420) t421 t422
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,F] t419 = true := checkShortTree_node_of h420_ok t421_ok t422_ok
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,F] t472 = true := rfl
private def t405 : ShortTree := SN (some h406) t419 t472
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F] t405 = true := checkShortTree_node_of h406_ok t419_ok t472_ok
private def h474_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d475_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 7 d475_tl = true := rfl
private def d476 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 6) d476 = true := rfl
private def d475_l6 : List DesubTree := d476 :: d475_tl
private theorem d475_l6_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 6 d475_l6 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 5) d477 = true := rfl
private def d475_l5 : List DesubTree := d477 :: d475_l6
private theorem d475_l5_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 5 d475_l5 = true := checkDesubChildren_cons_of d477_ok d475_l6_ok
private def d478 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 4) d478 = true := rfl
private def d475_l4 : List DesubTree := d478 :: d475_l5
private theorem d475_l4_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 4 d475_l4 = true := checkDesubChildren_cons_of d478_ok d475_l5_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 3) d479 = true := rfl
private def d475_l3 : List DesubTree := d479 :: d475_l4
private theorem d475_l3_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 3 d475_l3 = true := checkDesubChildren_cons_of d479_ok d475_l4_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 2) d480 = true := rfl
private def d475_l2 : List DesubTree := d480 :: d475_l3
private theorem d475_l2_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 2 d475_l2 = true := checkDesubChildren_cons_of d480_ok d475_l3_ok
private def d481 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 1) d481 = true := rfl
private def d475_l1 : List DesubTree := d481 :: d475_l2
private theorem d475_l1_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 1 d475_l1 = true := checkDesubChildren_cons_of d481_ok d475_l2_ok
private def d482_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d482_tl_ok : checkDesubChildren certSigmaS1Tbl h474_st (A0.setS 0 0) 1 F 4 d482_tl = true := rfl
private def d483 : DesubTree := (DG 0 1)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl h474_st ((A0.setS 0 0).setP 1 3) d483 = true := rfl
private def d482_l3 : List DesubTree := d483 :: d482_tl
private theorem d482_l3_ok : checkDesubChildren certSigmaS1Tbl h474_st (A0.setS 0 0) 1 F 3 d482_l3 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d484 : DesubTree := (DG 0 1)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl h474_st ((A0.setS 0 0).setP 1 2) d484 = true := rfl
private def d482_l2 : List DesubTree := d484 :: d482_l3
private theorem d482_l2_ok : checkDesubChildren certSigmaS1Tbl h474_st (A0.setS 0 0) 1 F 2 d482_l2 = true := checkDesubChildren_cons_of d484_ok d482_l3_ok
private def d485 : DesubTree := (DG 0 1)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl h474_st ((A0.setS 0 0).setP 1 1) d485 = true := rfl
private def d482_l1 : List DesubTree := d485 :: d482_l2
private theorem d482_l1_ok : checkDesubChildren certSigmaS1Tbl h474_st (A0.setS 0 0) 1 F 1 d482_l1 = true := checkDesubChildren_cons_of d485_ok d482_l2_ok
private def d486 : DesubTree := (DG 0 1)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl h474_st ((A0.setS 0 0).setP 1 0) d486 = true := rfl
private def d482_l0 : List DesubTree := d486 :: d482_l1
private theorem d482_l0_ok : checkDesubChildren certSigmaS1Tbl h474_st (A0.setS 0 0) 1 F 0 d482_l0 = true := checkDesubChildren_cons_of d486_ok d482_l1_ok
private def d482 : DesubTree := BP 1 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h474_st (A0.setS 0 0) d482 = true := checkDesubTree_branchP_of rfl d482_l0_ok
private def d475_l0 : List DesubTree := d482 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS1Tbl h474_st A0 0 T 0 d475_l0 = true := checkDesubChildren_cons_of d482_ok d475_l1_ok
private def d475 : DesubTree := BS 0 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h474_st A0 d475 = true := checkDesubTree_branchS_of rfl d475_l0_ok
private def h474 : HereWit := HD d475
private theorem h474_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F] h474 = true := checkHereWit_deadDesub_of (st' := h474_st) rfl d475_ok
private def h488 : HereWit := (DF 2)
private theorem h488_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F] h488 = true := rfl
private def t489 : ShortTree := (PR 2 2)
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F] t489 = true := rfl
private def h491_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d492_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d492_tl_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 7 d492_tl = true := rfl
private def d493 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 6) d493 = true := rfl
private def d492_l6 : List DesubTree := d493 :: d492_tl
private theorem d492_l6_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 6 d492_l6 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 5) d494 = true := rfl
private def d492_l5 : List DesubTree := d494 :: d492_l6
private theorem d492_l5_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 5 d492_l5 = true := checkDesubChildren_cons_of d494_ok d492_l6_ok
private def d495 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 4) d495 = true := rfl
private def d492_l4 : List DesubTree := d495 :: d492_l5
private theorem d492_l4_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 4 d492_l4 = true := checkDesubChildren_cons_of d495_ok d492_l5_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 3) d496 = true := rfl
private def d492_l3 : List DesubTree := d496 :: d492_l4
private theorem d492_l3_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 3 d492_l3 = true := checkDesubChildren_cons_of d496_ok d492_l4_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 2) d497 = true := rfl
private def d492_l2 : List DesubTree := d497 :: d492_l3
private theorem d492_l2_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 2 d492_l2 = true := checkDesubChildren_cons_of d497_ok d492_l3_ok
private def d498 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 1) d498 = true := rfl
private def d492_l1 : List DesubTree := d498 :: d492_l2
private theorem d492_l1_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 1 d492_l1 = true := checkDesubChildren_cons_of d498_ok d492_l2_ok
private def d499_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d499_tl_ok : checkDesubChildren certSigmaS1Tbl h491_st (A0.setS 0 0) 1 F 4 d499_tl = true := rfl
private def d500 : DesubTree := (DG 0 1)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl h491_st ((A0.setS 0 0).setP 1 3) d500 = true := rfl
private def d499_l3 : List DesubTree := d500 :: d499_tl
private theorem d499_l3_ok : checkDesubChildren certSigmaS1Tbl h491_st (A0.setS 0 0) 1 F 3 d499_l3 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d501 : DesubTree := (DG 0 1)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h491_st ((A0.setS 0 0).setP 1 2) d501 = true := rfl
private def d499_l2 : List DesubTree := d501 :: d499_l3
private theorem d499_l2_ok : checkDesubChildren certSigmaS1Tbl h491_st (A0.setS 0 0) 1 F 2 d499_l2 = true := checkDesubChildren_cons_of d501_ok d499_l3_ok
private def d502 : DesubTree := (DG 0 1)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h491_st ((A0.setS 0 0).setP 1 1) d502 = true := rfl
private def d499_l1 : List DesubTree := d502 :: d499_l2
private theorem d499_l1_ok : checkDesubChildren certSigmaS1Tbl h491_st (A0.setS 0 0) 1 F 1 d499_l1 = true := checkDesubChildren_cons_of d502_ok d499_l2_ok
private def d503 : DesubTree := (DG 0 1)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h491_st ((A0.setS 0 0).setP 1 0) d503 = true := rfl
private def d499_l0 : List DesubTree := d503 :: d499_l1
private theorem d499_l0_ok : checkDesubChildren certSigmaS1Tbl h491_st (A0.setS 0 0) 1 F 0 d499_l0 = true := checkDesubChildren_cons_of d503_ok d499_l1_ok
private def d499 : DesubTree := BP 1 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS1Tbl h491_st (A0.setS 0 0) d499 = true := checkDesubTree_branchP_of rfl d499_l0_ok
private def d492_l0 : List DesubTree := d499 :: d492_l1
private theorem d492_l0_ok : checkDesubChildren certSigmaS1Tbl h491_st A0 0 T 0 d492_l0 = true := checkDesubChildren_cons_of d499_ok d492_l1_ok
private def d492 : DesubTree := BS 0 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h491_st A0 d492 = true := checkDesubTree_branchS_of rfl d492_l0_ok
private def h491 : HereWit := HD d492
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F,T,F] h491 = true := checkHereWit_deadDesub_of (st' := h491_st) rfl d492_ok
private def h505_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d506_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d506_tl_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 7 d506_tl = true := rfl
private def d507 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 6) d507 = true := rfl
private def d506_l6 : List DesubTree := d507 :: d506_tl
private theorem d506_l6_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 6 d506_l6 = true := checkDesubChildren_cons_of d507_ok d506_tl_ok
private def d508 : DesubTree := (DL 0)
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 5) d508 = true := rfl
private def d506_l5 : List DesubTree := d508 :: d506_l6
private theorem d506_l5_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 5 d506_l5 = true := checkDesubChildren_cons_of d508_ok d506_l6_ok
private def d509 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 4) d509 = true := rfl
private def d506_l4 : List DesubTree := d509 :: d506_l5
private theorem d506_l4_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 4 d506_l4 = true := checkDesubChildren_cons_of d509_ok d506_l5_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 3) d510 = true := rfl
private def d506_l3 : List DesubTree := d510 :: d506_l4
private theorem d506_l3_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 3 d506_l3 = true := checkDesubChildren_cons_of d510_ok d506_l4_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 2) d511 = true := rfl
private def d506_l2 : List DesubTree := d511 :: d506_l3
private theorem d506_l2_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 2 d506_l2 = true := checkDesubChildren_cons_of d511_ok d506_l3_ok
private def d512 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 1) d512 = true := rfl
private def d506_l1 : List DesubTree := d512 :: d506_l2
private theorem d506_l1_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 1 d506_l1 = true := checkDesubChildren_cons_of d512_ok d506_l2_ok
private def d513_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d513_tl_ok : checkDesubChildren certSigmaS1Tbl h505_st (A0.setS 0 0) 1 F 4 d513_tl = true := rfl
private def d514 : DesubTree := (DG 0 1)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl h505_st ((A0.setS 0 0).setP 1 3) d514 = true := rfl
private def d513_l3 : List DesubTree := d514 :: d513_tl
private theorem d513_l3_ok : checkDesubChildren certSigmaS1Tbl h505_st (A0.setS 0 0) 1 F 3 d513_l3 = true := checkDesubChildren_cons_of d514_ok d513_tl_ok
private def d515 : DesubTree := (DG 0 1)
private theorem d515_ok : checkDesubTree certSigmaS1Tbl h505_st ((A0.setS 0 0).setP 1 2) d515 = true := rfl
private def d513_l2 : List DesubTree := d515 :: d513_l3
private theorem d513_l2_ok : checkDesubChildren certSigmaS1Tbl h505_st (A0.setS 0 0) 1 F 2 d513_l2 = true := checkDesubChildren_cons_of d515_ok d513_l3_ok
private def d516 : DesubTree := (DG 0 1)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h505_st ((A0.setS 0 0).setP 1 1) d516 = true := rfl
private def d513_l1 : List DesubTree := d516 :: d513_l2
private theorem d513_l1_ok : checkDesubChildren certSigmaS1Tbl h505_st (A0.setS 0 0) 1 F 1 d513_l1 = true := checkDesubChildren_cons_of d516_ok d513_l2_ok
private def d517 : DesubTree := (DG 0 1)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h505_st ((A0.setS 0 0).setP 1 0) d517 = true := rfl
private def d513_l0 : List DesubTree := d517 :: d513_l1
private theorem d513_l0_ok : checkDesubChildren certSigmaS1Tbl h505_st (A0.setS 0 0) 1 F 0 d513_l0 = true := checkDesubChildren_cons_of d517_ok d513_l1_ok
private def d513 : DesubTree := BP 1 d513_l0
private theorem d513_ok : checkDesubTree certSigmaS1Tbl h505_st (A0.setS 0 0) d513 = true := checkDesubTree_branchP_of rfl d513_l0_ok
private def d506_l0 : List DesubTree := d513 :: d506_l1
private theorem d506_l0_ok : checkDesubChildren certSigmaS1Tbl h505_st A0 0 T 0 d506_l0 = true := checkDesubChildren_cons_of d513_ok d506_l1_ok
private def d506 : DesubTree := BS 0 d506_l0
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h505_st A0 d506 = true := checkDesubTree_branchS_of rfl d506_l0_ok
private def h505 : HereWit := HD d506
private theorem h505_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T,T,F,F,T,F] h505 = true := checkHereWit_deadDesub_of (st' := h505_st) rfl d506_ok
private def h519 : HereWit := (DF 2)
private theorem h519_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,T,T,F,F,T,F] h519 = true := rfl
private def t520 : ShortTree := PF
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,T,T,F,F,T,F] t520 = true := rfl
private def h522_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d523_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d523_tl_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 7 d523_tl = true := rfl
private def d524 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 6) d524 = true := rfl
private def d523_l6 : List DesubTree := d524 :: d523_tl
private theorem d523_l6_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 6 d523_l6 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d525 : DesubTree := (DL 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 5) d525 = true := rfl
private def d523_l5 : List DesubTree := d525 :: d523_l6
private theorem d523_l5_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 5 d523_l5 = true := checkDesubChildren_cons_of d525_ok d523_l6_ok
private def d526 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 4) d526 = true := rfl
private def d523_l4 : List DesubTree := d526 :: d523_l5
private theorem d523_l4_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 4 d523_l4 = true := checkDesubChildren_cons_of d526_ok d523_l5_ok
private def d527 : DesubTree := (DL 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 3) d527 = true := rfl
private def d523_l3 : List DesubTree := d527 :: d523_l4
private theorem d523_l3_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 3 d523_l3 = true := checkDesubChildren_cons_of d527_ok d523_l4_ok
private def d528 : DesubTree := (DL 0)
private theorem d528_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 2) d528 = true := rfl
private def d523_l2 : List DesubTree := d528 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 2 d523_l2 = true := checkDesubChildren_cons_of d528_ok d523_l3_ok
private def d529 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d529_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 1) d529 = true := rfl
private def d523_l1 : List DesubTree := d529 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 1 d523_l1 = true := checkDesubChildren_cons_of d529_ok d523_l2_ok
private def d530_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d530_tl_ok : checkDesubChildren certSigmaS1Tbl h522_st (A0.setS 0 0) 1 F 4 d530_tl = true := rfl
private def d531 : DesubTree := (DG 0 1)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl h522_st ((A0.setS 0 0).setP 1 3) d531 = true := rfl
private def d530_l3 : List DesubTree := d531 :: d530_tl
private theorem d530_l3_ok : checkDesubChildren certSigmaS1Tbl h522_st (A0.setS 0 0) 1 F 3 d530_l3 = true := checkDesubChildren_cons_of d531_ok d530_tl_ok
private def d532 : DesubTree := (DG 0 1)
private theorem d532_ok : checkDesubTree certSigmaS1Tbl h522_st ((A0.setS 0 0).setP 1 2) d532 = true := rfl
private def d530_l2 : List DesubTree := d532 :: d530_l3
private theorem d530_l2_ok : checkDesubChildren certSigmaS1Tbl h522_st (A0.setS 0 0) 1 F 2 d530_l2 = true := checkDesubChildren_cons_of d532_ok d530_l3_ok
private def d533 : DesubTree := (DG 0 1)
private theorem d533_ok : checkDesubTree certSigmaS1Tbl h522_st ((A0.setS 0 0).setP 1 1) d533 = true := rfl
private def d530_l1 : List DesubTree := d533 :: d530_l2
private theorem d530_l1_ok : checkDesubChildren certSigmaS1Tbl h522_st (A0.setS 0 0) 1 F 1 d530_l1 = true := checkDesubChildren_cons_of d533_ok d530_l2_ok
private def d534 : DesubTree := (DG 0 1)
private theorem d534_ok : checkDesubTree certSigmaS1Tbl h522_st ((A0.setS 0 0).setP 1 0) d534 = true := rfl
private def d530_l0 : List DesubTree := d534 :: d530_l1
private theorem d530_l0_ok : checkDesubChildren certSigmaS1Tbl h522_st (A0.setS 0 0) 1 F 0 d530_l0 = true := checkDesubChildren_cons_of d534_ok d530_l1_ok
private def d530 : DesubTree := BP 1 d530_l0
private theorem d530_ok : checkDesubTree certSigmaS1Tbl h522_st (A0.setS 0 0) d530 = true := checkDesubTree_branchP_of rfl d530_l0_ok
private def d523_l0 : List DesubTree := d530 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS1Tbl h522_st A0 0 T 0 d523_l0 = true := checkDesubChildren_cons_of d530_ok d523_l1_ok
private def d523 : DesubTree := BS 0 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h522_st A0 d523 = true := checkDesubTree_branchS_of rfl d523_l0_ok
private def h522 : HereWit := HD d523
private theorem h522_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,T,T,F,F,T,F] h522 = true := checkHereWit_deadDesub_of (st' := h522_st) rfl d523_ok
private def h536_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d537_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d537_tl_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 7 d537_tl = true := rfl
private def d538 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 6) d538 = true := rfl
private def d537_l6 : List DesubTree := d538 :: d537_tl
private theorem d537_l6_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 6 d537_l6 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 5) d539 = true := rfl
private def d537_l5 : List DesubTree := d539 :: d537_l6
private theorem d537_l5_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 5 d537_l5 = true := checkDesubChildren_cons_of d539_ok d537_l6_ok
private def d540 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 4) d540 = true := rfl
private def d537_l4 : List DesubTree := d540 :: d537_l5
private theorem d537_l4_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 4 d537_l4 = true := checkDesubChildren_cons_of d540_ok d537_l5_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 3) d541 = true := rfl
private def d537_l3 : List DesubTree := d541 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 3 d537_l3 = true := checkDesubChildren_cons_of d541_ok d537_l4_ok
private def d542 : DesubTree := (DL 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 2) d542 = true := rfl
private def d537_l2 : List DesubTree := d542 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 2 d537_l2 = true := checkDesubChildren_cons_of d542_ok d537_l3_ok
private def d543 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 1) d543 = true := rfl
private def d537_l1 : List DesubTree := d543 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 1 d537_l1 = true := checkDesubChildren_cons_of d543_ok d537_l2_ok
private def d544_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d544_tl_ok : checkDesubChildren certSigmaS1Tbl h536_st (A0.setS 0 0) 1 F 4 d544_tl = true := rfl
private def d545 : DesubTree := (DG 0 1)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h536_st ((A0.setS 0 0).setP 1 3) d545 = true := rfl
private def d544_l3 : List DesubTree := d545 :: d544_tl
private theorem d544_l3_ok : checkDesubChildren certSigmaS1Tbl h536_st (A0.setS 0 0) 1 F 3 d544_l3 = true := checkDesubChildren_cons_of d545_ok d544_tl_ok
private def d546 : DesubTree := (DG 0 1)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h536_st ((A0.setS 0 0).setP 1 2) d546 = true := rfl
private def d544_l2 : List DesubTree := d546 :: d544_l3
private theorem d544_l2_ok : checkDesubChildren certSigmaS1Tbl h536_st (A0.setS 0 0) 1 F 2 d544_l2 = true := checkDesubChildren_cons_of d546_ok d544_l3_ok
private def d547 : DesubTree := (DG 0 1)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h536_st ((A0.setS 0 0).setP 1 1) d547 = true := rfl
private def d544_l1 : List DesubTree := d547 :: d544_l2
private theorem d544_l1_ok : checkDesubChildren certSigmaS1Tbl h536_st (A0.setS 0 0) 1 F 1 d544_l1 = true := checkDesubChildren_cons_of d547_ok d544_l2_ok
private def d548 : DesubTree := (DG 0 1)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl h536_st ((A0.setS 0 0).setP 1 0) d548 = true := rfl
private def d544_l0 : List DesubTree := d548 :: d544_l1
private theorem d544_l0_ok : checkDesubChildren certSigmaS1Tbl h536_st (A0.setS 0 0) 1 F 0 d544_l0 = true := checkDesubChildren_cons_of d548_ok d544_l1_ok
private def d544 : DesubTree := BP 1 d544_l0
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h536_st (A0.setS 0 0) d544 = true := checkDesubTree_branchP_of rfl d544_l0_ok
private def d537_l0 : List DesubTree := d544 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS1Tbl h536_st A0 0 T 0 d537_l0 = true := checkDesubChildren_cons_of d544_ok d537_l1_ok
private def d537 : DesubTree := BS 0 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h536_st A0 d537 = true := checkDesubTree_branchS_of rfl d537_l0_ok
private def h536 : HereWit := HD d537
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,F,T,T,F,F,T,F] h536 = true := checkHereWit_deadDesub_of (st' := h536_st) rfl d537_ok
private def t535 : ShortTree := SL h536
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t535 = true := checkShortTree_leaf_of rfl h536_ok
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t549 = true := rfl
private def t521 : ShortTree := SN (some h522) t535 t549
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,T,T,F,F,T,F] t521 = true := checkShortTree_node_of h522_ok t535_ok t549_ok
private def t518 : ShortTree := SN (some h519) t520 t521
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T,T,F,F,T,F] t518 = true := checkShortTree_node_of h519_ok t520_ok t521_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T,T,F,F,T,F] t550 = true := rfl
private def t504 : ShortTree := SN (some h505) t518 t550
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T,T,F,F,T,F] t504 = true := checkShortTree_node_of h505_ok t518_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T,T,F,F,T,F] t551 = true := rfl
private def t490 : ShortTree := SN (some h491) t504 t551
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F] t490 = true := checkShortTree_node_of h491_ok t504_ok t551_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t552 : ShortTree := PF
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F] t552 = true := rfl
private def t473 : ShortTree := SN (some h474) t487 t552
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F] t473 = true := checkShortTree_node_of h474_ok t487_ok t552_ok
private def t391 : ShortTree := SN (some h392) t405 t473
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F] t391 = true := checkShortTree_node_of h392_ok t405_ok t473_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t553 : ShortTree := PF
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F] t553 = true := rfl
private def t374 : ShortTree := SN (some h375) t388 t553
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F] t374 = true := checkShortTree_node_of h375_ok t388_ok t553_ok
private def t554 : ShortTree := (PR 2 2)
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F] t554 = true := rfl
private def t360 : ShortTree := SN (some h361) t374 t554
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F] t360 = true := checkShortTree_node_of h361_ok t374_ok t554_ok
private def t1 : ShortTree := SN (some h2) t3 t360
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t360_ok
private def h556 : HereWit := (HS (SW 2667 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h556_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T] h556 = true := rfl
private def h558_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 7)
private def d559_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 7 d559_tl = true := rfl
private def d560 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 6) d560 = true := rfl
private def d559_l6 : List DesubTree := d560 :: d559_tl
private theorem d559_l6_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 6 d559_l6 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 5) d561 = true := rfl
private def d559_l5 : List DesubTree := d561 :: d559_l6
private theorem d559_l5_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 5 d559_l5 = true := checkDesubChildren_cons_of d561_ok d559_l6_ok
private def d562 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 4) d562 = true := rfl
private def d559_l4 : List DesubTree := d562 :: d559_l5
private theorem d559_l4_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 4 d559_l4 = true := checkDesubChildren_cons_of d562_ok d559_l5_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 3) d563 = true := rfl
private def d559_l3 : List DesubTree := d563 :: d559_l4
private theorem d559_l3_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 3 d559_l3 = true := checkDesubChildren_cons_of d563_ok d559_l4_ok
private def d564 : DesubTree := (DL 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 2) d564 = true := rfl
private def d559_l2 : List DesubTree := d564 :: d559_l3
private theorem d559_l2_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 2 d559_l2 = true := checkDesubChildren_cons_of d564_ok d559_l3_ok
private def d565 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 1) d565 = true := rfl
private def d559_l1 : List DesubTree := d565 :: d559_l2
private theorem d559_l1_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 1 d559_l1 = true := checkDesubChildren_cons_of d565_ok d559_l2_ok
private def d566_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d566_tl_ok : checkDesubChildren certSigmaS1Tbl h558_st (A0.setS 0 0) 1 F 4 d566_tl = true := rfl
private def d567 : DesubTree := (DG 0 1)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h558_st ((A0.setS 0 0).setP 1 3) d567 = true := rfl
private def d566_l3 : List DesubTree := d567 :: d566_tl
private theorem d566_l3_ok : checkDesubChildren certSigmaS1Tbl h558_st (A0.setS 0 0) 1 F 3 d566_l3 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d568 : DesubTree := (DG 0 1)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h558_st ((A0.setS 0 0).setP 1 2) d568 = true := rfl
private def d566_l2 : List DesubTree := d568 :: d566_l3
private theorem d566_l2_ok : checkDesubChildren certSigmaS1Tbl h558_st (A0.setS 0 0) 1 F 2 d566_l2 = true := checkDesubChildren_cons_of d568_ok d566_l3_ok
private def d569 : DesubTree := (DG 0 1)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h558_st ((A0.setS 0 0).setP 1 1) d569 = true := rfl
private def d566_l1 : List DesubTree := d569 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS1Tbl h558_st (A0.setS 0 0) 1 F 1 d566_l1 = true := checkDesubChildren_cons_of d569_ok d566_l2_ok
private def d570 : DesubTree := (DG 0 1)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h558_st ((A0.setS 0 0).setP 1 0) d570 = true := rfl
private def d566_l0 : List DesubTree := d570 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS1Tbl h558_st (A0.setS 0 0) 1 F 0 d566_l0 = true := checkDesubChildren_cons_of d570_ok d566_l1_ok
private def d566 : DesubTree := BP 1 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h558_st (A0.setS 0 0) d566 = true := checkDesubTree_branchP_of rfl d566_l0_ok
private def d559_l0 : List DesubTree := d566 :: d559_l1
private theorem d559_l0_ok : checkDesubChildren certSigmaS1Tbl h558_st A0 0 T 0 d559_l0 = true := checkDesubChildren_cons_of d566_ok d559_l1_ok
private def d559 : DesubTree := BS 0 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h558_st A0 d559 = true := checkDesubTree_branchS_of rfl d559_l0_ok
private def h558 : HereWit := HD d559
private theorem h558_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T] h558 = true := checkHereWit_deadDesub_of (st' := h558_st) rfl d559_ok
private def h572 : HereWit := (DF 2)
private theorem h572_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T] h572 = true := rfl
private def t573 : ShortTree := PF
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T] t573 = true := rfl
private def h575_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T]] [T] [])] 7)
private def d576_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d576_tl_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 7 d576_tl = true := rfl
private def d577 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 6) d577 = true := rfl
private def d576_l6 : List DesubTree := d577 :: d576_tl
private theorem d576_l6_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 6 d576_l6 = true := checkDesubChildren_cons_of d577_ok d576_tl_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 5) d578 = true := rfl
private def d576_l5 : List DesubTree := d578 :: d576_l6
private theorem d576_l5_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 5 d576_l5 = true := checkDesubChildren_cons_of d578_ok d576_l6_ok
private def d579 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 4) d579 = true := rfl
private def d576_l4 : List DesubTree := d579 :: d576_l5
private theorem d576_l4_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 4 d576_l4 = true := checkDesubChildren_cons_of d579_ok d576_l5_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 3) d580 = true := rfl
private def d576_l3 : List DesubTree := d580 :: d576_l4
private theorem d576_l3_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 3 d576_l3 = true := checkDesubChildren_cons_of d580_ok d576_l4_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 2) d581 = true := rfl
private def d576_l2 : List DesubTree := d581 :: d576_l3
private theorem d576_l2_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 2 d576_l2 = true := checkDesubChildren_cons_of d581_ok d576_l3_ok
private def d582 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 1) d582 = true := rfl
private def d576_l1 : List DesubTree := d582 :: d576_l2
private theorem d576_l1_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 1 d576_l1 = true := checkDesubChildren_cons_of d582_ok d576_l2_ok
private def d583_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl h575_st (A0.setS 0 0) 1 F 4 d583_tl = true := rfl
private def d584 : DesubTree := (DG 0 1)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h575_st ((A0.setS 0 0).setP 1 3) d584 = true := rfl
private def d583_l3 : List DesubTree := d584 :: d583_tl
private theorem d583_l3_ok : checkDesubChildren certSigmaS1Tbl h575_st (A0.setS 0 0) 1 F 3 d583_l3 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d585 : DesubTree := (DG 0 1)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h575_st ((A0.setS 0 0).setP 1 2) d585 = true := rfl
private def d583_l2 : List DesubTree := d585 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS1Tbl h575_st (A0.setS 0 0) 1 F 2 d583_l2 = true := checkDesubChildren_cons_of d585_ok d583_l3_ok
private def d586 : DesubTree := (DG 0 1)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h575_st ((A0.setS 0 0).setP 1 1) d586 = true := rfl
private def d583_l1 : List DesubTree := d586 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS1Tbl h575_st (A0.setS 0 0) 1 F 1 d583_l1 = true := checkDesubChildren_cons_of d586_ok d583_l2_ok
private def d587 : DesubTree := (DG 0 1)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h575_st ((A0.setS 0 0).setP 1 0) d587 = true := rfl
private def d583_l0 : List DesubTree := d587 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS1Tbl h575_st (A0.setS 0 0) 1 F 0 d583_l0 = true := checkDesubChildren_cons_of d587_ok d583_l1_ok
private def d583 : DesubTree := BP 1 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h575_st (A0.setS 0 0) d583 = true := checkDesubTree_branchP_of rfl d583_l0_ok
private def d576_l0 : List DesubTree := d583 :: d576_l1
private theorem d576_l0_ok : checkDesubChildren certSigmaS1Tbl h575_st A0 0 T 0 d576_l0 = true := checkDesubChildren_cons_of d583_ok d576_l1_ok
private def d576 : DesubTree := BS 0 d576_l0
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h575_st A0 d576 = true := checkDesubTree_branchS_of rfl d576_l0_ok
private def h575 : HereWit := HD d576
private theorem h575_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T] h575 = true := checkHereWit_deadDesub_of (st' := h575_st) rfl d576_ok
private def h589_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T]] [T] [])] 7)
private def d590_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 7 d590_tl = true := rfl
private def d591 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 6) d591 = true := rfl
private def d590_l6 : List DesubTree := d591 :: d590_tl
private theorem d590_l6_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 6 d590_l6 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 5) d592 = true := rfl
private def d590_l5 : List DesubTree := d592 :: d590_l6
private theorem d590_l5_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 5 d590_l5 = true := checkDesubChildren_cons_of d592_ok d590_l6_ok
private def d593 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 4) d593 = true := rfl
private def d590_l4 : List DesubTree := d593 :: d590_l5
private theorem d590_l4_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 4 d590_l4 = true := checkDesubChildren_cons_of d593_ok d590_l5_ok
private def d594 : DesubTree := (DL 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 3) d594 = true := rfl
private def d590_l3 : List DesubTree := d594 :: d590_l4
private theorem d590_l3_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 3 d590_l3 = true := checkDesubChildren_cons_of d594_ok d590_l4_ok
private def d595 : DesubTree := (DL 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 2) d595 = true := rfl
private def d590_l2 : List DesubTree := d595 :: d590_l3
private theorem d590_l2_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 2 d590_l2 = true := checkDesubChildren_cons_of d595_ok d590_l3_ok
private def d596 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 1) d596 = true := rfl
private def d590_l1 : List DesubTree := d596 :: d590_l2
private theorem d590_l1_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 1 d590_l1 = true := checkDesubChildren_cons_of d596_ok d590_l2_ok
private def d597_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d597_tl_ok : checkDesubChildren certSigmaS1Tbl h589_st (A0.setS 0 0) 1 F 4 d597_tl = true := rfl
private def d598 : DesubTree := (DG 0 1)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h589_st ((A0.setS 0 0).setP 1 3) d598 = true := rfl
private def d597_l3 : List DesubTree := d598 :: d597_tl
private theorem d597_l3_ok : checkDesubChildren certSigmaS1Tbl h589_st (A0.setS 0 0) 1 F 3 d597_l3 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d599 : DesubTree := (DG 0 1)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h589_st ((A0.setS 0 0).setP 1 2) d599 = true := rfl
private def d597_l2 : List DesubTree := d599 :: d597_l3
private theorem d597_l2_ok : checkDesubChildren certSigmaS1Tbl h589_st (A0.setS 0 0) 1 F 2 d597_l2 = true := checkDesubChildren_cons_of d599_ok d597_l3_ok
private def d600 : DesubTree := (DG 0 1)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h589_st ((A0.setS 0 0).setP 1 1) d600 = true := rfl
private def d597_l1 : List DesubTree := d600 :: d597_l2
private theorem d597_l1_ok : checkDesubChildren certSigmaS1Tbl h589_st (A0.setS 0 0) 1 F 1 d597_l1 = true := checkDesubChildren_cons_of d600_ok d597_l2_ok
private def d601 : DesubTree := (DG 0 1)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h589_st ((A0.setS 0 0).setP 1 0) d601 = true := rfl
private def d597_l0 : List DesubTree := d601 :: d597_l1
private theorem d597_l0_ok : checkDesubChildren certSigmaS1Tbl h589_st (A0.setS 0 0) 1 F 0 d597_l0 = true := checkDesubChildren_cons_of d601_ok d597_l1_ok
private def d597 : DesubTree := BP 1 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h589_st (A0.setS 0 0) d597 = true := checkDesubTree_branchP_of rfl d597_l0_ok
private def d590_l0 : List DesubTree := d597 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS1Tbl h589_st A0 0 T 0 d590_l0 = true := checkDesubChildren_cons_of d597_ok d590_l1_ok
private def d590 : DesubTree := BS 0 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h589_st A0 d590 = true := checkDesubTree_branchS_of rfl d590_l0_ok
private def h589 : HereWit := HD d590
private theorem h589_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T] h589 = true := checkHereWit_deadDesub_of (st' := h589_st) rfl d590_ok
private def h603 : HereWit := (DF 2)
private theorem h603_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,F,T] h603 = true := rfl
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,F,T] t604 = true := rfl
private def h606 : HereWit := (DF 2)
private theorem h606_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,F,T] h606 = true := rfl
private def t607 : ShortTree := PF
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,F,T] t607 = true := rfl
private def h609_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d610_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 7 d610_tl = true := rfl
private def d611 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 6) d611 = true := rfl
private def d610_l6 : List DesubTree := d611 :: d610_tl
private theorem d610_l6_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 6 d610_l6 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 5) d612 = true := rfl
private def d610_l5 : List DesubTree := d612 :: d610_l6
private theorem d610_l5_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 5 d610_l5 = true := checkDesubChildren_cons_of d612_ok d610_l6_ok
private def d613 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 4) d613 = true := rfl
private def d610_l4 : List DesubTree := d613 :: d610_l5
private theorem d610_l4_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 4 d610_l4 = true := checkDesubChildren_cons_of d613_ok d610_l5_ok
private def d614 : DesubTree := (DL 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 3) d614 = true := rfl
private def d610_l3 : List DesubTree := d614 :: d610_l4
private theorem d610_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 3 d610_l3 = true := checkDesubChildren_cons_of d614_ok d610_l4_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 2) d615 = true := rfl
private def d610_l2 : List DesubTree := d615 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 2 d610_l2 = true := checkDesubChildren_cons_of d615_ok d610_l3_ok
private def d616 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 1) d616 = true := rfl
private def d610_l1 : List DesubTree := d616 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 1 d610_l1 = true := checkDesubChildren_cons_of d616_ok d610_l2_ok
private def d617_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d617_tl_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 4 d617_tl = true := rfl
private def d618 : DesubTree := (DG 0 1)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 3) d618 = true := rfl
private def d617_l3 : List DesubTree := d618 :: d617_tl
private theorem d617_l3_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 3 d617_l3 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DG 0 1)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 2) d619 = true := rfl
private def d617_l2 : List DesubTree := d619 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 2 d617_l2 = true := checkDesubChildren_cons_of d619_ok d617_l3_ok
private def d620 : DesubTree := (DG 0 1)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 1) d620 = true := rfl
private def d617_l1 : List DesubTree := d620 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 1 d617_l1 = true := checkDesubChildren_cons_of d620_ok d617_l2_ok
private def d621 : DesubTree := (DG 0 1)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h609_st ((A0.setS 0 0).setP 1 0) d621 = true := rfl
private def d617_l0 : List DesubTree := d621 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st (A0.setS 0 0) 1 F 0 d617_l0 = true := checkDesubChildren_cons_of d621_ok d617_l1_ok
private def d617 : DesubTree := BP 1 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h609_st (A0.setS 0 0) d617 = true := checkDesubTree_branchP_of rfl d617_l0_ok
private def d610_l0 : List DesubTree := d617 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl h609_st A0 0 T 0 d610_l0 = true := checkDesubChildren_cons_of d617_ok d610_l1_ok
private def d610 : DesubTree := BS 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h609_st A0 d610 = true := checkDesubTree_branchS_of rfl d610_l0_ok
private def h609 : HereWit := HD d610
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,F,T] h609 = true := checkHereWit_deadDesub_of (st' := h609_st) rfl d610_ok
private def h623_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d624_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d624_tl_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 7 d624_tl = true := rfl
private def d625 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 6) d625 = true := rfl
private def d624_l6 : List DesubTree := d625 :: d624_tl
private theorem d624_l6_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 6 d624_l6 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d626 : DesubTree := (DL 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 5) d626 = true := rfl
private def d624_l5 : List DesubTree := d626 :: d624_l6
private theorem d624_l5_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 5 d624_l5 = true := checkDesubChildren_cons_of d626_ok d624_l6_ok
private def d627 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d627_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 4) d627 = true := rfl
private def d624_l4 : List DesubTree := d627 :: d624_l5
private theorem d624_l4_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 4 d624_l4 = true := checkDesubChildren_cons_of d627_ok d624_l5_ok
private def d628 : DesubTree := (DL 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 3) d628 = true := rfl
private def d624_l3 : List DesubTree := d628 :: d624_l4
private theorem d624_l3_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 3 d624_l3 = true := checkDesubChildren_cons_of d628_ok d624_l4_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 2) d629 = true := rfl
private def d624_l2 : List DesubTree := d629 :: d624_l3
private theorem d624_l2_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 2 d624_l2 = true := checkDesubChildren_cons_of d629_ok d624_l3_ok
private def d630 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 1) d630 = true := rfl
private def d624_l1 : List DesubTree := d630 :: d624_l2
private theorem d624_l1_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 1 d624_l1 = true := checkDesubChildren_cons_of d630_ok d624_l2_ok
private def d631_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d631_tl_ok : checkDesubChildren certSigmaS1Tbl h623_st (A0.setS 0 0) 1 F 4 d631_tl = true := rfl
private def d632 : DesubTree := (DG 0 1)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h623_st ((A0.setS 0 0).setP 1 3) d632 = true := rfl
private def d631_l3 : List DesubTree := d632 :: d631_tl
private theorem d631_l3_ok : checkDesubChildren certSigmaS1Tbl h623_st (A0.setS 0 0) 1 F 3 d631_l3 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d633 : DesubTree := (DG 0 1)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h623_st ((A0.setS 0 0).setP 1 2) d633 = true := rfl
private def d631_l2 : List DesubTree := d633 :: d631_l3
private theorem d631_l2_ok : checkDesubChildren certSigmaS1Tbl h623_st (A0.setS 0 0) 1 F 2 d631_l2 = true := checkDesubChildren_cons_of d633_ok d631_l3_ok
private def d634 : DesubTree := (DG 0 1)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h623_st ((A0.setS 0 0).setP 1 1) d634 = true := rfl
private def d631_l1 : List DesubTree := d634 :: d631_l2
private theorem d631_l1_ok : checkDesubChildren certSigmaS1Tbl h623_st (A0.setS 0 0) 1 F 1 d631_l1 = true := checkDesubChildren_cons_of d634_ok d631_l2_ok
private def d635 : DesubTree := (DG 0 1)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h623_st ((A0.setS 0 0).setP 1 0) d635 = true := rfl
private def d631_l0 : List DesubTree := d635 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS1Tbl h623_st (A0.setS 0 0) 1 F 0 d631_l0 = true := checkDesubChildren_cons_of d635_ok d631_l1_ok
private def d631 : DesubTree := BP 1 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h623_st (A0.setS 0 0) d631 = true := checkDesubTree_branchP_of rfl d631_l0_ok
private def d624_l0 : List DesubTree := d631 :: d624_l1
private theorem d624_l0_ok : checkDesubChildren certSigmaS1Tbl h623_st A0 0 T 0 d624_l0 = true := checkDesubChildren_cons_of d631_ok d624_l1_ok
private def d624 : DesubTree := BS 0 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h623_st A0 d624 = true := checkDesubTree_branchS_of rfl d624_l0_ok
private def h623 : HereWit := HD d624
private theorem h623_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,F,T] h623 = true := checkHereWit_deadDesub_of (st' := h623_st) rfl d624_ok
private def t636 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 2317 0 1 2 0 [2,0,1,3,5,4,6,7,8])))))
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,F,T] t636 = true := rfl
private def t637 : ShortTree := PF
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,F,T] t637 = true := rfl
private def t622 : ShortTree := SN (some h623) t636 t637
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,F,T] t622 = true := checkShortTree_node_of h623_ok t636_ok t637_ok
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,F,T] t638 = true := rfl
private def t608 : ShortTree := SN (some h609) t622 t638
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,F,T] t608 = true := checkShortTree_node_of h609_ok t622_ok t638_ok
private def t605 : ShortTree := SN (some h606) t607 t608
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,F,T] t605 = true := checkShortTree_node_of h606_ok t607_ok t608_ok
private def t602 : ShortTree := SN (some h603) t604 t605
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T] t602 = true := checkShortTree_node_of h603_ok t604_ok t605_ok
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T] t639 = true := rfl
private def t588 : ShortTree := SN (some h589) t602 t639
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T] t588 = true := checkShortTree_node_of h589_ok t602_ok t639_ok
private def h641 : HereWit := (HS (SW 2318 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T] h641 = true := rfl
private def h643 : HereWit := (DF 2)
private theorem h643_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T] h643 = true := rfl
private def t644 : ShortTree := (PR 2 2)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T] t644 = true := rfl
private def h646_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d647_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 7 d647_tl = true := rfl
private def d648 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 6) d648 = true := rfl
private def d647_l6 : List DesubTree := d648 :: d647_tl
private theorem d647_l6_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 6 d647_l6 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 5) d649 = true := rfl
private def d647_l5 : List DesubTree := d649 :: d647_l6
private theorem d647_l5_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 5 d647_l5 = true := checkDesubChildren_cons_of d649_ok d647_l6_ok
private def d650 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 4) d650 = true := rfl
private def d647_l4 : List DesubTree := d650 :: d647_l5
private theorem d647_l4_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 4 d647_l4 = true := checkDesubChildren_cons_of d650_ok d647_l5_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 3) d651 = true := rfl
private def d647_l3 : List DesubTree := d651 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 3 d647_l3 = true := checkDesubChildren_cons_of d651_ok d647_l4_ok
private def d652 : DesubTree := (DL 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 2) d652 = true := rfl
private def d647_l2 : List DesubTree := d652 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 2 d647_l2 = true := checkDesubChildren_cons_of d652_ok d647_l3_ok
private def d653 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 1) d653 = true := rfl
private def d647_l1 : List DesubTree := d653 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 1 d647_l1 = true := checkDesubChildren_cons_of d653_ok d647_l2_ok
private def d654_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setS 0 0) 1 F 4 d654_tl = true := rfl
private def d655 : DesubTree := (DG 0 1)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setS 0 0).setP 1 3) d655 = true := rfl
private def d654_l3 : List DesubTree := d655 :: d654_tl
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setS 0 0) 1 F 3 d654_l3 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DG 0 1)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setS 0 0).setP 1 2) d656 = true := rfl
private def d654_l2 : List DesubTree := d656 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setS 0 0) 1 F 2 d654_l2 = true := checkDesubChildren_cons_of d656_ok d654_l3_ok
private def d657 : DesubTree := (DG 0 1)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setS 0 0).setP 1 1) d657 = true := rfl
private def d654_l1 : List DesubTree := d657 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setS 0 0) 1 F 1 d654_l1 = true := checkDesubChildren_cons_of d657_ok d654_l2_ok
private def d658 : DesubTree := (DG 0 1)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h646_st ((A0.setS 0 0).setP 1 0) d658 = true := rfl
private def d654_l0 : List DesubTree := d658 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl h646_st (A0.setS 0 0) 1 F 0 d654_l0 = true := checkDesubChildren_cons_of d658_ok d654_l1_ok
private def d654 : DesubTree := BP 1 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h646_st (A0.setS 0 0) d654 = true := checkDesubTree_branchP_of rfl d654_l0_ok
private def d647_l0 : List DesubTree := d654 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS1Tbl h646_st A0 0 T 0 d647_l0 = true := checkDesubChildren_cons_of d654_ok d647_l1_ok
private def d647 : DesubTree := BS 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h646_st A0 d647 = true := checkDesubTree_branchS_of rfl d647_l0_ok
private def h646 : HereWit := HD d647
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F,T] h646 = true := checkHereWit_deadDesub_of (st' := h646_st) rfl d647_ok
private def h660_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d661_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 7 d661_tl = true := rfl
private def d662 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 6) d662 = true := rfl
private def d661_l6 : List DesubTree := d662 :: d661_tl
private theorem d661_l6_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 6 d661_l6 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d663 : DesubTree := (DL 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 5) d663 = true := rfl
private def d661_l5 : List DesubTree := d663 :: d661_l6
private theorem d661_l5_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 5 d661_l5 = true := checkDesubChildren_cons_of d663_ok d661_l6_ok
private def d664 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 4) d664 = true := rfl
private def d661_l4 : List DesubTree := d664 :: d661_l5
private theorem d661_l4_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 4 d661_l4 = true := checkDesubChildren_cons_of d664_ok d661_l5_ok
private def d665 : DesubTree := (DL 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 3) d665 = true := rfl
private def d661_l3 : List DesubTree := d665 :: d661_l4
private theorem d661_l3_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 3 d661_l3 = true := checkDesubChildren_cons_of d665_ok d661_l4_ok
private def d666 : DesubTree := (DL 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 2) d666 = true := rfl
private def d661_l2 : List DesubTree := d666 :: d661_l3
private theorem d661_l2_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 2 d661_l2 = true := checkDesubChildren_cons_of d666_ok d661_l3_ok
private def d667 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d667_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 1) d667 = true := rfl
private def d661_l1 : List DesubTree := d667 :: d661_l2
private theorem d661_l1_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 1 d661_l1 = true := checkDesubChildren_cons_of d667_ok d661_l2_ok
private def d668_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d668_tl_ok : checkDesubChildren certSigmaS1Tbl h660_st (A0.setS 0 0) 1 F 4 d668_tl = true := rfl
private def d669 : DesubTree := (DG 0 1)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl h660_st ((A0.setS 0 0).setP 1 3) d669 = true := rfl
private def d668_l3 : List DesubTree := d669 :: d668_tl
private theorem d668_l3_ok : checkDesubChildren certSigmaS1Tbl h660_st (A0.setS 0 0) 1 F 3 d668_l3 = true := checkDesubChildren_cons_of d669_ok d668_tl_ok
private def d670 : DesubTree := (DG 0 1)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl h660_st ((A0.setS 0 0).setP 1 2) d670 = true := rfl
private def d668_l2 : List DesubTree := d670 :: d668_l3
private theorem d668_l2_ok : checkDesubChildren certSigmaS1Tbl h660_st (A0.setS 0 0) 1 F 2 d668_l2 = true := checkDesubChildren_cons_of d670_ok d668_l3_ok
private def d671 : DesubTree := (DG 0 1)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl h660_st ((A0.setS 0 0).setP 1 1) d671 = true := rfl
private def d668_l1 : List DesubTree := d671 :: d668_l2
private theorem d668_l1_ok : checkDesubChildren certSigmaS1Tbl h660_st (A0.setS 0 0) 1 F 1 d668_l1 = true := checkDesubChildren_cons_of d671_ok d668_l2_ok
private def d672 : DesubTree := (DG 0 1)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl h660_st ((A0.setS 0 0).setP 1 0) d672 = true := rfl
private def d668_l0 : List DesubTree := d672 :: d668_l1
private theorem d668_l0_ok : checkDesubChildren certSigmaS1Tbl h660_st (A0.setS 0 0) 1 F 0 d668_l0 = true := checkDesubChildren_cons_of d672_ok d668_l1_ok
private def d668 : DesubTree := BP 1 d668_l0
private theorem d668_ok : checkDesubTree certSigmaS1Tbl h660_st (A0.setS 0 0) d668 = true := checkDesubTree_branchP_of rfl d668_l0_ok
private def d661_l0 : List DesubTree := d668 :: d661_l1
private theorem d661_l0_ok : checkDesubChildren certSigmaS1Tbl h660_st A0 0 T 0 d661_l0 = true := checkDesubChildren_cons_of d668_ok d661_l1_ok
private def d661 : DesubTree := BS 0 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h660_st A0 d661 = true := checkDesubTree_branchS_of rfl d661_l0_ok
private def h660 : HereWit := HD d661
private theorem h660_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T,T,F,F,T] h660 = true := checkHereWit_deadDesub_of (st' := h660_st) rfl d661_ok
private def h674 : HereWit := (DF 2)
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,T,T,F,F,T] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,T,T,F,F,T] t675 = true := rfl
private def h677_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d678_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d678_tl_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 7 d678_tl = true := rfl
private def d679 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 6) d679 = true := rfl
private def d678_l6 : List DesubTree := d679 :: d678_tl
private theorem d678_l6_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 6 d678_l6 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d680 : DesubTree := (DL 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 5) d680 = true := rfl
private def d678_l5 : List DesubTree := d680 :: d678_l6
private theorem d678_l5_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 5 d678_l5 = true := checkDesubChildren_cons_of d680_ok d678_l6_ok
private def d681 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 4) d681 = true := rfl
private def d678_l4 : List DesubTree := d681 :: d678_l5
private theorem d678_l4_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 4 d678_l4 = true := checkDesubChildren_cons_of d681_ok d678_l5_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 3) d682 = true := rfl
private def d678_l3 : List DesubTree := d682 :: d678_l4
private theorem d678_l3_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 3 d678_l3 = true := checkDesubChildren_cons_of d682_ok d678_l4_ok
private def d683 : DesubTree := (DL 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 2) d683 = true := rfl
private def d678_l2 : List DesubTree := d683 :: d678_l3
private theorem d678_l2_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 2 d678_l2 = true := checkDesubChildren_cons_of d683_ok d678_l3_ok
private def d684 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d684_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 1) d684 = true := rfl
private def d678_l1 : List DesubTree := d684 :: d678_l2
private theorem d678_l1_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 1 d678_l1 = true := checkDesubChildren_cons_of d684_ok d678_l2_ok
private def d685_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d685_tl_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setS 0 0) 1 F 4 d685_tl = true := rfl
private def d686 : DesubTree := (DG 0 1)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setS 0 0).setP 1 3) d686 = true := rfl
private def d685_l3 : List DesubTree := d686 :: d685_tl
private theorem d685_l3_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setS 0 0) 1 F 3 d685_l3 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d687 : DesubTree := (DG 0 1)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setS 0 0).setP 1 2) d687 = true := rfl
private def d685_l2 : List DesubTree := d687 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setS 0 0) 1 F 2 d685_l2 = true := checkDesubChildren_cons_of d687_ok d685_l3_ok
private def d688 : DesubTree := (DG 0 1)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setS 0 0).setP 1 1) d688 = true := rfl
private def d685_l1 : List DesubTree := d688 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setS 0 0) 1 F 1 d685_l1 = true := checkDesubChildren_cons_of d688_ok d685_l2_ok
private def d689 : DesubTree := (DG 0 1)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h677_st ((A0.setS 0 0).setP 1 0) d689 = true := rfl
private def d685_l0 : List DesubTree := d689 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS1Tbl h677_st (A0.setS 0 0) 1 F 0 d685_l0 = true := checkDesubChildren_cons_of d689_ok d685_l1_ok
private def d685 : DesubTree := BP 1 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h677_st (A0.setS 0 0) d685 = true := checkDesubTree_branchP_of rfl d685_l0_ok
private def d678_l0 : List DesubTree := d685 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS1Tbl h677_st A0 0 T 0 d678_l0 = true := checkDesubChildren_cons_of d685_ok d678_l1_ok
private def d678 : DesubTree := BS 0 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h677_st A0 d678 = true := checkDesubTree_branchS_of rfl d678_l0_ok
private def h677 : HereWit := HD d678
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,T,T,F,F,T] h677 = true := checkHereWit_deadDesub_of (st' := h677_st) rfl d678_ok
private def h691_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d692_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 7 d692_tl = true := rfl
private def d693 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d693_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 6) d693 = true := rfl
private def d692_l6 : List DesubTree := d693 :: d692_tl
private theorem d692_l6_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 6 d692_l6 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 5) d694 = true := rfl
private def d692_l5 : List DesubTree := d694 :: d692_l6
private theorem d692_l5_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 5 d692_l5 = true := checkDesubChildren_cons_of d694_ok d692_l6_ok
private def d695 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d695_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 4) d695 = true := rfl
private def d692_l4 : List DesubTree := d695 :: d692_l5
private theorem d692_l4_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 4 d692_l4 = true := checkDesubChildren_cons_of d695_ok d692_l5_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 3) d696 = true := rfl
private def d692_l3 : List DesubTree := d696 :: d692_l4
private theorem d692_l3_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 3 d692_l3 = true := checkDesubChildren_cons_of d696_ok d692_l4_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 2) d697 = true := rfl
private def d692_l2 : List DesubTree := d697 :: d692_l3
private theorem d692_l2_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 2 d692_l2 = true := checkDesubChildren_cons_of d697_ok d692_l3_ok
private def d698 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d698_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 1) d698 = true := rfl
private def d692_l1 : List DesubTree := d698 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 1 d692_l1 = true := checkDesubChildren_cons_of d698_ok d692_l2_ok
private def d699_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d699_tl_ok : checkDesubChildren certSigmaS1Tbl h691_st (A0.setS 0 0) 1 F 4 d699_tl = true := rfl
private def d700 : DesubTree := (DG 0 1)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl h691_st ((A0.setS 0 0).setP 1 3) d700 = true := rfl
private def d699_l3 : List DesubTree := d700 :: d699_tl
private theorem d699_l3_ok : checkDesubChildren certSigmaS1Tbl h691_st (A0.setS 0 0) 1 F 3 d699_l3 = true := checkDesubChildren_cons_of d700_ok d699_tl_ok
private def d701 : DesubTree := (DG 0 1)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl h691_st ((A0.setS 0 0).setP 1 2) d701 = true := rfl
private def d699_l2 : List DesubTree := d701 :: d699_l3
private theorem d699_l2_ok : checkDesubChildren certSigmaS1Tbl h691_st (A0.setS 0 0) 1 F 2 d699_l2 = true := checkDesubChildren_cons_of d701_ok d699_l3_ok
private def d702 : DesubTree := (DG 0 1)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl h691_st ((A0.setS 0 0).setP 1 1) d702 = true := rfl
private def d699_l1 : List DesubTree := d702 :: d699_l2
private theorem d699_l1_ok : checkDesubChildren certSigmaS1Tbl h691_st (A0.setS 0 0) 1 F 1 d699_l1 = true := checkDesubChildren_cons_of d702_ok d699_l2_ok
private def d703 : DesubTree := (DG 0 1)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl h691_st ((A0.setS 0 0).setP 1 0) d703 = true := rfl
private def d699_l0 : List DesubTree := d703 :: d699_l1
private theorem d699_l0_ok : checkDesubChildren certSigmaS1Tbl h691_st (A0.setS 0 0) 1 F 0 d699_l0 = true := checkDesubChildren_cons_of d703_ok d699_l1_ok
private def d699 : DesubTree := BP 1 d699_l0
private theorem d699_ok : checkDesubTree certSigmaS1Tbl h691_st (A0.setS 0 0) d699 = true := checkDesubTree_branchP_of rfl d699_l0_ok
private def d692_l0 : List DesubTree := d699 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl h691_st A0 0 T 0 d692_l0 = true := checkDesubChildren_cons_of d699_ok d692_l1_ok
private def d692 : DesubTree := BS 0 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h691_st A0 d692 = true := checkDesubTree_branchS_of rfl d692_l0_ok
private def h691 : HereWit := HD d692
private theorem h691_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,F,T,T,F,F,T] h691 = true := checkHereWit_deadDesub_of (st' := h691_st) rfl d692_ok
private def t704 : ShortTree := (SL (DF 2))
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t704 = true := rfl
private def t705 : ShortTree := PF
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t705 = true := rfl
private def t690 : ShortTree := SN (some h691) t704 t705
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,T,T,F,F,T] t690 = true := checkShortTree_node_of h691_ok t704_ok t705_ok
private def t706 : ShortTree := (SN (some (HS (SW 2319 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (SL (DF 2)) PF)
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,T,T,F,F,T] t706 = true := rfl
private def t676 : ShortTree := SN (some h677) t690 t706
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,T,T,F,F,T] t676 = true := checkShortTree_node_of h677_ok t690_ok t706_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T,T,F,F,T] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t707 : ShortTree := PF
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T,T,F,F,T] t707 = true := rfl
private def t659 : ShortTree := SN (some h660) t673 t707
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T,T,F,F,T] t659 = true := checkShortTree_node_of h660_ok t673_ok t707_ok
private def t708 : ShortTree := PF
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T,T,F,F,T] t708 = true := rfl
private def t645 : ShortTree := SN (some h646) t659 t708
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T] t645 = true := checkShortTree_node_of h646_ok t659_ok t708_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def t709 : ShortTree := PF
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T] t709 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t709
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t709_ok
private def t574 : ShortTree := SN (some h575) t588 t640
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T] t574 = true := checkShortTree_node_of h575_ok t588_ok t640_ok
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def h711_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T]] [T] [])] 7)
private def d712_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d712_tl_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 7 d712_tl = true := rfl
private def d713 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 6) d713 = true := rfl
private def d712_l6 : List DesubTree := d713 :: d712_tl
private theorem d712_l6_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 6 d712_l6 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 5) d714 = true := rfl
private def d712_l5 : List DesubTree := d714 :: d712_l6
private theorem d712_l5_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 5 d712_l5 = true := checkDesubChildren_cons_of d714_ok d712_l6_ok
private def d715 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 4) d715 = true := rfl
private def d712_l4 : List DesubTree := d715 :: d712_l5
private theorem d712_l4_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 4 d712_l4 = true := checkDesubChildren_cons_of d715_ok d712_l5_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 3) d716 = true := rfl
private def d712_l3 : List DesubTree := d716 :: d712_l4
private theorem d712_l3_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 3 d712_l3 = true := checkDesubChildren_cons_of d716_ok d712_l4_ok
private def d717 : DesubTree := (DL 0)
private theorem d717_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 2) d717 = true := rfl
private def d712_l2 : List DesubTree := d717 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 2 d712_l2 = true := checkDesubChildren_cons_of d717_ok d712_l3_ok
private def d718 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d718_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 1) d718 = true := rfl
private def d712_l1 : List DesubTree := d718 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 1 d712_l1 = true := checkDesubChildren_cons_of d718_ok d712_l2_ok
private def d719_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d719_tl_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setS 0 0) 1 F 4 d719_tl = true := rfl
private def d720 : DesubTree := (DG 0 1)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setS 0 0).setP 1 3) d720 = true := rfl
private def d719_l3 : List DesubTree := d720 :: d719_tl
private theorem d719_l3_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setS 0 0) 1 F 3 d719_l3 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d721 : DesubTree := (DG 0 1)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setS 0 0).setP 1 2) d721 = true := rfl
private def d719_l2 : List DesubTree := d721 :: d719_l3
private theorem d719_l2_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setS 0 0) 1 F 2 d719_l2 = true := checkDesubChildren_cons_of d721_ok d719_l3_ok
private def d722 : DesubTree := (DG 0 1)
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setS 0 0).setP 1 1) d722 = true := rfl
private def d719_l1 : List DesubTree := d722 :: d719_l2
private theorem d719_l1_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setS 0 0) 1 F 1 d719_l1 = true := checkDesubChildren_cons_of d722_ok d719_l2_ok
private def d723 : DesubTree := (DG 0 1)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h711_st ((A0.setS 0 0).setP 1 0) d723 = true := rfl
private def d719_l0 : List DesubTree := d723 :: d719_l1
private theorem d719_l0_ok : checkDesubChildren certSigmaS1Tbl h711_st (A0.setS 0 0) 1 F 0 d719_l0 = true := checkDesubChildren_cons_of d723_ok d719_l1_ok
private def d719 : DesubTree := BP 1 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS1Tbl h711_st (A0.setS 0 0) d719 = true := checkDesubTree_branchP_of rfl d719_l0_ok
private def d712_l0 : List DesubTree := d719 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS1Tbl h711_st A0 0 T 0 d712_l0 = true := checkDesubChildren_cons_of d719_ok d712_l1_ok
private def d712 : DesubTree := BS 0 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h711_st A0 d712 = true := checkDesubTree_branchS_of rfl d712_l0_ok
private def h711 : HereWit := HD d712
private theorem h711_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T] h711 = true := checkHereWit_deadDesub_of (st' := h711_st) rfl d712_ok
private def h725_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T]] [T] [])] 7)
private def d726_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 7 d726_tl = true := rfl
private def d727 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d727_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 6) d727 = true := rfl
private def d726_l6 : List DesubTree := d727 :: d726_tl
private theorem d726_l6_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 6 d726_l6 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d728 : DesubTree := (DL 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 5) d728 = true := rfl
private def d726_l5 : List DesubTree := d728 :: d726_l6
private theorem d726_l5_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 5 d726_l5 = true := checkDesubChildren_cons_of d728_ok d726_l6_ok
private def d729 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d729_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 4) d729 = true := rfl
private def d726_l4 : List DesubTree := d729 :: d726_l5
private theorem d726_l4_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 4 d726_l4 = true := checkDesubChildren_cons_of d729_ok d726_l5_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 3) d730 = true := rfl
private def d726_l3 : List DesubTree := d730 :: d726_l4
private theorem d726_l3_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 3 d726_l3 = true := checkDesubChildren_cons_of d730_ok d726_l4_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 2) d731 = true := rfl
private def d726_l2 : List DesubTree := d731 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 2 d726_l2 = true := checkDesubChildren_cons_of d731_ok d726_l3_ok
private def d732 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d732_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 1) d732 = true := rfl
private def d726_l1 : List DesubTree := d732 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 1 d726_l1 = true := checkDesubChildren_cons_of d732_ok d726_l2_ok
private def d733_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d733_tl_ok : checkDesubChildren certSigmaS1Tbl h725_st (A0.setS 0 0) 1 F 4 d733_tl = true := rfl
private def d734 : DesubTree := (DG 0 1)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl h725_st ((A0.setS 0 0).setP 1 3) d734 = true := rfl
private def d733_l3 : List DesubTree := d734 :: d733_tl
private theorem d733_l3_ok : checkDesubChildren certSigmaS1Tbl h725_st (A0.setS 0 0) 1 F 3 d733_l3 = true := checkDesubChildren_cons_of d734_ok d733_tl_ok
private def d735 : DesubTree := (DG 0 1)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl h725_st ((A0.setS 0 0).setP 1 2) d735 = true := rfl
private def d733_l2 : List DesubTree := d735 :: d733_l3
private theorem d733_l2_ok : checkDesubChildren certSigmaS1Tbl h725_st (A0.setS 0 0) 1 F 2 d733_l2 = true := checkDesubChildren_cons_of d735_ok d733_l3_ok
private def d736 : DesubTree := (DG 0 1)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl h725_st ((A0.setS 0 0).setP 1 1) d736 = true := rfl
private def d733_l1 : List DesubTree := d736 :: d733_l2
private theorem d733_l1_ok : checkDesubChildren certSigmaS1Tbl h725_st (A0.setS 0 0) 1 F 1 d733_l1 = true := checkDesubChildren_cons_of d736_ok d733_l2_ok
private def d737 : DesubTree := (DG 0 1)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl h725_st ((A0.setS 0 0).setP 1 0) d737 = true := rfl
private def d733_l0 : List DesubTree := d737 :: d733_l1
private theorem d733_l0_ok : checkDesubChildren certSigmaS1Tbl h725_st (A0.setS 0 0) 1 F 0 d733_l0 = true := checkDesubChildren_cons_of d737_ok d733_l1_ok
private def d733 : DesubTree := BP 1 d733_l0
private theorem d733_ok : checkDesubTree certSigmaS1Tbl h725_st (A0.setS 0 0) d733 = true := checkDesubTree_branchP_of rfl d733_l0_ok
private def d726_l0 : List DesubTree := d733 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS1Tbl h725_st A0 0 T 0 d726_l0 = true := checkDesubChildren_cons_of d733_ok d726_l1_ok
private def d726 : DesubTree := BS 0 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS1Tbl h725_st A0 d726 = true := checkDesubTree_branchS_of rfl d726_l0_ok
private def h725 : HereWit := HD d726
private theorem h725_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T] h725 = true := checkHereWit_deadDesub_of (st' := h725_st) rfl d726_ok
private def h739 : HereWit := (DF 2)
private theorem h739_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,T] h739 = true := rfl
private def t740 : ShortTree := PF
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,T] t740 = true := rfl
private def h742_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d743_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d743_tl_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 7 d743_tl = true := rfl
private def d744 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d744_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 6) d744 = true := rfl
private def d743_l6 : List DesubTree := d744 :: d743_tl
private theorem d743_l6_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 6 d743_l6 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 5) d745 = true := rfl
private def d743_l5 : List DesubTree := d745 :: d743_l6
private theorem d743_l5_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 5 d743_l5 = true := checkDesubChildren_cons_of d745_ok d743_l6_ok
private def d746 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 4) d746 = true := rfl
private def d743_l4 : List DesubTree := d746 :: d743_l5
private theorem d743_l4_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 4 d743_l4 = true := checkDesubChildren_cons_of d746_ok d743_l5_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 3) d747 = true := rfl
private def d743_l3 : List DesubTree := d747 :: d743_l4
private theorem d743_l3_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 3 d743_l3 = true := checkDesubChildren_cons_of d747_ok d743_l4_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 2) d748 = true := rfl
private def d743_l2 : List DesubTree := d748 :: d743_l3
private theorem d743_l2_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 2 d743_l2 = true := checkDesubChildren_cons_of d748_ok d743_l3_ok
private def d749 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 1) d749 = true := rfl
private def d743_l1 : List DesubTree := d749 :: d743_l2
private theorem d743_l1_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 1 d743_l1 = true := checkDesubChildren_cons_of d749_ok d743_l2_ok
private def d750_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d750_tl_ok : checkDesubChildren certSigmaS1Tbl h742_st (A0.setS 0 0) 1 F 4 d750_tl = true := rfl
private def d751 : DesubTree := (DG 0 1)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h742_st ((A0.setS 0 0).setP 1 3) d751 = true := rfl
private def d750_l3 : List DesubTree := d751 :: d750_tl
private theorem d750_l3_ok : checkDesubChildren certSigmaS1Tbl h742_st (A0.setS 0 0) 1 F 3 d750_l3 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d752 : DesubTree := (DG 0 1)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h742_st ((A0.setS 0 0).setP 1 2) d752 = true := rfl
private def d750_l2 : List DesubTree := d752 :: d750_l3
private theorem d750_l2_ok : checkDesubChildren certSigmaS1Tbl h742_st (A0.setS 0 0) 1 F 2 d750_l2 = true := checkDesubChildren_cons_of d752_ok d750_l3_ok
private def d753 : DesubTree := (DG 0 1)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h742_st ((A0.setS 0 0).setP 1 1) d753 = true := rfl
private def d750_l1 : List DesubTree := d753 :: d750_l2
private theorem d750_l1_ok : checkDesubChildren certSigmaS1Tbl h742_st (A0.setS 0 0) 1 F 1 d750_l1 = true := checkDesubChildren_cons_of d753_ok d750_l2_ok
private def d754 : DesubTree := (DG 0 1)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h742_st ((A0.setS 0 0).setP 1 0) d754 = true := rfl
private def d750_l0 : List DesubTree := d754 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS1Tbl h742_st (A0.setS 0 0) 1 F 0 d750_l0 = true := checkDesubChildren_cons_of d754_ok d750_l1_ok
private def d750 : DesubTree := BP 1 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h742_st (A0.setS 0 0) d750 = true := checkDesubTree_branchP_of rfl d750_l0_ok
private def d743_l0 : List DesubTree := d750 :: d743_l1
private theorem d743_l0_ok : checkDesubChildren certSigmaS1Tbl h742_st A0 0 T 0 d743_l0 = true := checkDesubChildren_cons_of d750_ok d743_l1_ok
private def d743 : DesubTree := BS 0 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS1Tbl h742_st A0 d743 = true := checkDesubTree_branchS_of rfl d743_l0_ok
private def h742 : HereWit := HD d743
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,T] h742 = true := checkHereWit_deadDesub_of (st' := h742_st) rfl d743_ok
private def h756_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d757_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d757_tl_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 7 d757_tl = true := rfl
private def d758 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 6) d758 = true := rfl
private def d757_l6 : List DesubTree := d758 :: d757_tl
private theorem d757_l6_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 6 d757_l6 = true := checkDesubChildren_cons_of d758_ok d757_tl_ok
private def d759 : DesubTree := (DL 0)
private theorem d759_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 5) d759 = true := rfl
private def d757_l5 : List DesubTree := d759 :: d757_l6
private theorem d757_l5_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 5 d757_l5 = true := checkDesubChildren_cons_of d759_ok d757_l6_ok
private def d760 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 4) d760 = true := rfl
private def d757_l4 : List DesubTree := d760 :: d757_l5
private theorem d757_l4_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 4 d757_l4 = true := checkDesubChildren_cons_of d760_ok d757_l5_ok
private def d761 : DesubTree := (DL 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 3) d761 = true := rfl
private def d757_l3 : List DesubTree := d761 :: d757_l4
private theorem d757_l3_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 3 d757_l3 = true := checkDesubChildren_cons_of d761_ok d757_l4_ok
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 2) d762 = true := rfl
private def d757_l2 : List DesubTree := d762 :: d757_l3
private theorem d757_l2_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 2 d757_l2 = true := checkDesubChildren_cons_of d762_ok d757_l3_ok
private def d763 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d763_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 1) d763 = true := rfl
private def d757_l1 : List DesubTree := d763 :: d757_l2
private theorem d757_l1_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 1 d757_l1 = true := checkDesubChildren_cons_of d763_ok d757_l2_ok
private def d764_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d764_tl_ok : checkDesubChildren certSigmaS1Tbl h756_st (A0.setS 0 0) 1 F 4 d764_tl = true := rfl
private def d765 : DesubTree := (DG 0 1)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl h756_st ((A0.setS 0 0).setP 1 3) d765 = true := rfl
private def d764_l3 : List DesubTree := d765 :: d764_tl
private theorem d764_l3_ok : checkDesubChildren certSigmaS1Tbl h756_st (A0.setS 0 0) 1 F 3 d764_l3 = true := checkDesubChildren_cons_of d765_ok d764_tl_ok
private def d766 : DesubTree := (DG 0 1)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl h756_st ((A0.setS 0 0).setP 1 2) d766 = true := rfl
private def d764_l2 : List DesubTree := d766 :: d764_l3
private theorem d764_l2_ok : checkDesubChildren certSigmaS1Tbl h756_st (A0.setS 0 0) 1 F 2 d764_l2 = true := checkDesubChildren_cons_of d766_ok d764_l3_ok
private def d767 : DesubTree := (DG 0 1)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl h756_st ((A0.setS 0 0).setP 1 1) d767 = true := rfl
private def d764_l1 : List DesubTree := d767 :: d764_l2
private theorem d764_l1_ok : checkDesubChildren certSigmaS1Tbl h756_st (A0.setS 0 0) 1 F 1 d764_l1 = true := checkDesubChildren_cons_of d767_ok d764_l2_ok
private def d768 : DesubTree := (DG 0 1)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl h756_st ((A0.setS 0 0).setP 1 0) d768 = true := rfl
private def d764_l0 : List DesubTree := d768 :: d764_l1
private theorem d764_l0_ok : checkDesubChildren certSigmaS1Tbl h756_st (A0.setS 0 0) 1 F 0 d764_l0 = true := checkDesubChildren_cons_of d768_ok d764_l1_ok
private def d764 : DesubTree := BP 1 d764_l0
private theorem d764_ok : checkDesubTree certSigmaS1Tbl h756_st (A0.setS 0 0) d764 = true := checkDesubTree_branchP_of rfl d764_l0_ok
private def d757_l0 : List DesubTree := d764 :: d757_l1
private theorem d757_l0_ok : checkDesubChildren certSigmaS1Tbl h756_st A0 0 T 0 d757_l0 = true := checkDesubChildren_cons_of d764_ok d757_l1_ok
private def d757 : DesubTree := BS 0 d757_l0
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h756_st A0 d757 = true := checkDesubTree_branchS_of rfl d757_l0_ok
private def h756 : HereWit := HD d757
private theorem h756_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,F,T,F,T] h756 = true := checkHereWit_deadDesub_of (st' := h756_st) rfl d757_ok
private def h770 : HereWit := (DF 2)
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,F,T,F,T] h770 = true := rfl
private def t771 : ShortTree := PF
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,F,T,F,T] t771 = true := rfl
private def h773 : HereWit := (DF 2)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,F,T,F,T] h773 = true := rfl
private def t774 : ShortTree := PF
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,F,T,F,T] t774 = true := rfl
private def h776_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d777_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d777_tl_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 7 d777_tl = true := rfl
private def d778 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 6) d778 = true := rfl
private def d777_l6 : List DesubTree := d778 :: d777_tl
private theorem d777_l6_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 6 d777_l6 = true := checkDesubChildren_cons_of d778_ok d777_tl_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 5) d779 = true := rfl
private def d777_l5 : List DesubTree := d779 :: d777_l6
private theorem d777_l5_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 5 d777_l5 = true := checkDesubChildren_cons_of d779_ok d777_l6_ok
private def d780 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 4) d780 = true := rfl
private def d777_l4 : List DesubTree := d780 :: d777_l5
private theorem d777_l4_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 4 d777_l4 = true := checkDesubChildren_cons_of d780_ok d777_l5_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 3) d781 = true := rfl
private def d777_l3 : List DesubTree := d781 :: d777_l4
private theorem d777_l3_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 3 d777_l3 = true := checkDesubChildren_cons_of d781_ok d777_l4_ok
private def d782 : DesubTree := (DL 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 2) d782 = true := rfl
private def d777_l2 : List DesubTree := d782 :: d777_l3
private theorem d777_l2_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 2 d777_l2 = true := checkDesubChildren_cons_of d782_ok d777_l3_ok
private def d783 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d783_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 1) d783 = true := rfl
private def d777_l1 : List DesubTree := d783 :: d777_l2
private theorem d777_l1_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 1 d777_l1 = true := checkDesubChildren_cons_of d783_ok d777_l2_ok
private def d784_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d784_tl_ok : checkDesubChildren certSigmaS1Tbl h776_st (A0.setS 0 0) 1 F 4 d784_tl = true := rfl
private def d785 : DesubTree := (DG 0 1)
private theorem d785_ok : checkDesubTree certSigmaS1Tbl h776_st ((A0.setS 0 0).setP 1 3) d785 = true := rfl
private def d784_l3 : List DesubTree := d785 :: d784_tl
private theorem d784_l3_ok : checkDesubChildren certSigmaS1Tbl h776_st (A0.setS 0 0) 1 F 3 d784_l3 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d786 : DesubTree := (DG 0 1)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl h776_st ((A0.setS 0 0).setP 1 2) d786 = true := rfl
private def d784_l2 : List DesubTree := d786 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS1Tbl h776_st (A0.setS 0 0) 1 F 2 d784_l2 = true := checkDesubChildren_cons_of d786_ok d784_l3_ok
private def d787 : DesubTree := (DG 0 1)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl h776_st ((A0.setS 0 0).setP 1 1) d787 = true := rfl
private def d784_l1 : List DesubTree := d787 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS1Tbl h776_st (A0.setS 0 0) 1 F 1 d784_l1 = true := checkDesubChildren_cons_of d787_ok d784_l2_ok
private def d788 : DesubTree := (DG 0 1)
private theorem d788_ok : checkDesubTree certSigmaS1Tbl h776_st ((A0.setS 0 0).setP 1 0) d788 = true := rfl
private def d784_l0 : List DesubTree := d788 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS1Tbl h776_st (A0.setS 0 0) 1 F 0 d784_l0 = true := checkDesubChildren_cons_of d788_ok d784_l1_ok
private def d784 : DesubTree := BP 1 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS1Tbl h776_st (A0.setS 0 0) d784 = true := checkDesubTree_branchP_of rfl d784_l0_ok
private def d777_l0 : List DesubTree := d784 :: d777_l1
private theorem d777_l0_ok : checkDesubChildren certSigmaS1Tbl h776_st A0 0 T 0 d777_l0 = true := checkDesubChildren_cons_of d784_ok d777_l1_ok
private def d777 : DesubTree := BS 0 d777_l0
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h776_st A0 d777 = true := checkDesubTree_branchS_of rfl d777_l0_ok
private def h776 : HereWit := HD d777
private theorem h776_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,F,T,F,T] h776 = true := checkHereWit_deadDesub_of (st' := h776_st) rfl d777_ok
private def h790_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d791_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 7 d791_tl = true := rfl
private def d792 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 6) d792 = true := rfl
private def d791_l6 : List DesubTree := d792 :: d791_tl
private theorem d791_l6_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 6 d791_l6 = true := checkDesubChildren_cons_of d792_ok d791_tl_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 5) d793 = true := rfl
private def d791_l5 : List DesubTree := d793 :: d791_l6
private theorem d791_l5_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 5 d791_l5 = true := checkDesubChildren_cons_of d793_ok d791_l6_ok
private def d794 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 4) d794 = true := rfl
private def d791_l4 : List DesubTree := d794 :: d791_l5
private theorem d791_l4_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 4 d791_l4 = true := checkDesubChildren_cons_of d794_ok d791_l5_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 3) d795 = true := rfl
private def d791_l3 : List DesubTree := d795 :: d791_l4
private theorem d791_l3_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 3 d791_l3 = true := checkDesubChildren_cons_of d795_ok d791_l4_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 2) d796 = true := rfl
private def d791_l2 : List DesubTree := d796 :: d791_l3
private theorem d791_l2_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 2 d791_l2 = true := checkDesubChildren_cons_of d796_ok d791_l3_ok
private def d797 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d797_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 1) d797 = true := rfl
private def d791_l1 : List DesubTree := d797 :: d791_l2
private theorem d791_l1_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 1 d791_l1 = true := checkDesubChildren_cons_of d797_ok d791_l2_ok
private def d798_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d798_tl_ok : checkDesubChildren certSigmaS1Tbl h790_st (A0.setS 0 0) 1 F 4 d798_tl = true := rfl
private def d799 : DesubTree := (DG 0 1)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl h790_st ((A0.setS 0 0).setP 1 3) d799 = true := rfl
private def d798_l3 : List DesubTree := d799 :: d798_tl
private theorem d798_l3_ok : checkDesubChildren certSigmaS1Tbl h790_st (A0.setS 0 0) 1 F 3 d798_l3 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d800 : DesubTree := (DG 0 1)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl h790_st ((A0.setS 0 0).setP 1 2) d800 = true := rfl
private def d798_l2 : List DesubTree := d800 :: d798_l3
private theorem d798_l2_ok : checkDesubChildren certSigmaS1Tbl h790_st (A0.setS 0 0) 1 F 2 d798_l2 = true := checkDesubChildren_cons_of d800_ok d798_l3_ok
private def d801 : DesubTree := (DG 0 1)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl h790_st ((A0.setS 0 0).setP 1 1) d801 = true := rfl
private def d798_l1 : List DesubTree := d801 :: d798_l2
private theorem d798_l1_ok : checkDesubChildren certSigmaS1Tbl h790_st (A0.setS 0 0) 1 F 1 d798_l1 = true := checkDesubChildren_cons_of d801_ok d798_l2_ok
private def d802 : DesubTree := (DG 0 1)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl h790_st ((A0.setS 0 0).setP 1 0) d802 = true := rfl
private def d798_l0 : List DesubTree := d802 :: d798_l1
private theorem d798_l0_ok : checkDesubChildren certSigmaS1Tbl h790_st (A0.setS 0 0) 1 F 0 d798_l0 = true := checkDesubChildren_cons_of d802_ok d798_l1_ok
private def d798 : DesubTree := BP 1 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS1Tbl h790_st (A0.setS 0 0) d798 = true := checkDesubTree_branchP_of rfl d798_l0_ok
private def d791_l0 : List DesubTree := d798 :: d791_l1
private theorem d791_l0_ok : checkDesubChildren certSigmaS1Tbl h790_st A0 0 T 0 d791_l0 = true := checkDesubChildren_cons_of d798_ok d791_l1_ok
private def d791 : DesubTree := BS 0 d791_l0
private theorem d791_ok : checkDesubTree certSigmaS1Tbl h790_st A0 d791 = true := checkDesubTree_branchS_of rfl d791_l0_ok
private def h790 : HereWit := HD d791
private theorem h790_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,F,T,F,T] h790 = true := checkHereWit_deadDesub_of (st' := h790_st) rfl d791_ok
private def t803 : ShortTree := (SL (DF 2))
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,F,T,F,T] t803 = true := rfl
private def t804 : ShortTree := PF
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,F,T,F,T] t804 = true := rfl
private def t789 : ShortTree := SN (some h790) t803 t804
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,F,T,F,T] t789 = true := checkShortTree_node_of h790_ok t803_ok t804_ok
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,F,T,F,T] t805 = true := rfl
private def t775 : ShortTree := SN (some h776) t789 t805
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,F,T,F,T] t775 = true := checkShortTree_node_of h776_ok t789_ok t805_ok
private def t772 : ShortTree := SN (some h773) t774 t775
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,F,T,F,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t775_ok
private def t769 : ShortTree := SN (some h770) t771 t772
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,F,T,F,T] t769 = true := checkShortTree_node_of h770_ok t771_ok t772_ok
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,F,T,F,T] t806 = true := rfl
private def t755 : ShortTree := SN (some h756) t769 t806
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,F,T,F,T] t755 = true := checkShortTree_node_of h756_ok t769_ok t806_ok
private def h808_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d809_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d809_tl_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 7 d809_tl = true := rfl
private def d810 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 6) d810 = true := rfl
private def d809_l6 : List DesubTree := d810 :: d809_tl
private theorem d809_l6_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 6 d809_l6 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 5) d811 = true := rfl
private def d809_l5 : List DesubTree := d811 :: d809_l6
private theorem d809_l5_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 5 d809_l5 = true := checkDesubChildren_cons_of d811_ok d809_l6_ok
private def d812 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d812_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 4) d812 = true := rfl
private def d809_l4 : List DesubTree := d812 :: d809_l5
private theorem d809_l4_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 4 d809_l4 = true := checkDesubChildren_cons_of d812_ok d809_l5_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 3) d813 = true := rfl
private def d809_l3 : List DesubTree := d813 :: d809_l4
private theorem d809_l3_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 3 d809_l3 = true := checkDesubChildren_cons_of d813_ok d809_l4_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 2) d814 = true := rfl
private def d809_l2 : List DesubTree := d814 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 2 d809_l2 = true := checkDesubChildren_cons_of d814_ok d809_l3_ok
private def d815 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d815_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 1) d815 = true := rfl
private def d809_l1 : List DesubTree := d815 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 1 d809_l1 = true := checkDesubChildren_cons_of d815_ok d809_l2_ok
private def d816_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d816_tl_ok : checkDesubChildren certSigmaS1Tbl h808_st (A0.setS 0 0) 1 F 4 d816_tl = true := rfl
private def d817 : DesubTree := (DG 0 1)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl h808_st ((A0.setS 0 0).setP 1 3) d817 = true := rfl
private def d816_l3 : List DesubTree := d817 :: d816_tl
private theorem d816_l3_ok : checkDesubChildren certSigmaS1Tbl h808_st (A0.setS 0 0) 1 F 3 d816_l3 = true := checkDesubChildren_cons_of d817_ok d816_tl_ok
private def d818 : DesubTree := (DG 0 1)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl h808_st ((A0.setS 0 0).setP 1 2) d818 = true := rfl
private def d816_l2 : List DesubTree := d818 :: d816_l3
private theorem d816_l2_ok : checkDesubChildren certSigmaS1Tbl h808_st (A0.setS 0 0) 1 F 2 d816_l2 = true := checkDesubChildren_cons_of d818_ok d816_l3_ok
private def d819 : DesubTree := (DG 0 1)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl h808_st ((A0.setS 0 0).setP 1 1) d819 = true := rfl
private def d816_l1 : List DesubTree := d819 :: d816_l2
private theorem d816_l1_ok : checkDesubChildren certSigmaS1Tbl h808_st (A0.setS 0 0) 1 F 1 d816_l1 = true := checkDesubChildren_cons_of d819_ok d816_l2_ok
private def d820 : DesubTree := (DG 0 1)
private theorem d820_ok : checkDesubTree certSigmaS1Tbl h808_st ((A0.setS 0 0).setP 1 0) d820 = true := rfl
private def d816_l0 : List DesubTree := d820 :: d816_l1
private theorem d816_l0_ok : checkDesubChildren certSigmaS1Tbl h808_st (A0.setS 0 0) 1 F 0 d816_l0 = true := checkDesubChildren_cons_of d820_ok d816_l1_ok
private def d816 : DesubTree := BP 1 d816_l0
private theorem d816_ok : checkDesubTree certSigmaS1Tbl h808_st (A0.setS 0 0) d816 = true := checkDesubTree_branchP_of rfl d816_l0_ok
private def d809_l0 : List DesubTree := d816 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS1Tbl h808_st A0 0 T 0 d809_l0 = true := checkDesubChildren_cons_of d816_ok d809_l1_ok
private def d809 : DesubTree := BS 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS1Tbl h808_st A0 d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def h808 : HereWit := HD d809
private theorem h808_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,T,F,F,T,F,T] h808 = true := checkHereWit_deadDesub_of (st' := h808_st) rfl d809_ok
private def h822 : HereWit := (DF 2)
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,T,F,F,T,F,T] h822 = true := rfl
private def t823 : ShortTree := PF
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,T,F,F,T,F,T] t823 = true := rfl
private def h825_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d826_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d826_tl_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 7 d826_tl = true := rfl
private def d827 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d827_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 6) d827 = true := rfl
private def d826_l6 : List DesubTree := d827 :: d826_tl
private theorem d826_l6_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 6 d826_l6 = true := checkDesubChildren_cons_of d827_ok d826_tl_ok
private def d828 : DesubTree := (DL 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 5) d828 = true := rfl
private def d826_l5 : List DesubTree := d828 :: d826_l6
private theorem d826_l5_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 5 d826_l5 = true := checkDesubChildren_cons_of d828_ok d826_l6_ok
private def d829 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d829_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 4) d829 = true := rfl
private def d826_l4 : List DesubTree := d829 :: d826_l5
private theorem d826_l4_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 4 d826_l4 = true := checkDesubChildren_cons_of d829_ok d826_l5_ok
private def d830 : DesubTree := (DL 0)
private theorem d830_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 3) d830 = true := rfl
private def d826_l3 : List DesubTree := d830 :: d826_l4
private theorem d826_l3_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 3 d826_l3 = true := checkDesubChildren_cons_of d830_ok d826_l4_ok
private def d831 : DesubTree := (DL 0)
private theorem d831_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 2) d831 = true := rfl
private def d826_l2 : List DesubTree := d831 :: d826_l3
private theorem d826_l2_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 2 d826_l2 = true := checkDesubChildren_cons_of d831_ok d826_l3_ok
private def d832 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d832_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 1) d832 = true := rfl
private def d826_l1 : List DesubTree := d832 :: d826_l2
private theorem d826_l1_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 1 d826_l1 = true := checkDesubChildren_cons_of d832_ok d826_l2_ok
private def d833_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d833_tl_ok : checkDesubChildren certSigmaS1Tbl h825_st (A0.setS 0 0) 1 F 4 d833_tl = true := rfl
private def d834 : DesubTree := (DG 0 1)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl h825_st ((A0.setS 0 0).setP 1 3) d834 = true := rfl
private def d833_l3 : List DesubTree := d834 :: d833_tl
private theorem d833_l3_ok : checkDesubChildren certSigmaS1Tbl h825_st (A0.setS 0 0) 1 F 3 d833_l3 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d835 : DesubTree := (DG 0 1)
private theorem d835_ok : checkDesubTree certSigmaS1Tbl h825_st ((A0.setS 0 0).setP 1 2) d835 = true := rfl
private def d833_l2 : List DesubTree := d835 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS1Tbl h825_st (A0.setS 0 0) 1 F 2 d833_l2 = true := checkDesubChildren_cons_of d835_ok d833_l3_ok
private def d836 : DesubTree := (DG 0 1)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl h825_st ((A0.setS 0 0).setP 1 1) d836 = true := rfl
private def d833_l1 : List DesubTree := d836 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS1Tbl h825_st (A0.setS 0 0) 1 F 1 d833_l1 = true := checkDesubChildren_cons_of d836_ok d833_l2_ok
private def d837 : DesubTree := (DG 0 1)
private theorem d837_ok : checkDesubTree certSigmaS1Tbl h825_st ((A0.setS 0 0).setP 1 0) d837 = true := rfl
private def d833_l0 : List DesubTree := d837 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS1Tbl h825_st (A0.setS 0 0) 1 F 0 d833_l0 = true := checkDesubChildren_cons_of d837_ok d833_l1_ok
private def d833 : DesubTree := BP 1 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS1Tbl h825_st (A0.setS 0 0) d833 = true := checkDesubTree_branchP_of rfl d833_l0_ok
private def d826_l0 : List DesubTree := d833 :: d826_l1
private theorem d826_l0_ok : checkDesubChildren certSigmaS1Tbl h825_st A0 0 T 0 d826_l0 = true := checkDesubChildren_cons_of d833_ok d826_l1_ok
private def d826 : DesubTree := BS 0 d826_l0
private theorem d826_ok : checkDesubTree certSigmaS1Tbl h825_st A0 d826 = true := checkDesubTree_branchS_of rfl d826_l0_ok
private def h825 : HereWit := HD d826
private theorem h825_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,T,T,F,F,T,F,T] h825 = true := checkHereWit_deadDesub_of (st' := h825_st) rfl d826_ok
private def h839_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d840_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d840_tl_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 7 d840_tl = true := rfl
private def d841 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d841_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 6) d841 = true := rfl
private def d840_l6 : List DesubTree := d841 :: d840_tl
private theorem d840_l6_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 6 d840_l6 = true := checkDesubChildren_cons_of d841_ok d840_tl_ok
private def d842 : DesubTree := (DL 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 5) d842 = true := rfl
private def d840_l5 : List DesubTree := d842 :: d840_l6
private theorem d840_l5_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 5 d840_l5 = true := checkDesubChildren_cons_of d842_ok d840_l6_ok
private def d843 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d843_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 4) d843 = true := rfl
private def d840_l4 : List DesubTree := d843 :: d840_l5
private theorem d840_l4_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 4 d840_l4 = true := checkDesubChildren_cons_of d843_ok d840_l5_ok
private def d844 : DesubTree := (DL 0)
private theorem d844_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 3) d844 = true := rfl
private def d840_l3 : List DesubTree := d844 :: d840_l4
private theorem d840_l3_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 3 d840_l3 = true := checkDesubChildren_cons_of d844_ok d840_l4_ok
private def d845 : DesubTree := (DL 0)
private theorem d845_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 2) d845 = true := rfl
private def d840_l2 : List DesubTree := d845 :: d840_l3
private theorem d840_l2_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 2 d840_l2 = true := checkDesubChildren_cons_of d845_ok d840_l3_ok
private def d846 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d846_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 1) d846 = true := rfl
private def d840_l1 : List DesubTree := d846 :: d840_l2
private theorem d840_l1_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 1 d840_l1 = true := checkDesubChildren_cons_of d846_ok d840_l2_ok
private def d847_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d847_tl_ok : checkDesubChildren certSigmaS1Tbl h839_st (A0.setS 0 0) 1 F 4 d847_tl = true := rfl
private def d848 : DesubTree := (DG 0 1)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl h839_st ((A0.setS 0 0).setP 1 3) d848 = true := rfl
private def d847_l3 : List DesubTree := d848 :: d847_tl
private theorem d847_l3_ok : checkDesubChildren certSigmaS1Tbl h839_st (A0.setS 0 0) 1 F 3 d847_l3 = true := checkDesubChildren_cons_of d848_ok d847_tl_ok
private def d849 : DesubTree := (DG 0 1)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl h839_st ((A0.setS 0 0).setP 1 2) d849 = true := rfl
private def d847_l2 : List DesubTree := d849 :: d847_l3
private theorem d847_l2_ok : checkDesubChildren certSigmaS1Tbl h839_st (A0.setS 0 0) 1 F 2 d847_l2 = true := checkDesubChildren_cons_of d849_ok d847_l3_ok
private def d850 : DesubTree := (DG 0 1)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl h839_st ((A0.setS 0 0).setP 1 1) d850 = true := rfl
private def d847_l1 : List DesubTree := d850 :: d847_l2
private theorem d847_l1_ok : checkDesubChildren certSigmaS1Tbl h839_st (A0.setS 0 0) 1 F 1 d847_l1 = true := checkDesubChildren_cons_of d850_ok d847_l2_ok
private def d851 : DesubTree := (DG 0 1)
private theorem d851_ok : checkDesubTree certSigmaS1Tbl h839_st ((A0.setS 0 0).setP 1 0) d851 = true := rfl
private def d847_l0 : List DesubTree := d851 :: d847_l1
private theorem d847_l0_ok : checkDesubChildren certSigmaS1Tbl h839_st (A0.setS 0 0) 1 F 0 d847_l0 = true := checkDesubChildren_cons_of d851_ok d847_l1_ok
private def d847 : DesubTree := BP 1 d847_l0
private theorem d847_ok : checkDesubTree certSigmaS1Tbl h839_st (A0.setS 0 0) d847 = true := checkDesubTree_branchP_of rfl d847_l0_ok
private def d840_l0 : List DesubTree := d847 :: d840_l1
private theorem d840_l0_ok : checkDesubChildren certSigmaS1Tbl h839_st A0 0 T 0 d840_l0 = true := checkDesubChildren_cons_of d847_ok d840_l1_ok
private def d840 : DesubTree := BS 0 d840_l0
private theorem d840_ok : checkDesubTree certSigmaS1Tbl h839_st A0 d840 = true := checkDesubTree_branchS_of rfl d840_l0_ok
private def h839 : HereWit := HD d840
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,T,F,T,T,F,F,T,F,T] h839 = true := checkHereWit_deadDesub_of (st' := h839_st) rfl d840_ok
private def h853 : HereWit := (DF 2)
private theorem h853_ok : checkHereWit certSigmaS1Tbl st_2005 3 [F,F,T,F,T,T,F,F,T,F,T] h853 = true := rfl
private def t854 : ShortTree := PF
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,F,T,F,T,T,F,F,T,F,T] t854 = true := rfl
private def h856_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d857_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d857_tl_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 7 d857_tl = true := rfl
private def d858 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d858_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 6) d858 = true := rfl
private def d857_l6 : List DesubTree := d858 :: d857_tl
private theorem d857_l6_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 6 d857_l6 = true := checkDesubChildren_cons_of d858_ok d857_tl_ok
private def d859 : DesubTree := (DL 0)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 5) d859 = true := rfl
private def d857_l5 : List DesubTree := d859 :: d857_l6
private theorem d857_l5_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 5 d857_l5 = true := checkDesubChildren_cons_of d859_ok d857_l6_ok
private def d860 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d860_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 4) d860 = true := rfl
private def d857_l4 : List DesubTree := d860 :: d857_l5
private theorem d857_l4_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 4 d857_l4 = true := checkDesubChildren_cons_of d860_ok d857_l5_ok
private def d861 : DesubTree := (DL 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 3) d861 = true := rfl
private def d857_l3 : List DesubTree := d861 :: d857_l4
private theorem d857_l3_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 3 d857_l3 = true := checkDesubChildren_cons_of d861_ok d857_l4_ok
private def d862 : DesubTree := (DL 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 2) d862 = true := rfl
private def d857_l2 : List DesubTree := d862 :: d857_l3
private theorem d857_l2_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 2 d857_l2 = true := checkDesubChildren_cons_of d862_ok d857_l3_ok
private def d863 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d863_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 1) d863 = true := rfl
private def d857_l1 : List DesubTree := d863 :: d857_l2
private theorem d857_l1_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 1 d857_l1 = true := checkDesubChildren_cons_of d863_ok d857_l2_ok
private def d864_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d864_tl_ok : checkDesubChildren certSigmaS1Tbl h856_st (A0.setS 0 0) 1 F 4 d864_tl = true := rfl
private def d865 : DesubTree := (DG 0 1)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl h856_st ((A0.setS 0 0).setP 1 3) d865 = true := rfl
private def d864_l3 : List DesubTree := d865 :: d864_tl
private theorem d864_l3_ok : checkDesubChildren certSigmaS1Tbl h856_st (A0.setS 0 0) 1 F 3 d864_l3 = true := checkDesubChildren_cons_of d865_ok d864_tl_ok
private def d866 : DesubTree := (DG 0 1)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl h856_st ((A0.setS 0 0).setP 1 2) d866 = true := rfl
private def d864_l2 : List DesubTree := d866 :: d864_l3
private theorem d864_l2_ok : checkDesubChildren certSigmaS1Tbl h856_st (A0.setS 0 0) 1 F 2 d864_l2 = true := checkDesubChildren_cons_of d866_ok d864_l3_ok
private def d867 : DesubTree := (DG 0 1)
private theorem d867_ok : checkDesubTree certSigmaS1Tbl h856_st ((A0.setS 0 0).setP 1 1) d867 = true := rfl
private def d864_l1 : List DesubTree := d867 :: d864_l2
private theorem d864_l1_ok : checkDesubChildren certSigmaS1Tbl h856_st (A0.setS 0 0) 1 F 1 d864_l1 = true := checkDesubChildren_cons_of d867_ok d864_l2_ok
private def d868 : DesubTree := (DG 0 1)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl h856_st ((A0.setS 0 0).setP 1 0) d868 = true := rfl
private def d864_l0 : List DesubTree := d868 :: d864_l1
private theorem d864_l0_ok : checkDesubChildren certSigmaS1Tbl h856_st (A0.setS 0 0) 1 F 0 d864_l0 = true := checkDesubChildren_cons_of d868_ok d864_l1_ok
private def d864 : DesubTree := BP 1 d864_l0
private theorem d864_ok : checkDesubTree certSigmaS1Tbl h856_st (A0.setS 0 0) d864 = true := checkDesubTree_branchP_of rfl d864_l0_ok
private def d857_l0 : List DesubTree := d864 :: d857_l1
private theorem d857_l0_ok : checkDesubChildren certSigmaS1Tbl h856_st A0 0 T 0 d857_l0 = true := checkDesubChildren_cons_of d864_ok d857_l1_ok
private def d857 : DesubTree := BS 0 d857_l0
private theorem d857_ok : checkDesubTree certSigmaS1Tbl h856_st A0 d857 = true := checkDesubTree_branchS_of rfl d857_l0_ok
private def h856 : HereWit := HD d857
private theorem h856_ok : checkHereWit certSigmaS1Tbl st_2005 3 [T,F,F,T,F,T,T,F,F,T,F,T] h856 = true := checkHereWit_deadDesub_of (st' := h856_st) rfl d857_ok
private def t855 : ShortTree := SL h856
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,T,T,F,F,T,F,T] t855 = true := checkShortTree_leaf_of rfl h856_ok
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T,T,F,F,T,F,T] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t869 : ShortTree := PF
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T,T,F,F,T,F,T] t869 = true := rfl
private def t838 : ShortTree := SN (some h839) t852 t869
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T,T,F,F,T,F,T] t838 = true := checkShortTree_node_of h839_ok t852_ok t869_ok
private def t870 : ShortTree := PF
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T,T,F,F,T,F,T] t870 = true := rfl
private def t824 : ShortTree := SN (some h825) t838 t870
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,T,F,F,T,F,T] t824 = true := checkShortTree_node_of h825_ok t838_ok t870_ok
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,T,F,F,T,F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,T,F,F,T,F,T] t871 = true := rfl
private def t807 : ShortTree := SN (some h808) t821 t871
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,F,T,F,T] t807 = true := checkShortTree_node_of h808_ok t821_ok t871_ok
private def t741 : ShortTree := SN (some h742) t755 t807
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,F,T,F,T] t741 = true := checkShortTree_node_of h742_ok t755_ok t807_ok
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,F,T,F,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t872 : ShortTree := PF
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T,F,T] t872 = true := rfl
private def t724 : ShortTree := SN (some h725) t738 t872
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T,F,T] t724 = true := checkShortTree_node_of h725_ok t738_ok t872_ok
private def t873 : ShortTree := PF
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T,F,T] t873 = true := rfl
private def t710 : ShortTree := SN (some h711) t724 t873
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,F,T] t710 = true := checkShortTree_node_of h711_ok t724_ok t873_ok
private def t557 : ShortTree := SN (some h558) t571 t710
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [F,T] t557 = true := checkShortTree_node_of h558_ok t571_ok t710_ok
private def t874 : ShortTree := (PR 2 2)
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T,T] t874 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t874
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [T] t555 = true := checkShortTree_node_of h556_ok t557_ok t874_ok
private def t0 : ShortTree := SN none t1 t555
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2005 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t555_ok
private theorem st_2005_ok : ∃ st mv, certSigmaS1Tbl.get 2005 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2005) (mv := MF 3 F (LS (SW 2316 0 3 1 2 [2,0,1,3,5,4,6,8,7])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P23_ok :
    ∀ i, 2005 ≤ i → i < 2006 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 2005 = i) ▸ st_2005_ok

end SigmaS1P23

end XYXAvoid
