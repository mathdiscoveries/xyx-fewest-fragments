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
# Pure-Kernel `W_sigma` Verification Part 21 for `S1` (states 1974..1974)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P21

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

private def st_1974 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] [])] 7)
private def h2 : HereWit := (HS (SW 2669 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] [])] 7)
private def d8_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d8_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 10 d8_tl = true := rfl
private def d9 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 9) d9 = true := rfl
private def d8_l9 : List DesubTree := d9 :: d8_tl
private theorem d8_l9_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 9 d8_l9 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 8) d10 = true := rfl
private def d8_l8 : List DesubTree := d10 :: d8_l9
private theorem d8_l8_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 8 d8_l8 = true := checkDesubChildren_cons_of d10_ok d8_l9_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 7) d11 = true := rfl
private def d8_l7 : List DesubTree := d11 :: d8_l8
private theorem d8_l7_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 7 d8_l7 = true := checkDesubChildren_cons_of d11_ok d8_l8_ok
private def d12 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 6) d12 = true := rfl
private def d8_l6 : List DesubTree := d12 :: d8_l7
private theorem d8_l6_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 6 d8_l6 = true := checkDesubChildren_cons_of d12_ok d8_l7_ok
private def d13 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 5) d13 = true := rfl
private def d8_l5 : List DesubTree := d13 :: d8_l6
private theorem d8_l5_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 5 d8_l5 = true := checkDesubChildren_cons_of d13_ok d8_l6_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 4) d14 = true := rfl
private def d8_l4 : List DesubTree := d14 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 4 d8_l4 = true := checkDesubChildren_cons_of d14_ok d8_l5_ok
private def d15 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 3) d15 = true := rfl
private def d8_l3 : List DesubTree := d15 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 3 d8_l3 = true := checkDesubChildren_cons_of d15_ok d8_l4_ok
private def d16 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 2) d16 = true := rfl
private def d8_l2 : List DesubTree := d16 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 2 d8_l2 = true := checkDesubChildren_cons_of d16_ok d8_l3_ok
private def d17 : DesubTree := (DL 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 1) d17 = true := rfl
private def d8_l1 : List DesubTree := d17 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 1 d8_l1 = true := checkDesubChildren_cons_of d17_ok d8_l2_ok
private def d18 : DesubTree := (DL 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setS 0 0) d18 = true := rfl
private def d8_l0 : List DesubTree := d18 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 T 0 d8_l0 = true := checkDesubChildren_cons_of d18_ok d8_l1_ok
private def d8 : DesubTree := BS 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h7_st A0 d8 = true := checkDesubTree_branchS_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h20_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] [])] 7)
private def d21_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d21_tl_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 10 d21_tl = true := rfl
private def d22 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 9) d22 = true := rfl
private def d21_l9 : List DesubTree := d22 :: d21_tl
private theorem d21_l9_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 9 d21_l9 = true := checkDesubChildren_cons_of d22_ok d21_tl_ok
private def d23 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 8) d23 = true := rfl
private def d21_l8 : List DesubTree := d23 :: d21_l9
private theorem d21_l8_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 8 d21_l8 = true := checkDesubChildren_cons_of d23_ok d21_l9_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 7) d24 = true := rfl
private def d21_l7 : List DesubTree := d24 :: d21_l8
private theorem d21_l7_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 7 d21_l7 = true := checkDesubChildren_cons_of d24_ok d21_l8_ok
private def d25 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 6) d25 = true := rfl
private def d21_l6 : List DesubTree := d25 :: d21_l7
private theorem d21_l6_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 6 d21_l6 = true := checkDesubChildren_cons_of d25_ok d21_l7_ok
private def d26 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 5) d26 = true := rfl
private def d21_l5 : List DesubTree := d26 :: d21_l6
private theorem d21_l5_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 5 d21_l5 = true := checkDesubChildren_cons_of d26_ok d21_l6_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 4) d27 = true := rfl
private def d21_l4 : List DesubTree := d27 :: d21_l5
private theorem d21_l4_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 4 d21_l4 = true := checkDesubChildren_cons_of d27_ok d21_l5_ok
private def d28 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 3) d28 = true := rfl
private def d21_l3 : List DesubTree := d28 :: d21_l4
private theorem d21_l3_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 3 d21_l3 = true := checkDesubChildren_cons_of d28_ok d21_l4_ok
private def d29 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 2) d29 = true := rfl
private def d21_l2 : List DesubTree := d29 :: d21_l3
private theorem d21_l2_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 2 d21_l2 = true := checkDesubChildren_cons_of d29_ok d21_l3_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 1) d30 = true := rfl
private def d21_l1 : List DesubTree := d30 :: d21_l2
private theorem d21_l1_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 1 d21_l1 = true := checkDesubChildren_cons_of d30_ok d21_l2_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl h20_st (A0.setS 0 0) d31 = true := rfl
private def d21_l0 : List DesubTree := d31 :: d21_l1
private theorem d21_l0_ok : checkDesubChildren certSigmaS1Tbl h20_st A0 0 T 0 d21_l0 = true := checkDesubChildren_cons_of d31_ok d21_l1_ok
private def d21 : DesubTree := BS 0 d21_l0
private theorem d21_ok : checkDesubTree certSigmaS1Tbl h20_st A0 d21 = true := checkDesubTree_branchS_of rfl d21_l0_ok
private def h20 : HereWit := HD d21
private theorem h20_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F] h20 = true := checkHereWit_deadDesub_of (st' := h20_st) rfl d21_ok
private def h33 : HereWit := (DF 2)
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F] h33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,F] t34 = true := rfl
private def h36 : HereWit := (HS (SW 2271 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T] h36 = true := rfl
private def h38 : HereWit := (DF 2)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,F] h38 = true := rfl
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,F] t39 = true := rfl
private def h41 : HereWit := (DF 2)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,F,T] h41 = true := rfl
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,F] t42 = true := rfl
private def h44_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d45_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d45_tl_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 10 d45_tl = true := rfl
private def d46 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d46_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 9) d46 = true := rfl
private def d45_l9 : List DesubTree := d46 :: d45_tl
private theorem d45_l9_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 9 d45_l9 = true := checkDesubChildren_cons_of d46_ok d45_tl_ok
private def d47 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d47_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 8) d47 = true := rfl
private def d45_l8 : List DesubTree := d47 :: d45_l9
private theorem d45_l8_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 8 d45_l8 = true := checkDesubChildren_cons_of d47_ok d45_l9_ok
private def d48 : DesubTree := (DL 0)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 7) d48 = true := rfl
private def d45_l7 : List DesubTree := d48 :: d45_l8
private theorem d45_l7_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 7 d45_l7 = true := checkDesubChildren_cons_of d48_ok d45_l8_ok
private def d49 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d49_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 6) d49 = true := rfl
private def d45_l6 : List DesubTree := d49 :: d45_l7
private theorem d45_l6_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 6 d45_l6 = true := checkDesubChildren_cons_of d49_ok d45_l7_ok
private def d50 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 5) d50 = true := rfl
private def d45_l5 : List DesubTree := d50 :: d45_l6
private theorem d45_l5_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 5 d45_l5 = true := checkDesubChildren_cons_of d50_ok d45_l6_ok
private def d51 : DesubTree := (DL 0)
private theorem d51_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 4) d51 = true := rfl
private def d45_l4 : List DesubTree := d51 :: d45_l5
private theorem d45_l4_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 4 d45_l4 = true := checkDesubChildren_cons_of d51_ok d45_l5_ok
private def d52 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d52_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 3) d52 = true := rfl
private def d45_l3 : List DesubTree := d52 :: d45_l4
private theorem d45_l3_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 3 d45_l3 = true := checkDesubChildren_cons_of d52_ok d45_l4_ok
private def d53 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d53_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 2) d53 = true := rfl
private def d45_l2 : List DesubTree := d53 :: d45_l3
private theorem d45_l2_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 2 d45_l2 = true := checkDesubChildren_cons_of d53_ok d45_l3_ok
private def d54 : DesubTree := (DL 0)
private theorem d54_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 1) d54 = true := rfl
private def d45_l1 : List DesubTree := d54 :: d45_l2
private theorem d45_l1_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 1 d45_l1 = true := checkDesubChildren_cons_of d54_ok d45_l2_ok
private def d55 : DesubTree := (DL 0)
private theorem d55_ok : checkDesubTree certSigmaS1Tbl h44_st (A0.setS 0 0) d55 = true := rfl
private def d45_l0 : List DesubTree := d55 :: d45_l1
private theorem d45_l0_ok : checkDesubChildren certSigmaS1Tbl h44_st A0 0 T 0 d45_l0 = true := checkDesubChildren_cons_of d55_ok d45_l1_ok
private def d45 : DesubTree := BS 0 d45_l0
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h44_st A0 d45 = true := checkDesubTree_branchS_of rfl d45_l0_ok
private def h44 : HereWit := HD d45
private theorem h44_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,F,T,T] h44 = true := checkHereWit_deadDesub_of (st' := h44_st) rfl d45_ok
private def h57_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d58_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d58_tl_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 10 d58_tl = true := rfl
private def d59 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d59_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 9) d59 = true := rfl
private def d58_l9 : List DesubTree := d59 :: d58_tl
private theorem d58_l9_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 9 d58_l9 = true := checkDesubChildren_cons_of d59_ok d58_tl_ok
private def d60 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d60_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 8) d60 = true := rfl
private def d58_l8 : List DesubTree := d60 :: d58_l9
private theorem d58_l8_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 8 d58_l8 = true := checkDesubChildren_cons_of d60_ok d58_l9_ok
private def d61 : DesubTree := (DL 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 7) d61 = true := rfl
private def d58_l7 : List DesubTree := d61 :: d58_l8
private theorem d58_l7_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 7 d58_l7 = true := checkDesubChildren_cons_of d61_ok d58_l8_ok
private def d62 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d62_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 6) d62 = true := rfl
private def d58_l6 : List DesubTree := d62 :: d58_l7
private theorem d58_l6_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 6 d58_l6 = true := checkDesubChildren_cons_of d62_ok d58_l7_ok
private def d63 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 5) d63 = true := rfl
private def d58_l5 : List DesubTree := d63 :: d58_l6
private theorem d58_l5_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 5 d58_l5 = true := checkDesubChildren_cons_of d63_ok d58_l6_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 4) d64 = true := rfl
private def d58_l4 : List DesubTree := d64 :: d58_l5
private theorem d58_l4_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 4 d58_l4 = true := checkDesubChildren_cons_of d64_ok d58_l5_ok
private def d65 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 3) d65 = true := rfl
private def d58_l3 : List DesubTree := d65 :: d58_l4
private theorem d58_l3_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 3 d58_l3 = true := checkDesubChildren_cons_of d65_ok d58_l4_ok
private def d66 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 2) d66 = true := rfl
private def d58_l2 : List DesubTree := d66 :: d58_l3
private theorem d58_l2_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 2 d58_l2 = true := checkDesubChildren_cons_of d66_ok d58_l3_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 1) d67 = true := rfl
private def d58_l1 : List DesubTree := d67 :: d58_l2
private theorem d58_l1_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 1 d58_l1 = true := checkDesubChildren_cons_of d67_ok d58_l2_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h57_st (A0.setS 0 0) d68 = true := rfl
private def d58_l0 : List DesubTree := d68 :: d58_l1
private theorem d58_l0_ok : checkDesubChildren certSigmaS1Tbl h57_st A0 0 T 0 d58_l0 = true := checkDesubChildren_cons_of d68_ok d58_l1_ok
private def d58 : DesubTree := BS 0 d58_l0
private theorem d58_ok : checkDesubTree certSigmaS1Tbl h57_st A0 d58 = true := checkDesubTree_branchS_of rfl d58_l0_ok
private def h57 : HereWit := HD d58
private theorem h57_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,F,T,T,F] h57 = true := checkHereWit_deadDesub_of (st' := h57_st) rfl d58_ok
private def t69 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2272 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,T,F,F] t69 = true := rfl
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,T,F,T] t70 = true := rfl
private def t56 : ShortTree := SN (some h57) t69 t70
private theorem t56_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,T,F] t56 = true := checkShortTree_node_of h57_ok t69_ok t70_ok
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,T,T] t71 = true := rfl
private def t43 : ShortTree := SN (some h44) t56 t71
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T,T] t43 = true := checkShortTree_node_of h44_ok t56_ok t71_ok
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F,T] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,F] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def h73_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d74_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d74_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 10 d74_tl = true := rfl
private def d75 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 9) d75 = true := rfl
private def d74_l9 : List DesubTree := d75 :: d74_tl
private theorem d74_l9_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 9 d74_l9 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 8) d76 = true := rfl
private def d74_l8 : List DesubTree := d76 :: d74_l9
private theorem d74_l8_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 8 d74_l8 = true := checkDesubChildren_cons_of d76_ok d74_l9_ok
private def d77 : DesubTree := (DL 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 7) d77 = true := rfl
private def d74_l7 : List DesubTree := d77 :: d74_l8
private theorem d74_l7_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 7 d74_l7 = true := checkDesubChildren_cons_of d77_ok d74_l8_ok
private def d78 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 6) d78 = true := rfl
private def d74_l6 : List DesubTree := d78 :: d74_l7
private theorem d74_l6_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 6 d74_l6 = true := checkDesubChildren_cons_of d78_ok d74_l7_ok
private def d79 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 5) d79 = true := rfl
private def d74_l5 : List DesubTree := d79 :: d74_l6
private theorem d74_l5_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 5 d74_l5 = true := checkDesubChildren_cons_of d79_ok d74_l6_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 4) d80 = true := rfl
private def d74_l4 : List DesubTree := d80 :: d74_l5
private theorem d74_l4_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 4 d74_l4 = true := checkDesubChildren_cons_of d80_ok d74_l5_ok
private def d81 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 3) d81 = true := rfl
private def d74_l3 : List DesubTree := d81 :: d74_l4
private theorem d74_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 3 d74_l3 = true := checkDesubChildren_cons_of d81_ok d74_l4_ok
private def d82 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 2) d82 = true := rfl
private def d74_l2 : List DesubTree := d82 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 2 d74_l2 = true := checkDesubChildren_cons_of d82_ok d74_l3_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 1) d83 = true := rfl
private def d74_l1 : List DesubTree := d83 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 1 d74_l1 = true := checkDesubChildren_cons_of d83_ok d74_l2_ok
private def d84 : DesubTree := (DL 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setS 0 0) d84 = true := rfl
private def d74_l0 : List DesubTree := d84 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 T 0 d74_l0 = true := checkDesubChildren_cons_of d84_ok d74_l1_ok
private def d74 : DesubTree := BS 0 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h73_st A0 d74 = true := checkDesubTree_branchS_of rfl d74_l0_ok
private def h73 : HereWit := HD d74
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,T] h73 = true := checkHereWit_deadDesub_of (st' := h73_st) rfl d74_ok
private def h86_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d87_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 10 d87_tl = true := rfl
private def d88 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 9) d88 = true := rfl
private def d87_l9 : List DesubTree := d88 :: d87_tl
private theorem d87_l9_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 9 d87_l9 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 8) d89 = true := rfl
private def d87_l8 : List DesubTree := d89 :: d87_l9
private theorem d87_l8_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 8 d87_l8 = true := checkDesubChildren_cons_of d89_ok d87_l9_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 7) d90 = true := rfl
private def d87_l7 : List DesubTree := d90 :: d87_l8
private theorem d87_l7_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 7 d87_l7 = true := checkDesubChildren_cons_of d90_ok d87_l8_ok
private def d91 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 6) d91 = true := rfl
private def d87_l6 : List DesubTree := d91 :: d87_l7
private theorem d87_l6_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 6 d87_l6 = true := checkDesubChildren_cons_of d91_ok d87_l7_ok
private def d92 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 5) d92 = true := rfl
private def d87_l5 : List DesubTree := d92 :: d87_l6
private theorem d87_l5_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 5 d87_l5 = true := checkDesubChildren_cons_of d92_ok d87_l6_ok
private def d93 : DesubTree := (DL 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 4) d93 = true := rfl
private def d87_l4 : List DesubTree := d93 :: d87_l5
private theorem d87_l4_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 4 d87_l4 = true := checkDesubChildren_cons_of d93_ok d87_l5_ok
private def d94 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 3) d94 = true := rfl
private def d87_l3 : List DesubTree := d94 :: d87_l4
private theorem d87_l3_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 3 d87_l3 = true := checkDesubChildren_cons_of d94_ok d87_l4_ok
private def d95 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d95_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 2) d95 = true := rfl
private def d87_l2 : List DesubTree := d95 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 2 d87_l2 = true := checkDesubChildren_cons_of d95_ok d87_l3_ok
private def d96 : DesubTree := (DL 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 1) d96 = true := rfl
private def d87_l1 : List DesubTree := d96 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 1 d87_l1 = true := checkDesubChildren_cons_of d96_ok d87_l2_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h86_st (A0.setS 0 0) d97 = true := rfl
private def d87_l0 : List DesubTree := d97 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS1Tbl h86_st A0 0 T 0 d87_l0 = true := checkDesubChildren_cons_of d97_ok d87_l1_ok
private def d87 : DesubTree := BS 0 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h86_st A0 d87 = true := checkDesubTree_branchS_of rfl d87_l0_ok
private def h86 : HereWit := HD d87
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,T,F] h86 = true := checkHereWit_deadDesub_of (st' := h86_st) rfl d87_ok
private def h99 : HereWit := (DF 2)
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,T,F,F] h99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,F] t100 = true := rfl
private def h102_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d103_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d103_tl_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 10 d103_tl = true := rfl
private def d104 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 9) d104 = true := rfl
private def d103_l9 : List DesubTree := d104 :: d103_tl
private theorem d103_l9_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 9 d103_l9 = true := checkDesubChildren_cons_of d104_ok d103_tl_ok
private def d105 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 8) d105 = true := rfl
private def d103_l8 : List DesubTree := d105 :: d103_l9
private theorem d103_l8_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 8 d103_l8 = true := checkDesubChildren_cons_of d105_ok d103_l9_ok
private def d106 : DesubTree := (DL 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 7) d106 = true := rfl
private def d103_l7 : List DesubTree := d106 :: d103_l8
private theorem d103_l7_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 7 d103_l7 = true := checkDesubChildren_cons_of d106_ok d103_l8_ok
private def d107 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 6) d107 = true := rfl
private def d103_l6 : List DesubTree := d107 :: d103_l7
private theorem d103_l6_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 6 d103_l6 = true := checkDesubChildren_cons_of d107_ok d103_l7_ok
private def d108 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 5) d108 = true := rfl
private def d103_l5 : List DesubTree := d108 :: d103_l6
private theorem d103_l5_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 5 d103_l5 = true := checkDesubChildren_cons_of d108_ok d103_l6_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 4) d109 = true := rfl
private def d103_l4 : List DesubTree := d109 :: d103_l5
private theorem d103_l4_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 4 d103_l4 = true := checkDesubChildren_cons_of d109_ok d103_l5_ok
private def d110 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 3) d110 = true := rfl
private def d103_l3 : List DesubTree := d110 :: d103_l4
private theorem d103_l3_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 3 d103_l3 = true := checkDesubChildren_cons_of d110_ok d103_l4_ok
private def d111 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 2) d111 = true := rfl
private def d103_l2 : List DesubTree := d111 :: d103_l3
private theorem d103_l2_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 2 d103_l2 = true := checkDesubChildren_cons_of d111_ok d103_l3_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 1) d112 = true := rfl
private def d103_l1 : List DesubTree := d112 :: d103_l2
private theorem d103_l1_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 1 d103_l1 = true := checkDesubChildren_cons_of d112_ok d103_l2_ok
private def d113 : DesubTree := (DL 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h102_st (A0.setS 0 0) d113 = true := rfl
private def d103_l0 : List DesubTree := d113 :: d103_l1
private theorem d103_l0_ok : checkDesubChildren certSigmaS1Tbl h102_st A0 0 T 0 d103_l0 = true := checkDesubChildren_cons_of d113_ok d103_l1_ok
private def d103 : DesubTree := BS 0 d103_l0
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h102_st A0 d103 = true := checkDesubTree_branchS_of rfl d103_l0_ok
private def h102 : HereWit := HD d103
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,T,F,F,T] h102 = true := checkHereWit_deadDesub_of (st' := h102_st) rfl d103_ok
private def h115_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d116_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d116_tl_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 10 d116_tl = true := rfl
private def d117 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 9) d117 = true := rfl
private def d116_l9 : List DesubTree := d117 :: d116_tl
private theorem d116_l9_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 9 d116_l9 = true := checkDesubChildren_cons_of d117_ok d116_tl_ok
private def d118 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 8) d118 = true := rfl
private def d116_l8 : List DesubTree := d118 :: d116_l9
private theorem d116_l8_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 8 d116_l8 = true := checkDesubChildren_cons_of d118_ok d116_l9_ok
private def d119 : DesubTree := (DL 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 7) d119 = true := rfl
private def d116_l7 : List DesubTree := d119 :: d116_l8
private theorem d116_l7_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 7 d116_l7 = true := checkDesubChildren_cons_of d119_ok d116_l8_ok
private def d120 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 6) d120 = true := rfl
private def d116_l6 : List DesubTree := d120 :: d116_l7
private theorem d116_l6_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 6 d116_l6 = true := checkDesubChildren_cons_of d120_ok d116_l7_ok
private def d121 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 5) d121 = true := rfl
private def d116_l5 : List DesubTree := d121 :: d116_l6
private theorem d116_l5_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 5 d116_l5 = true := checkDesubChildren_cons_of d121_ok d116_l6_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 4) d122 = true := rfl
private def d116_l4 : List DesubTree := d122 :: d116_l5
private theorem d116_l4_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 4 d116_l4 = true := checkDesubChildren_cons_of d122_ok d116_l5_ok
private def d123 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 3) d123 = true := rfl
private def d116_l3 : List DesubTree := d123 :: d116_l4
private theorem d116_l3_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 3 d116_l3 = true := checkDesubChildren_cons_of d123_ok d116_l4_ok
private def d124 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 2) d124 = true := rfl
private def d116_l2 : List DesubTree := d124 :: d116_l3
private theorem d116_l2_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 2 d116_l2 = true := checkDesubChildren_cons_of d124_ok d116_l3_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 1) d125 = true := rfl
private def d116_l1 : List DesubTree := d125 :: d116_l2
private theorem d116_l1_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 1 d116_l1 = true := checkDesubChildren_cons_of d125_ok d116_l2_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h115_st (A0.setS 0 0) d126 = true := rfl
private def d116_l0 : List DesubTree := d126 :: d116_l1
private theorem d116_l0_ok : checkDesubChildren certSigmaS1Tbl h115_st A0 0 T 0 d116_l0 = true := checkDesubChildren_cons_of d126_ok d116_l1_ok
private def d116 : DesubTree := BS 0 d116_l0
private theorem d116_ok : checkDesubTree certSigmaS1Tbl h115_st A0 d116 = true := checkDesubTree_branchS_of rfl d116_l0_ok
private def h115 : HereWit := HD d116
private theorem h115_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,F,T,T,F,F,T,F] h115 = true := checkHereWit_deadDesub_of (st' := h115_st) rfl d116_ok
private def t127 : ShortTree := (SL (DF 2))
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t127 = true := rfl
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t128 = true := rfl
private def t114 : ShortTree := SN (some h115) t127 t128
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,T,F] t114 = true := checkShortTree_node_of h115_ok t127_ok t128_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,T,T] t129 = true := rfl
private def t101 : ShortTree := SN (some h102) t114 t129
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F,T] t101 = true := checkShortTree_node_of h102_ok t114_ok t129_ok
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,F] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F,T] t130 = true := rfl
private def t85 : ShortTree := SN (some h86) t98 t130
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,F] t85 = true := checkShortTree_node_of h86_ok t98_ok t130_ok
private def t131 : ShortTree := PF
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T,T] t131 = true := rfl
private def t72 : ShortTree := SN (some h73) t85 t131
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T,T] t72 = true := checkShortTree_node_of h73_ok t85_ok t131_ok
private def t35 : ShortTree := SN (some h36) t37 t72
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F,T] t35 = true := checkShortTree_node_of h36_ok t37_ok t72_ok
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def h133 : HereWit := (DF 2)
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T] h133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,F] t134 = true := rfl
private def h136_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d137_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d137_tl_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 10 d137_tl = true := rfl
private def d138 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 9) d138 = true := rfl
private def d137_l9 : List DesubTree := d138 :: d137_tl
private theorem d137_l9_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 9 d137_l9 = true := checkDesubChildren_cons_of d138_ok d137_tl_ok
private def d139 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 8) d139 = true := rfl
private def d137_l8 : List DesubTree := d139 :: d137_l9
private theorem d137_l8_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 8 d137_l8 = true := checkDesubChildren_cons_of d139_ok d137_l9_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 7) d140 = true := rfl
private def d137_l7 : List DesubTree := d140 :: d137_l8
private theorem d137_l7_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 7 d137_l7 = true := checkDesubChildren_cons_of d140_ok d137_l8_ok
private def d141 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 6) d141 = true := rfl
private def d137_l6 : List DesubTree := d141 :: d137_l7
private theorem d137_l6_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 6 d137_l6 = true := checkDesubChildren_cons_of d141_ok d137_l7_ok
private def d142 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 5) d142 = true := rfl
private def d137_l5 : List DesubTree := d142 :: d137_l6
private theorem d137_l5_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 5 d137_l5 = true := checkDesubChildren_cons_of d142_ok d137_l6_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 4) d143 = true := rfl
private def d137_l4 : List DesubTree := d143 :: d137_l5
private theorem d137_l4_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 4 d137_l4 = true := checkDesubChildren_cons_of d143_ok d137_l5_ok
private def d144 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 3) d144 = true := rfl
private def d137_l3 : List DesubTree := d144 :: d137_l4
private theorem d137_l3_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 3 d137_l3 = true := checkDesubChildren_cons_of d144_ok d137_l4_ok
private def d145 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 2) d145 = true := rfl
private def d137_l2 : List DesubTree := d145 :: d137_l3
private theorem d137_l2_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 2 d137_l2 = true := checkDesubChildren_cons_of d145_ok d137_l3_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 1) d146 = true := rfl
private def d137_l1 : List DesubTree := d146 :: d137_l2
private theorem d137_l1_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 1 d137_l1 = true := checkDesubChildren_cons_of d146_ok d137_l2_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h136_st (A0.setS 0 0) d147 = true := rfl
private def d137_l0 : List DesubTree := d147 :: d137_l1
private theorem d137_l0_ok : checkDesubChildren certSigmaS1Tbl h136_st A0 0 T 0 d137_l0 = true := checkDesubChildren_cons_of d147_ok d137_l1_ok
private def d137 : DesubTree := BS 0 d137_l0
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h136_st A0 d137 = true := checkDesubTree_branchS_of rfl d137_l0_ok
private def h136 : HereWit := HD d137
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T] h136 = true := checkHereWit_deadDesub_of (st' := h136_st) rfl d137_ok
private def h149_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d150_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d150_tl_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 10 d150_tl = true := rfl
private def d151 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 9) d151 = true := rfl
private def d150_l9 : List DesubTree := d151 :: d150_tl
private theorem d150_l9_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 9 d150_l9 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d152 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 8) d152 = true := rfl
private def d150_l8 : List DesubTree := d152 :: d150_l9
private theorem d150_l8_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 8 d150_l8 = true := checkDesubChildren_cons_of d152_ok d150_l9_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 7) d153 = true := rfl
private def d150_l7 : List DesubTree := d153 :: d150_l8
private theorem d150_l7_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 7 d150_l7 = true := checkDesubChildren_cons_of d153_ok d150_l8_ok
private def d154 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 6) d154 = true := rfl
private def d150_l6 : List DesubTree := d154 :: d150_l7
private theorem d150_l6_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 6 d150_l6 = true := checkDesubChildren_cons_of d154_ok d150_l7_ok
private def d155 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 5) d155 = true := rfl
private def d150_l5 : List DesubTree := d155 :: d150_l6
private theorem d150_l5_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 5 d150_l5 = true := checkDesubChildren_cons_of d155_ok d150_l6_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 4) d156 = true := rfl
private def d150_l4 : List DesubTree := d156 :: d150_l5
private theorem d150_l4_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 4 d150_l4 = true := checkDesubChildren_cons_of d156_ok d150_l5_ok
private def d157 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 3) d157 = true := rfl
private def d150_l3 : List DesubTree := d157 :: d150_l4
private theorem d150_l3_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 3 d150_l3 = true := checkDesubChildren_cons_of d157_ok d150_l4_ok
private def d158 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 2) d158 = true := rfl
private def d150_l2 : List DesubTree := d158 :: d150_l3
private theorem d150_l2_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 2 d150_l2 = true := checkDesubChildren_cons_of d158_ok d150_l3_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 1) d159 = true := rfl
private def d150_l1 : List DesubTree := d159 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 1 d150_l1 = true := checkDesubChildren_cons_of d159_ok d150_l2_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h149_st (A0.setS 0 0) d160 = true := rfl
private def d150_l0 : List DesubTree := d160 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS1Tbl h149_st A0 0 T 0 d150_l0 = true := checkDesubChildren_cons_of d160_ok d150_l1_ok
private def d150 : DesubTree := BS 0 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h149_st A0 d150 = true := checkDesubTree_branchS_of rfl d150_l0_ok
private def h149 : HereWit := HD d150
private theorem h149_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F] h149 = true := checkHereWit_deadDesub_of (st' := h149_st) rfl d150_ok
private def h162 : HereWit := (DF 2)
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F] h162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,F] t163 = true := rfl
private def h165_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d166_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d166_tl_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 10 d166_tl = true := rfl
private def d167 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 9) d167 = true := rfl
private def d166_l9 : List DesubTree := d167 :: d166_tl
private theorem d166_l9_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 9 d166_l9 = true := checkDesubChildren_cons_of d167_ok d166_tl_ok
private def d168 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 8) d168 = true := rfl
private def d166_l8 : List DesubTree := d168 :: d166_l9
private theorem d166_l8_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 8 d166_l8 = true := checkDesubChildren_cons_of d168_ok d166_l9_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 7) d169 = true := rfl
private def d166_l7 : List DesubTree := d169 :: d166_l8
private theorem d166_l7_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 7 d166_l7 = true := checkDesubChildren_cons_of d169_ok d166_l8_ok
private def d170 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 6) d170 = true := rfl
private def d166_l6 : List DesubTree := d170 :: d166_l7
private theorem d166_l6_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 6 d166_l6 = true := checkDesubChildren_cons_of d170_ok d166_l7_ok
private def d171 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 5) d171 = true := rfl
private def d166_l5 : List DesubTree := d171 :: d166_l6
private theorem d166_l5_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 5 d166_l5 = true := checkDesubChildren_cons_of d171_ok d166_l6_ok
private def d172 : DesubTree := (DL 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 4) d172 = true := rfl
private def d166_l4 : List DesubTree := d172 :: d166_l5
private theorem d166_l4_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 4 d166_l4 = true := checkDesubChildren_cons_of d172_ok d166_l5_ok
private def d173 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d173_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 3) d173 = true := rfl
private def d166_l3 : List DesubTree := d173 :: d166_l4
private theorem d166_l3_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 3 d166_l3 = true := checkDesubChildren_cons_of d173_ok d166_l4_ok
private def d174 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d174_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 2) d174 = true := rfl
private def d166_l2 : List DesubTree := d174 :: d166_l3
private theorem d166_l2_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 2 d166_l2 = true := checkDesubChildren_cons_of d174_ok d166_l3_ok
private def d175 : DesubTree := (DL 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 1) d175 = true := rfl
private def d166_l1 : List DesubTree := d175 :: d166_l2
private theorem d166_l1_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 1 d166_l1 = true := checkDesubChildren_cons_of d175_ok d166_l2_ok
private def d176 : DesubTree := (DL 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl h165_st (A0.setS 0 0) d176 = true := rfl
private def d166_l0 : List DesubTree := d176 :: d166_l1
private theorem d166_l0_ok : checkDesubChildren certSigmaS1Tbl h165_st A0 0 T 0 d166_l0 = true := checkDesubChildren_cons_of d176_ok d166_l1_ok
private def d166 : DesubTree := BS 0 d166_l0
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h165_st A0 d166 = true := checkDesubTree_branchS_of rfl d166_l0_ok
private def h165 : HereWit := HD d166
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T] h165 = true := checkHereWit_deadDesub_of (st' := h165_st) rfl d166_ok
private def h178 : HereWit := (DF 2)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T,F] h178 = true := rfl
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,F,F] t179 = true := rfl
private def h181 : HereWit := (DF 2)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T,F,T] h181 = true := rfl
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,F,T,F] t182 = true := rfl
private def h184_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d185_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d185_tl_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 10 d185_tl = true := rfl
private def d186 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 9) d186 = true := rfl
private def d185_l9 : List DesubTree := d186 :: d185_tl
private theorem d185_l9_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 9 d185_l9 = true := checkDesubChildren_cons_of d186_ok d185_tl_ok
private def d187 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 8) d187 = true := rfl
private def d185_l8 : List DesubTree := d187 :: d185_l9
private theorem d185_l8_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 8 d185_l8 = true := checkDesubChildren_cons_of d187_ok d185_l9_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 7) d188 = true := rfl
private def d185_l7 : List DesubTree := d188 :: d185_l8
private theorem d185_l7_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 7 d185_l7 = true := checkDesubChildren_cons_of d188_ok d185_l8_ok
private def d189 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 6) d189 = true := rfl
private def d185_l6 : List DesubTree := d189 :: d185_l7
private theorem d185_l6_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 6 d185_l6 = true := checkDesubChildren_cons_of d189_ok d185_l7_ok
private def d190 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 5) d190 = true := rfl
private def d185_l5 : List DesubTree := d190 :: d185_l6
private theorem d185_l5_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 5 d185_l5 = true := checkDesubChildren_cons_of d190_ok d185_l6_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 4) d191 = true := rfl
private def d185_l4 : List DesubTree := d191 :: d185_l5
private theorem d185_l4_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 4 d185_l4 = true := checkDesubChildren_cons_of d191_ok d185_l5_ok
private def d192 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 3) d192 = true := rfl
private def d185_l3 : List DesubTree := d192 :: d185_l4
private theorem d185_l3_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 3 d185_l3 = true := checkDesubChildren_cons_of d192_ok d185_l4_ok
private def d193 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 2) d193 = true := rfl
private def d185_l2 : List DesubTree := d193 :: d185_l3
private theorem d185_l2_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 2 d185_l2 = true := checkDesubChildren_cons_of d193_ok d185_l3_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 1) d194 = true := rfl
private def d185_l1 : List DesubTree := d194 :: d185_l2
private theorem d185_l1_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 1 d185_l1 = true := checkDesubChildren_cons_of d194_ok d185_l2_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h184_st (A0.setS 0 0) d195 = true := rfl
private def d185_l0 : List DesubTree := d195 :: d185_l1
private theorem d185_l0_ok : checkDesubChildren certSigmaS1Tbl h184_st A0 0 T 0 d185_l0 = true := checkDesubChildren_cons_of d195_ok d185_l1_ok
private def d185 : DesubTree := BS 0 d185_l0
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h184_st A0 d185 = true := checkDesubTree_branchS_of rfl d185_l0_ok
private def h184 : HereWit := HD d185
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T,F,T,T] h184 = true := checkHereWit_deadDesub_of (st' := h184_st) rfl d185_ok
private def t183 : ShortTree := SL h184
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,F,T,T] t183 = true := checkShortTree_leaf_of rfl h184_ok
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,F,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def h197_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d198_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d198_tl_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 10 d198_tl = true := rfl
private def d199 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d199_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 9) d199 = true := rfl
private def d198_l9 : List DesubTree := d199 :: d198_tl
private theorem d198_l9_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 9 d198_l9 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d200 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d200_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 8) d200 = true := rfl
private def d198_l8 : List DesubTree := d200 :: d198_l9
private theorem d198_l8_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 8 d198_l8 = true := checkDesubChildren_cons_of d200_ok d198_l9_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 7) d201 = true := rfl
private def d198_l7 : List DesubTree := d201 :: d198_l8
private theorem d198_l7_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 7 d198_l7 = true := checkDesubChildren_cons_of d201_ok d198_l8_ok
private def d202 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 6) d202 = true := rfl
private def d198_l6 : List DesubTree := d202 :: d198_l7
private theorem d198_l6_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 6 d198_l6 = true := checkDesubChildren_cons_of d202_ok d198_l7_ok
private def d203 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 5) d203 = true := rfl
private def d198_l5 : List DesubTree := d203 :: d198_l6
private theorem d198_l5_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 5 d198_l5 = true := checkDesubChildren_cons_of d203_ok d198_l6_ok
private def d204 : DesubTree := (DL 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 4) d204 = true := rfl
private def d198_l4 : List DesubTree := d204 :: d198_l5
private theorem d198_l4_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 4 d198_l4 = true := checkDesubChildren_cons_of d204_ok d198_l5_ok
private def d205 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 3) d205 = true := rfl
private def d198_l3 : List DesubTree := d205 :: d198_l4
private theorem d198_l3_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 3 d198_l3 = true := checkDesubChildren_cons_of d205_ok d198_l4_ok
private def d206 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 2) d206 = true := rfl
private def d198_l2 : List DesubTree := d206 :: d198_l3
private theorem d198_l2_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 2 d198_l2 = true := checkDesubChildren_cons_of d206_ok d198_l3_ok
private def d207 : DesubTree := (DL 0)
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 1) d207 = true := rfl
private def d198_l1 : List DesubTree := d207 :: d198_l2
private theorem d198_l1_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 1 d198_l1 = true := checkDesubChildren_cons_of d207_ok d198_l2_ok
private def d208 : DesubTree := (DL 0)
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h197_st (A0.setS 0 0) d208 = true := rfl
private def d198_l0 : List DesubTree := d208 :: d198_l1
private theorem d198_l0_ok : checkDesubChildren certSigmaS1Tbl h197_st A0 0 T 0 d198_l0 = true := checkDesubChildren_cons_of d208_ok d198_l1_ok
private def d198 : DesubTree := BS 0 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h197_st A0 d198 = true := checkDesubTree_branchS_of rfl d198_l0_ok
private def h197 : HereWit := HD d198
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T,T] h197 = true := checkHereWit_deadDesub_of (st' := h197_st) rfl d198_ok
private def h210_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d211_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d211_tl_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 10 d211_tl = true := rfl
private def d212 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 9) d212 = true := rfl
private def d211_l9 : List DesubTree := d212 :: d211_tl
private theorem d211_l9_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 9 d211_l9 = true := checkDesubChildren_cons_of d212_ok d211_tl_ok
private def d213 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 8) d213 = true := rfl
private def d211_l8 : List DesubTree := d213 :: d211_l9
private theorem d211_l8_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 8 d211_l8 = true := checkDesubChildren_cons_of d213_ok d211_l9_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 7) d214 = true := rfl
private def d211_l7 : List DesubTree := d214 :: d211_l8
private theorem d211_l7_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 7 d211_l7 = true := checkDesubChildren_cons_of d214_ok d211_l8_ok
private def d215 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d215_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 6) d215 = true := rfl
private def d211_l6 : List DesubTree := d215 :: d211_l7
private theorem d211_l6_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 6 d211_l6 = true := checkDesubChildren_cons_of d215_ok d211_l7_ok
private def d216 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d216_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 5) d216 = true := rfl
private def d211_l5 : List DesubTree := d216 :: d211_l6
private theorem d211_l5_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 5 d211_l5 = true := checkDesubChildren_cons_of d216_ok d211_l6_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 4) d217 = true := rfl
private def d211_l4 : List DesubTree := d217 :: d211_l5
private theorem d211_l4_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 4 d211_l4 = true := checkDesubChildren_cons_of d217_ok d211_l5_ok
private def d218 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d218_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 3) d218 = true := rfl
private def d211_l3 : List DesubTree := d218 :: d211_l4
private theorem d211_l3_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 3 d211_l3 = true := checkDesubChildren_cons_of d218_ok d211_l4_ok
private def d219 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d219_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 2) d219 = true := rfl
private def d211_l2 : List DesubTree := d219 :: d211_l3
private theorem d211_l2_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 2 d211_l2 = true := checkDesubChildren_cons_of d219_ok d211_l3_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 1) d220 = true := rfl
private def d211_l1 : List DesubTree := d220 :: d211_l2
private theorem d211_l1_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 1 d211_l1 = true := checkDesubChildren_cons_of d220_ok d211_l2_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS1Tbl h210_st (A0.setS 0 0) d221 = true := rfl
private def d211_l0 : List DesubTree := d221 :: d211_l1
private theorem d211_l0_ok : checkDesubChildren certSigmaS1Tbl h210_st A0 0 T 0 d211_l0 = true := checkDesubChildren_cons_of d221_ok d211_l1_ok
private def d211 : DesubTree := BS 0 d211_l0
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h210_st A0 d211 = true := checkDesubTree_branchS_of rfl d211_l0_ok
private def h210 : HereWit := HD d211
private theorem h210_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,F,T,T,F,F,T,T,F] h210 = true := checkHereWit_deadDesub_of (st' := h210_st) rfl d211_ok
private def t222 : ShortTree := (SL (DF 2))
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,T,F,F] t222 = true := rfl
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,T,F,T] t223 = true := rfl
private def t209 : ShortTree := SN (some h210) t222 t223
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,T,F] t209 = true := checkShortTree_node_of h210_ok t222_ok t223_ok
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,T,T] t224 = true := rfl
private def t196 : ShortTree := SN (some h197) t209 t224
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T,T] t196 = true := checkShortTree_node_of h197_ok t209_ok t224_ok
private def t164 : ShortTree := SN (some h165) t177 t196
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F,T] t164 = true := checkShortTree_node_of h165_ok t177_ok t196_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,F] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F,T] t225 = true := rfl
private def t148 : ShortTree := SN (some h149) t161 t225
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,F] t148 = true := checkShortTree_node_of h149_ok t161_ok t225_ok
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T,T] t226 = true := rfl
private def t135 : ShortTree := SN (some h136) t148 t226
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T,T] t135 = true := checkShortTree_node_of h136_ok t148_ok t226_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F,T] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t19 : ShortTree := SN (some h20) t32 t132
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,F] t19 = true := checkShortTree_node_of h20_ok t32_ok t132_ok
private def h228_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F]] [F] [])] 7)
private def d229_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d229_tl_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 10 d229_tl = true := rfl
private def d230 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 9) d230 = true := rfl
private def d229_l9 : List DesubTree := d230 :: d229_tl
private theorem d229_l9_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 9 d229_l9 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d231 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 8) d231 = true := rfl
private def d229_l8 : List DesubTree := d231 :: d229_l9
private theorem d229_l8_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 8 d229_l8 = true := checkDesubChildren_cons_of d231_ok d229_l9_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 7) d232 = true := rfl
private def d229_l7 : List DesubTree := d232 :: d229_l8
private theorem d229_l7_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 7 d229_l7 = true := checkDesubChildren_cons_of d232_ok d229_l8_ok
private def d233 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 6) d233 = true := rfl
private def d229_l6 : List DesubTree := d233 :: d229_l7
private theorem d229_l6_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 6 d229_l6 = true := checkDesubChildren_cons_of d233_ok d229_l7_ok
private def d234 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 5) d234 = true := rfl
private def d229_l5 : List DesubTree := d234 :: d229_l6
private theorem d229_l5_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 5 d229_l5 = true := checkDesubChildren_cons_of d234_ok d229_l6_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 4) d235 = true := rfl
private def d229_l4 : List DesubTree := d235 :: d229_l5
private theorem d229_l4_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 4 d229_l4 = true := checkDesubChildren_cons_of d235_ok d229_l5_ok
private def d236 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 3) d236 = true := rfl
private def d229_l3 : List DesubTree := d236 :: d229_l4
private theorem d229_l3_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 3 d229_l3 = true := checkDesubChildren_cons_of d236_ok d229_l4_ok
private def d237 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 2) d237 = true := rfl
private def d229_l2 : List DesubTree := d237 :: d229_l3
private theorem d229_l2_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 2 d229_l2 = true := checkDesubChildren_cons_of d237_ok d229_l3_ok
private def d238 : DesubTree := (DL 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 1) d238 = true := rfl
private def d229_l1 : List DesubTree := d238 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 1 d229_l1 = true := checkDesubChildren_cons_of d238_ok d229_l2_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h228_st (A0.setS 0 0) d239 = true := rfl
private def d229_l0 : List DesubTree := d239 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS1Tbl h228_st A0 0 T 0 d229_l0 = true := checkDesubChildren_cons_of d239_ok d229_l1_ok
private def d229 : DesubTree := BS 0 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h228_st A0 d229 = true := checkDesubTree_branchS_of rfl d229_l0_ok
private def h228 : HereWit := HD d229
private theorem h228_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T] h228 = true := checkHereWit_deadDesub_of (st' := h228_st) rfl d229_ok
private def h241_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F]] [F] [])] 7)
private def d242_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d242_tl_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 10 d242_tl = true := rfl
private def d243 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 9) d243 = true := rfl
private def d242_l9 : List DesubTree := d243 :: d242_tl
private theorem d242_l9_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 9 d242_l9 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d244 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 8) d244 = true := rfl
private def d242_l8 : List DesubTree := d244 :: d242_l9
private theorem d242_l8_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 8 d242_l8 = true := checkDesubChildren_cons_of d244_ok d242_l9_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 7) d245 = true := rfl
private def d242_l7 : List DesubTree := d245 :: d242_l8
private theorem d242_l7_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 7 d242_l7 = true := checkDesubChildren_cons_of d245_ok d242_l8_ok
private def d246 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 6) d246 = true := rfl
private def d242_l6 : List DesubTree := d246 :: d242_l7
private theorem d242_l6_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 6 d242_l6 = true := checkDesubChildren_cons_of d246_ok d242_l7_ok
private def d247 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 5) d247 = true := rfl
private def d242_l5 : List DesubTree := d247 :: d242_l6
private theorem d242_l5_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 5 d242_l5 = true := checkDesubChildren_cons_of d247_ok d242_l6_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 4) d248 = true := rfl
private def d242_l4 : List DesubTree := d248 :: d242_l5
private theorem d242_l4_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 4 d242_l4 = true := checkDesubChildren_cons_of d248_ok d242_l5_ok
private def d249 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 3) d249 = true := rfl
private def d242_l3 : List DesubTree := d249 :: d242_l4
private theorem d242_l3_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 3 d242_l3 = true := checkDesubChildren_cons_of d249_ok d242_l4_ok
private def d250 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 2) d250 = true := rfl
private def d242_l2 : List DesubTree := d250 :: d242_l3
private theorem d242_l2_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 2 d242_l2 = true := checkDesubChildren_cons_of d250_ok d242_l3_ok
private def d251 : DesubTree := (DL 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 1) d251 = true := rfl
private def d242_l1 : List DesubTree := d251 :: d242_l2
private theorem d242_l1_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 1 d242_l1 = true := checkDesubChildren_cons_of d251_ok d242_l2_ok
private def d252 : DesubTree := (DL 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h241_st (A0.setS 0 0) d252 = true := rfl
private def d242_l0 : List DesubTree := d252 :: d242_l1
private theorem d242_l0_ok : checkDesubChildren certSigmaS1Tbl h241_st A0 0 T 0 d242_l0 = true := checkDesubChildren_cons_of d252_ok d242_l1_ok
private def d242 : DesubTree := BS 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h241_st A0 d242 = true := checkDesubTree_branchS_of rfl d242_l0_ok
private def h241 : HereWit := HD d242
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F] h241 = true := checkHereWit_deadDesub_of (st' := h241_st) rfl d242_ok
private def h254 : HereWit := (DF 2)
private theorem h254_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F] h254 = true := rfl
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,F] t255 = true := rfl
private def h257_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d258_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d258_tl_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 10 d258_tl = true := rfl
private def d259 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 9) d259 = true := rfl
private def d258_l9 : List DesubTree := d259 :: d258_tl
private theorem d258_l9_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 9 d258_l9 = true := checkDesubChildren_cons_of d259_ok d258_tl_ok
private def d260 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 8) d260 = true := rfl
private def d258_l8 : List DesubTree := d260 :: d258_l9
private theorem d258_l8_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 8 d258_l8 = true := checkDesubChildren_cons_of d260_ok d258_l9_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 7) d261 = true := rfl
private def d258_l7 : List DesubTree := d261 :: d258_l8
private theorem d258_l7_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 7 d258_l7 = true := checkDesubChildren_cons_of d261_ok d258_l8_ok
private def d262 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 6) d262 = true := rfl
private def d258_l6 : List DesubTree := d262 :: d258_l7
private theorem d258_l6_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 6 d258_l6 = true := checkDesubChildren_cons_of d262_ok d258_l7_ok
private def d263 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 5) d263 = true := rfl
private def d258_l5 : List DesubTree := d263 :: d258_l6
private theorem d258_l5_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 5 d258_l5 = true := checkDesubChildren_cons_of d263_ok d258_l6_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 4) d264 = true := rfl
private def d258_l4 : List DesubTree := d264 :: d258_l5
private theorem d258_l4_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 4 d258_l4 = true := checkDesubChildren_cons_of d264_ok d258_l5_ok
private def d265 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 3) d265 = true := rfl
private def d258_l3 : List DesubTree := d265 :: d258_l4
private theorem d258_l3_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 3 d258_l3 = true := checkDesubChildren_cons_of d265_ok d258_l4_ok
private def d266 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 2) d266 = true := rfl
private def d258_l2 : List DesubTree := d266 :: d258_l3
private theorem d258_l2_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 2 d258_l2 = true := checkDesubChildren_cons_of d266_ok d258_l3_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 1) d267 = true := rfl
private def d258_l1 : List DesubTree := d267 :: d258_l2
private theorem d258_l1_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 1 d258_l1 = true := checkDesubChildren_cons_of d267_ok d258_l2_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl h257_st (A0.setS 0 0) d268 = true := rfl
private def d258_l0 : List DesubTree := d268 :: d258_l1
private theorem d258_l0_ok : checkDesubChildren certSigmaS1Tbl h257_st A0 0 T 0 d258_l0 = true := checkDesubChildren_cons_of d268_ok d258_l1_ok
private def d258 : DesubTree := BS 0 d258_l0
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h257_st A0 d258 = true := checkDesubTree_branchS_of rfl d258_l0_ok
private def h257 : HereWit := HD d258
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T] h257 = true := checkHereWit_deadDesub_of (st' := h257_st) rfl d258_ok
private def h270_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d271_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d271_tl_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 10 d271_tl = true := rfl
private def d272 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d272_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 9) d272 = true := rfl
private def d271_l9 : List DesubTree := d272 :: d271_tl
private theorem d271_l9_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 9 d271_l9 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d273 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d273_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 8) d273 = true := rfl
private def d271_l8 : List DesubTree := d273 :: d271_l9
private theorem d271_l8_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 8 d271_l8 = true := checkDesubChildren_cons_of d273_ok d271_l9_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 7) d274 = true := rfl
private def d271_l7 : List DesubTree := d274 :: d271_l8
private theorem d271_l7_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 7 d271_l7 = true := checkDesubChildren_cons_of d274_ok d271_l8_ok
private def d275 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 6) d275 = true := rfl
private def d271_l6 : List DesubTree := d275 :: d271_l7
private theorem d271_l6_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 6 d271_l6 = true := checkDesubChildren_cons_of d275_ok d271_l7_ok
private def d276 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 5) d276 = true := rfl
private def d271_l5 : List DesubTree := d276 :: d271_l6
private theorem d271_l5_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 5 d271_l5 = true := checkDesubChildren_cons_of d276_ok d271_l6_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 4) d277 = true := rfl
private def d271_l4 : List DesubTree := d277 :: d271_l5
private theorem d271_l4_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 4 d271_l4 = true := checkDesubChildren_cons_of d277_ok d271_l5_ok
private def d278 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d278_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 3) d278 = true := rfl
private def d271_l3 : List DesubTree := d278 :: d271_l4
private theorem d271_l3_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 3 d271_l3 = true := checkDesubChildren_cons_of d278_ok d271_l4_ok
private def d279 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d279_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 2) d279 = true := rfl
private def d271_l2 : List DesubTree := d279 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 2 d271_l2 = true := checkDesubChildren_cons_of d279_ok d271_l3_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 1) d280 = true := rfl
private def d271_l1 : List DesubTree := d280 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 1 d271_l1 = true := checkDesubChildren_cons_of d280_ok d271_l2_ok
private def d281 : DesubTree := (DL 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h270_st (A0.setS 0 0) d281 = true := rfl
private def d271_l0 : List DesubTree := d281 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS1Tbl h270_st A0 0 T 0 d271_l0 = true := checkDesubChildren_cons_of d281_ok d271_l1_ok
private def d271 : DesubTree := BS 0 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS1Tbl h270_st A0 d271 = true := checkDesubTree_branchS_of rfl d271_l0_ok
private def h270 : HereWit := HD d271
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T,F] h270 = true := checkHereWit_deadDesub_of (st' := h270_st) rfl d271_ok
private def h283 : HereWit := (DF 2)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T,F,F] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,F] t284 = true := rfl
private def h286_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d287_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 10 d287_tl = true := rfl
private def d288 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 9) d288 = true := rfl
private def d287_l9 : List DesubTree := d288 :: d287_tl
private theorem d287_l9_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 9 d287_l9 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 8) d289 = true := rfl
private def d287_l8 : List DesubTree := d289 :: d287_l9
private theorem d287_l8_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 8 d287_l8 = true := checkDesubChildren_cons_of d289_ok d287_l9_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 7) d290 = true := rfl
private def d287_l7 : List DesubTree := d290 :: d287_l8
private theorem d287_l7_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 7 d287_l7 = true := checkDesubChildren_cons_of d290_ok d287_l8_ok
private def d291 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 6) d291 = true := rfl
private def d287_l6 : List DesubTree := d291 :: d287_l7
private theorem d287_l6_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 6 d287_l6 = true := checkDesubChildren_cons_of d291_ok d287_l7_ok
private def d292 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 5) d292 = true := rfl
private def d287_l5 : List DesubTree := d292 :: d287_l6
private theorem d287_l5_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 5 d287_l5 = true := checkDesubChildren_cons_of d292_ok d287_l6_ok
private def d293 : DesubTree := (DL 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 4) d293 = true := rfl
private def d287_l4 : List DesubTree := d293 :: d287_l5
private theorem d287_l4_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 4 d287_l4 = true := checkDesubChildren_cons_of d293_ok d287_l5_ok
private def d294 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 3) d294 = true := rfl
private def d287_l3 : List DesubTree := d294 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 3 d287_l3 = true := checkDesubChildren_cons_of d294_ok d287_l4_ok
private def d295 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 2) d295 = true := rfl
private def d287_l2 : List DesubTree := d295 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 2 d287_l2 = true := checkDesubChildren_cons_of d295_ok d287_l3_ok
private def d296 : DesubTree := (DL 0)
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 1) d296 = true := rfl
private def d287_l1 : List DesubTree := d296 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 1 d287_l1 = true := checkDesubChildren_cons_of d296_ok d287_l2_ok
private def d297 : DesubTree := (DL 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h286_st (A0.setS 0 0) d297 = true := rfl
private def d287_l0 : List DesubTree := d297 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl h286_st A0 0 T 0 d287_l0 = true := checkDesubChildren_cons_of d297_ok d287_l1_ok
private def d287 : DesubTree := BS 0 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h286_st A0 d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def h286 : HereWit := HD d287
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T,F,F,T] h286 = true := checkHereWit_deadDesub_of (st' := h286_st) rfl d287_ok
private def t298 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,T,F] t298 = true := rfl
private def h300_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d301_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d301_tl_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 10 d301_tl = true := rfl
private def d302 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 9) d302 = true := rfl
private def d301_l9 : List DesubTree := d302 :: d301_tl
private theorem d301_l9_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 9 d301_l9 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 8) d303 = true := rfl
private def d301_l8 : List DesubTree := d303 :: d301_l9
private theorem d301_l8_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 8 d301_l8 = true := checkDesubChildren_cons_of d303_ok d301_l9_ok
private def d304 : DesubTree := (DL 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 7) d304 = true := rfl
private def d301_l7 : List DesubTree := d304 :: d301_l8
private theorem d301_l7_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 7 d301_l7 = true := checkDesubChildren_cons_of d304_ok d301_l8_ok
private def d305 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 6) d305 = true := rfl
private def d301_l6 : List DesubTree := d305 :: d301_l7
private theorem d301_l6_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 6 d301_l6 = true := checkDesubChildren_cons_of d305_ok d301_l7_ok
private def d306 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 5) d306 = true := rfl
private def d301_l5 : List DesubTree := d306 :: d301_l6
private theorem d301_l5_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 5 d301_l5 = true := checkDesubChildren_cons_of d306_ok d301_l6_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 4) d307 = true := rfl
private def d301_l4 : List DesubTree := d307 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 4 d301_l4 = true := checkDesubChildren_cons_of d307_ok d301_l5_ok
private def d308 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 3) d308 = true := rfl
private def d301_l3 : List DesubTree := d308 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 3 d301_l3 = true := checkDesubChildren_cons_of d308_ok d301_l4_ok
private def d309 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 2) d309 = true := rfl
private def d301_l2 : List DesubTree := d309 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 2 d301_l2 = true := checkDesubChildren_cons_of d309_ok d301_l3_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 1) d310 = true := rfl
private def d301_l1 : List DesubTree := d310 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 1 d301_l1 = true := checkDesubChildren_cons_of d310_ok d301_l2_ok
private def d311 : DesubTree := (DL 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h300_st (A0.setS 0 0) d311 = true := rfl
private def d301_l0 : List DesubTree := d311 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS1Tbl h300_st A0 0 T 0 d301_l0 = true := checkDesubChildren_cons_of d311_ok d301_l1_ok
private def d301 : DesubTree := BS 0 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h300_st A0 d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def h300 : HereWit := HD d301
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T,F,F,T,T] h300 = true := checkHereWit_deadDesub_of (st' := h300_st) rfl d301_ok
private def h313_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d314_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d314_tl_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 10 d314_tl = true := rfl
private def d315 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 9) d315 = true := rfl
private def d314_l9 : List DesubTree := d315 :: d314_tl
private theorem d314_l9_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 9 d314_l9 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 8) d316 = true := rfl
private def d314_l8 : List DesubTree := d316 :: d314_l9
private theorem d314_l8_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 8 d314_l8 = true := checkDesubChildren_cons_of d316_ok d314_l9_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 7) d317 = true := rfl
private def d314_l7 : List DesubTree := d317 :: d314_l8
private theorem d314_l7_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 7 d314_l7 = true := checkDesubChildren_cons_of d317_ok d314_l8_ok
private def d318 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 6) d318 = true := rfl
private def d314_l6 : List DesubTree := d318 :: d314_l7
private theorem d314_l6_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 6 d314_l6 = true := checkDesubChildren_cons_of d318_ok d314_l7_ok
private def d319 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 5) d319 = true := rfl
private def d314_l5 : List DesubTree := d319 :: d314_l6
private theorem d314_l5_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 5 d314_l5 = true := checkDesubChildren_cons_of d319_ok d314_l6_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 4) d320 = true := rfl
private def d314_l4 : List DesubTree := d320 :: d314_l5
private theorem d314_l4_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d320_ok d314_l5_ok
private def d321 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 3) d321 = true := rfl
private def d314_l3 : List DesubTree := d321 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d321_ok d314_l4_ok
private def d322 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 2) d322 = true := rfl
private def d314_l2 : List DesubTree := d322 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d322_ok d314_l3_ok
private def d323 : DesubTree := (DL 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 1) d323 = true := rfl
private def d314_l1 : List DesubTree := d323 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d323_ok d314_l2_ok
private def d324 : DesubTree := (DL 0)
private theorem d324_ok : checkDesubTree certSigmaS1Tbl h313_st (A0.setS 0 0) d324 = true := rfl
private def d314_l0 : List DesubTree := d324 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS1Tbl h313_st A0 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d324_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS1Tbl h313_st A0 d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def h313 : HereWit := HD d314
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,F,T,T,F,F,T,F,F,T,T,F] h313 = true := checkHereWit_deadDesub_of (st' := h313_st) rfl d314_ok
private def t312 : ShortTree := SL h313
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t312 = true := checkShortTree_leaf_of rfl h313_ok
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t325 = true := rfl
private def t299 : ShortTree := SN (some h300) t312 t325
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,T,T] t299 = true := checkShortTree_node_of h300_ok t312_ok t325_ok
private def t285 : ShortTree := SN (some h286) t298 t299
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F,T] t285 = true := checkShortTree_node_of h286_ok t298_ok t299_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F,T] t326 = true := rfl
private def t269 : ShortTree := SN (some h270) t282 t326
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,F] t269 = true := checkShortTree_node_of h270_ok t282_ok t326_ok
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T,T] t327 = true := rfl
private def t256 : ShortTree := SN (some h257) t269 t327
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F,T] t256 = true := checkShortTree_node_of h257_ok t269_ok t327_ok
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,F] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F,T] t328 = true := rfl
private def t240 : ShortTree := SN (some h241) t253 t328
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,F] t240 = true := checkShortTree_node_of h241_ok t253_ok t328_ok
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T,T] t329 = true := rfl
private def t227 : ShortTree := SN (some h228) t240 t329
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T,T] t227 = true := checkShortTree_node_of h228_ok t240_ok t329_ok
private def t6 : ShortTree := SN (some h7) t19 t227
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t19_ok t227_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h331 : HereWit := (DF 2)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T] h331 = true := rfl
private def t332 : ShortTree := (PL 2 1)
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,F] t332 = true := rfl
private def h334_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F]] [F] [])] 7)
private def d335_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d335_tl_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 10 d335_tl = true := rfl
private def d336 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 9) d336 = true := rfl
private def d335_l9 : List DesubTree := d336 :: d335_tl
private theorem d335_l9_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 9 d335_l9 = true := checkDesubChildren_cons_of d336_ok d335_tl_ok
private def d337 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 8) d337 = true := rfl
private def d335_l8 : List DesubTree := d337 :: d335_l9
private theorem d335_l8_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 8 d335_l8 = true := checkDesubChildren_cons_of d337_ok d335_l9_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 7) d338 = true := rfl
private def d335_l7 : List DesubTree := d338 :: d335_l8
private theorem d335_l7_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 7 d335_l7 = true := checkDesubChildren_cons_of d338_ok d335_l8_ok
private def d339 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 6) d339 = true := rfl
private def d335_l6 : List DesubTree := d339 :: d335_l7
private theorem d335_l6_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 6 d335_l6 = true := checkDesubChildren_cons_of d339_ok d335_l7_ok
private def d340 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 5) d340 = true := rfl
private def d335_l5 : List DesubTree := d340 :: d335_l6
private theorem d335_l5_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 5 d335_l5 = true := checkDesubChildren_cons_of d340_ok d335_l6_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 4) d341 = true := rfl
private def d335_l4 : List DesubTree := d341 :: d335_l5
private theorem d335_l4_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 4 d335_l4 = true := checkDesubChildren_cons_of d341_ok d335_l5_ok
private def d342 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 3) d342 = true := rfl
private def d335_l3 : List DesubTree := d342 :: d335_l4
private theorem d335_l3_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 3 d335_l3 = true := checkDesubChildren_cons_of d342_ok d335_l4_ok
private def d343 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 2) d343 = true := rfl
private def d335_l2 : List DesubTree := d343 :: d335_l3
private theorem d335_l2_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 2 d335_l2 = true := checkDesubChildren_cons_of d343_ok d335_l3_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 1) d344 = true := rfl
private def d335_l1 : List DesubTree := d344 :: d335_l2
private theorem d335_l1_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 1 d335_l1 = true := checkDesubChildren_cons_of d344_ok d335_l2_ok
private def d345 : DesubTree := (DL 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h334_st (A0.setS 0 0) d345 = true := rfl
private def d335_l0 : List DesubTree := d345 :: d335_l1
private theorem d335_l0_ok : checkDesubChildren certSigmaS1Tbl h334_st A0 0 T 0 d335_l0 = true := checkDesubChildren_cons_of d345_ok d335_l1_ok
private def d335 : DesubTree := BS 0 d335_l0
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h334_st A0 d335 = true := checkDesubTree_branchS_of rfl d335_l0_ok
private def h334 : HereWit := HD d335
private theorem h334_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T] h334 = true := checkHereWit_deadDesub_of (st' := h334_st) rfl d335_ok
private def h347_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F]] [F] [])] 7)
private def d348_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d348_tl_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 10 d348_tl = true := rfl
private def d349 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d349_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 9) d349 = true := rfl
private def d348_l9 : List DesubTree := d349 :: d348_tl
private theorem d348_l9_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 9 d348_l9 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d350_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 8) d350 = true := rfl
private def d348_l8 : List DesubTree := d350 :: d348_l9
private theorem d348_l8_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 8 d348_l8 = true := checkDesubChildren_cons_of d350_ok d348_l9_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 7) d351 = true := rfl
private def d348_l7 : List DesubTree := d351 :: d348_l8
private theorem d348_l7_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 7 d348_l7 = true := checkDesubChildren_cons_of d351_ok d348_l8_ok
private def d352 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d352_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 6) d352 = true := rfl
private def d348_l6 : List DesubTree := d352 :: d348_l7
private theorem d348_l6_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 6 d348_l6 = true := checkDesubChildren_cons_of d352_ok d348_l7_ok
private def d353 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d353_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 5) d353 = true := rfl
private def d348_l5 : List DesubTree := d353 :: d348_l6
private theorem d348_l5_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 5 d348_l5 = true := checkDesubChildren_cons_of d353_ok d348_l6_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 4) d354 = true := rfl
private def d348_l4 : List DesubTree := d354 :: d348_l5
private theorem d348_l4_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 4 d348_l4 = true := checkDesubChildren_cons_of d354_ok d348_l5_ok
private def d355 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d355_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 3) d355 = true := rfl
private def d348_l3 : List DesubTree := d355 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 3 d348_l3 = true := checkDesubChildren_cons_of d355_ok d348_l4_ok
private def d356 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d356_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 2) d356 = true := rfl
private def d348_l2 : List DesubTree := d356 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 2 d348_l2 = true := checkDesubChildren_cons_of d356_ok d348_l3_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 1) d357 = true := rfl
private def d348_l1 : List DesubTree := d357 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 1 d348_l1 = true := checkDesubChildren_cons_of d357_ok d348_l2_ok
private def d358 : DesubTree := (DL 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl h347_st (A0.setS 0 0) d358 = true := rfl
private def d348_l0 : List DesubTree := d358 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS1Tbl h347_st A0 0 T 0 d348_l0 = true := checkDesubChildren_cons_of d358_ok d348_l1_ok
private def d348 : DesubTree := BS 0 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS1Tbl h347_st A0 d348 = true := checkDesubTree_branchS_of rfl d348_l0_ok
private def h347 : HereWit := HD d348
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F] h347 = true := checkHereWit_deadDesub_of (st' := h347_st) rfl d348_ok
private def h360 : HereWit := (DF 2)
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F] h360 = true := rfl
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,F] t361 = true := rfl
private def h363_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d364_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 10 d364_tl = true := rfl
private def d365 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 9) d365 = true := rfl
private def d364_l9 : List DesubTree := d365 :: d364_tl
private theorem d364_l9_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 9 d364_l9 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 8) d366 = true := rfl
private def d364_l8 : List DesubTree := d366 :: d364_l9
private theorem d364_l8_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 8 d364_l8 = true := checkDesubChildren_cons_of d366_ok d364_l9_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 7) d367 = true := rfl
private def d364_l7 : List DesubTree := d367 :: d364_l8
private theorem d364_l7_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 7 d364_l7 = true := checkDesubChildren_cons_of d367_ok d364_l8_ok
private def d368 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 6) d368 = true := rfl
private def d364_l6 : List DesubTree := d368 :: d364_l7
private theorem d364_l6_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 6 d364_l6 = true := checkDesubChildren_cons_of d368_ok d364_l7_ok
private def d369 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 5) d369 = true := rfl
private def d364_l5 : List DesubTree := d369 :: d364_l6
private theorem d364_l5_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 5 d364_l5 = true := checkDesubChildren_cons_of d369_ok d364_l6_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 4) d370 = true := rfl
private def d364_l4 : List DesubTree := d370 :: d364_l5
private theorem d364_l4_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 4 d364_l4 = true := checkDesubChildren_cons_of d370_ok d364_l5_ok
private def d371 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d371_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 3) d371 = true := rfl
private def d364_l3 : List DesubTree := d371 :: d364_l4
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 3 d364_l3 = true := checkDesubChildren_cons_of d371_ok d364_l4_ok
private def d372 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 2) d372 = true := rfl
private def d364_l2 : List DesubTree := d372 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 2 d364_l2 = true := checkDesubChildren_cons_of d372_ok d364_l3_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 1) d373 = true := rfl
private def d364_l1 : List DesubTree := d373 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 1 d364_l1 = true := checkDesubChildren_cons_of d373_ok d364_l2_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h363_st (A0.setS 0 0) d374 = true := rfl
private def d364_l0 : List DesubTree := d374 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl h363_st A0 0 T 0 d364_l0 = true := checkDesubChildren_cons_of d374_ok d364_l1_ok
private def d364 : DesubTree := BS 0 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h363_st A0 d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def h363 : HereWit := HD d364
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T] h363 = true := checkHereWit_deadDesub_of (st' := h363_st) rfl d364_ok
private def h376 : HereWit := (DF 2)
private theorem h376_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,F] h376 = true := rfl
private def t377 : ShortTree := (PL 2 1)
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,F] t377 = true := rfl
private def h379 : HereWit := (DF 2)
private theorem h379_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,F,T] h379 = true := rfl
private def t380 : ShortTree := PF
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,F] t380 = true := rfl
private def h382_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d383_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d383_tl_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 10 d383_tl = true := rfl
private def d384 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d384_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 9) d384 = true := rfl
private def d383_l9 : List DesubTree := d384 :: d383_tl
private theorem d383_l9_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 9 d383_l9 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d385_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 8) d385 = true := rfl
private def d383_l8 : List DesubTree := d385 :: d383_l9
private theorem d383_l8_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 8 d383_l8 = true := checkDesubChildren_cons_of d385_ok d383_l9_ok
private def d386 : DesubTree := (DL 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 7) d386 = true := rfl
private def d383_l7 : List DesubTree := d386 :: d383_l8
private theorem d383_l7_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 7 d383_l7 = true := checkDesubChildren_cons_of d386_ok d383_l8_ok
private def d387 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 6) d387 = true := rfl
private def d383_l6 : List DesubTree := d387 :: d383_l7
private theorem d383_l6_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 6 d383_l6 = true := checkDesubChildren_cons_of d387_ok d383_l7_ok
private def d388 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 5) d388 = true := rfl
private def d383_l5 : List DesubTree := d388 :: d383_l6
private theorem d383_l5_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 5 d383_l5 = true := checkDesubChildren_cons_of d388_ok d383_l6_ok
private def d389 : DesubTree := (DL 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 4) d389 = true := rfl
private def d383_l4 : List DesubTree := d389 :: d383_l5
private theorem d383_l4_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 4 d383_l4 = true := checkDesubChildren_cons_of d389_ok d383_l5_ok
private def d390 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 3) d390 = true := rfl
private def d383_l3 : List DesubTree := d390 :: d383_l4
private theorem d383_l3_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 3 d383_l3 = true := checkDesubChildren_cons_of d390_ok d383_l4_ok
private def d391 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 2) d391 = true := rfl
private def d383_l2 : List DesubTree := d391 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 2 d383_l2 = true := checkDesubChildren_cons_of d391_ok d383_l3_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 1) d392 = true := rfl
private def d383_l1 : List DesubTree := d392 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 1 d383_l1 = true := checkDesubChildren_cons_of d392_ok d383_l2_ok
private def d393 : DesubTree := (DL 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h382_st (A0.setS 0 0) d393 = true := rfl
private def d383_l0 : List DesubTree := d393 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS1Tbl h382_st A0 0 T 0 d383_l0 = true := checkDesubChildren_cons_of d393_ok d383_l1_ok
private def d383 : DesubTree := BS 0 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h382_st A0 d383 = true := checkDesubTree_branchS_of rfl d383_l0_ok
private def h382 : HereWit := HD d383
private theorem h382_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,F,T,T] h382 = true := checkHereWit_deadDesub_of (st' := h382_st) rfl d383_ok
private def h395_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d396_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d396_tl_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 10 d396_tl = true := rfl
private def d397 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 9) d397 = true := rfl
private def d396_l9 : List DesubTree := d397 :: d396_tl
private theorem d396_l9_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 9 d396_l9 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d398 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 8) d398 = true := rfl
private def d396_l8 : List DesubTree := d398 :: d396_l9
private theorem d396_l8_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 8 d396_l8 = true := checkDesubChildren_cons_of d398_ok d396_l9_ok
private def d399 : DesubTree := (DL 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 7) d399 = true := rfl
private def d396_l7 : List DesubTree := d399 :: d396_l8
private theorem d396_l7_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 7 d396_l7 = true := checkDesubChildren_cons_of d399_ok d396_l8_ok
private def d400 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d400_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 6) d400 = true := rfl
private def d396_l6 : List DesubTree := d400 :: d396_l7
private theorem d396_l6_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 6 d396_l6 = true := checkDesubChildren_cons_of d400_ok d396_l7_ok
private def d401 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d401_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 5) d401 = true := rfl
private def d396_l5 : List DesubTree := d401 :: d396_l6
private theorem d396_l5_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 5 d396_l5 = true := checkDesubChildren_cons_of d401_ok d396_l6_ok
private def d402 : DesubTree := (DL 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 4) d402 = true := rfl
private def d396_l4 : List DesubTree := d402 :: d396_l5
private theorem d396_l4_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 4 d396_l4 = true := checkDesubChildren_cons_of d402_ok d396_l5_ok
private def d403 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d403_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 3) d403 = true := rfl
private def d396_l3 : List DesubTree := d403 :: d396_l4
private theorem d396_l3_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 3 d396_l3 = true := checkDesubChildren_cons_of d403_ok d396_l4_ok
private def d404 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d404_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 2) d404 = true := rfl
private def d396_l2 : List DesubTree := d404 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 2 d396_l2 = true := checkDesubChildren_cons_of d404_ok d396_l3_ok
private def d405 : DesubTree := (DL 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 1) d405 = true := rfl
private def d396_l1 : List DesubTree := d405 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 1 d396_l1 = true := checkDesubChildren_cons_of d405_ok d396_l2_ok
private def d406 : DesubTree := (DL 0)
private theorem d406_ok : checkDesubTree certSigmaS1Tbl h395_st (A0.setS 0 0) d406 = true := rfl
private def d396_l0 : List DesubTree := d406 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS1Tbl h395_st A0 0 T 0 d396_l0 = true := checkDesubChildren_cons_of d406_ok d396_l1_ok
private def d396 : DesubTree := BS 0 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h395_st A0 d396 = true := checkDesubTree_branchS_of rfl d396_l0_ok
private def h395 : HereWit := HD d396
private theorem h395_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,F,T,T,F] h395 = true := checkHereWit_deadDesub_of (st' := h395_st) rfl d396_ok
private def t407 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,T,F,F] t407 = true := rfl
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,T,F,T] t408 = true := rfl
private def t394 : ShortTree := SN (some h395) t407 t408
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,T,F] t394 = true := checkShortTree_node_of h395_ok t407_ok t408_ok
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,T,T] t409 = true := rfl
private def t381 : ShortTree := SN (some h382) t394 t409
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T,T] t381 = true := checkShortTree_node_of h382_ok t394_ok t409_ok
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def h411_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d412_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d412_tl_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 10 d412_tl = true := rfl
private def d413 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d413_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 9) d413 = true := rfl
private def d412_l9 : List DesubTree := d413 :: d412_tl
private theorem d412_l9_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 9 d412_l9 = true := checkDesubChildren_cons_of d413_ok d412_tl_ok
private def d414 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d414_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 8) d414 = true := rfl
private def d412_l8 : List DesubTree := d414 :: d412_l9
private theorem d412_l8_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 8 d412_l8 = true := checkDesubChildren_cons_of d414_ok d412_l9_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 7) d415 = true := rfl
private def d412_l7 : List DesubTree := d415 :: d412_l8
private theorem d412_l7_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 7 d412_l7 = true := checkDesubChildren_cons_of d415_ok d412_l8_ok
private def d416 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 6) d416 = true := rfl
private def d412_l6 : List DesubTree := d416 :: d412_l7
private theorem d412_l6_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 6 d412_l6 = true := checkDesubChildren_cons_of d416_ok d412_l7_ok
private def d417 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 5) d417 = true := rfl
private def d412_l5 : List DesubTree := d417 :: d412_l6
private theorem d412_l5_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 5 d412_l5 = true := checkDesubChildren_cons_of d417_ok d412_l6_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 4) d418 = true := rfl
private def d412_l4 : List DesubTree := d418 :: d412_l5
private theorem d412_l4_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 4 d412_l4 = true := checkDesubChildren_cons_of d418_ok d412_l5_ok
private def d419 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 3) d419 = true := rfl
private def d412_l3 : List DesubTree := d419 :: d412_l4
private theorem d412_l3_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 3 d412_l3 = true := checkDesubChildren_cons_of d419_ok d412_l4_ok
private def d420 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 2) d420 = true := rfl
private def d412_l2 : List DesubTree := d420 :: d412_l3
private theorem d412_l2_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 2 d412_l2 = true := checkDesubChildren_cons_of d420_ok d412_l3_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 1) d421 = true := rfl
private def d412_l1 : List DesubTree := d421 :: d412_l2
private theorem d412_l1_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 1 d412_l1 = true := checkDesubChildren_cons_of d421_ok d412_l2_ok
private def d422 : DesubTree := (DL 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl h411_st (A0.setS 0 0) d422 = true := rfl
private def d412_l0 : List DesubTree := d422 :: d412_l1
private theorem d412_l0_ok : checkDesubChildren certSigmaS1Tbl h411_st A0 0 T 0 d412_l0 = true := checkDesubChildren_cons_of d422_ok d412_l1_ok
private def d412 : DesubTree := BS 0 d412_l0
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h411_st A0 d412 = true := checkDesubTree_branchS_of rfl d412_l0_ok
private def h411 : HereWit := HD d412
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,T] h411 = true := checkHereWit_deadDesub_of (st' := h411_st) rfl d412_ok
private def h424_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d425_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d425_tl_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 10 d425_tl = true := rfl
private def d426 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d426_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 9) d426 = true := rfl
private def d425_l9 : List DesubTree := d426 :: d425_tl
private theorem d425_l9_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 9 d425_l9 = true := checkDesubChildren_cons_of d426_ok d425_tl_ok
private def d427 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d427_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 8) d427 = true := rfl
private def d425_l8 : List DesubTree := d427 :: d425_l9
private theorem d425_l8_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 8 d425_l8 = true := checkDesubChildren_cons_of d427_ok d425_l9_ok
private def d428 : DesubTree := (DL 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 7) d428 = true := rfl
private def d425_l7 : List DesubTree := d428 :: d425_l8
private theorem d425_l7_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 7 d425_l7 = true := checkDesubChildren_cons_of d428_ok d425_l8_ok
private def d429 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 6) d429 = true := rfl
private def d425_l6 : List DesubTree := d429 :: d425_l7
private theorem d425_l6_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 6 d425_l6 = true := checkDesubChildren_cons_of d429_ok d425_l7_ok
private def d430 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 5) d430 = true := rfl
private def d425_l5 : List DesubTree := d430 :: d425_l6
private theorem d425_l5_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 5 d425_l5 = true := checkDesubChildren_cons_of d430_ok d425_l6_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 4) d431 = true := rfl
private def d425_l4 : List DesubTree := d431 :: d425_l5
private theorem d425_l4_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 4 d425_l4 = true := checkDesubChildren_cons_of d431_ok d425_l5_ok
private def d432 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 3) d432 = true := rfl
private def d425_l3 : List DesubTree := d432 :: d425_l4
private theorem d425_l3_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 3 d425_l3 = true := checkDesubChildren_cons_of d432_ok d425_l4_ok
private def d433 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 2) d433 = true := rfl
private def d425_l2 : List DesubTree := d433 :: d425_l3
private theorem d425_l2_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 2 d425_l2 = true := checkDesubChildren_cons_of d433_ok d425_l3_ok
private def d434 : DesubTree := (DL 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 1) d434 = true := rfl
private def d425_l1 : List DesubTree := d434 :: d425_l2
private theorem d425_l1_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 1 d425_l1 = true := checkDesubChildren_cons_of d434_ok d425_l2_ok
private def d435 : DesubTree := (DL 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setS 0 0) d435 = true := rfl
private def d425_l0 : List DesubTree := d435 :: d425_l1
private theorem d425_l0_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 T 0 d425_l0 = true := checkDesubChildren_cons_of d435_ok d425_l1_ok
private def d425 : DesubTree := BS 0 d425_l0
private theorem d425_ok : checkDesubTree certSigmaS1Tbl h424_st A0 d425 = true := checkDesubTree_branchS_of rfl d425_l0_ok
private def h424 : HereWit := HD d425
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,T,F] h424 = true := checkHereWit_deadDesub_of (st' := h424_st) rfl d425_ok
private def h437 : HereWit := (DF 2)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,T,F,F] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,F] t438 = true := rfl
private def h440_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d441_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d441_tl_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 10 d441_tl = true := rfl
private def d442 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d442_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 9) d442 = true := rfl
private def d441_l9 : List DesubTree := d442 :: d441_tl
private theorem d441_l9_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 9 d441_l9 = true := checkDesubChildren_cons_of d442_ok d441_tl_ok
private def d443 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d443_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 8) d443 = true := rfl
private def d441_l8 : List DesubTree := d443 :: d441_l9
private theorem d441_l8_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 8 d441_l8 = true := checkDesubChildren_cons_of d443_ok d441_l9_ok
private def d444 : DesubTree := (DL 0)
private theorem d444_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 7) d444 = true := rfl
private def d441_l7 : List DesubTree := d444 :: d441_l8
private theorem d441_l7_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 7 d441_l7 = true := checkDesubChildren_cons_of d444_ok d441_l8_ok
private def d445 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d445_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 6) d445 = true := rfl
private def d441_l6 : List DesubTree := d445 :: d441_l7
private theorem d441_l6_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 6 d441_l6 = true := checkDesubChildren_cons_of d445_ok d441_l7_ok
private def d446 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 5) d446 = true := rfl
private def d441_l5 : List DesubTree := d446 :: d441_l6
private theorem d441_l5_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 5 d441_l5 = true := checkDesubChildren_cons_of d446_ok d441_l6_ok
private def d447 : DesubTree := (DL 0)
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 4) d447 = true := rfl
private def d441_l4 : List DesubTree := d447 :: d441_l5
private theorem d441_l4_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 4 d441_l4 = true := checkDesubChildren_cons_of d447_ok d441_l5_ok
private def d448 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 3) d448 = true := rfl
private def d441_l3 : List DesubTree := d448 :: d441_l4
private theorem d441_l3_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 3 d441_l3 = true := checkDesubChildren_cons_of d448_ok d441_l4_ok
private def d449 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 2) d449 = true := rfl
private def d441_l2 : List DesubTree := d449 :: d441_l3
private theorem d441_l2_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 2 d441_l2 = true := checkDesubChildren_cons_of d449_ok d441_l3_ok
private def d450 : DesubTree := (DL 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 1) d450 = true := rfl
private def d441_l1 : List DesubTree := d450 :: d441_l2
private theorem d441_l1_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 1 d441_l1 = true := checkDesubChildren_cons_of d450_ok d441_l2_ok
private def d451 : DesubTree := (DL 0)
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h440_st (A0.setS 0 0) d451 = true := rfl
private def d441_l0 : List DesubTree := d451 :: d441_l1
private theorem d441_l0_ok : checkDesubChildren certSigmaS1Tbl h440_st A0 0 T 0 d441_l0 = true := checkDesubChildren_cons_of d451_ok d441_l1_ok
private def d441 : DesubTree := BS 0 d441_l0
private theorem d441_ok : checkDesubTree certSigmaS1Tbl h440_st A0 d441 = true := checkDesubTree_branchS_of rfl d441_l0_ok
private def h440 : HereWit := HD d441
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,T,F,F,T] h440 = true := checkHereWit_deadDesub_of (st' := h440_st) rfl d441_ok
private def h453_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d454_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d454_tl_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 10 d454_tl = true := rfl
private def d455 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 9) d455 = true := rfl
private def d454_l9 : List DesubTree := d455 :: d454_tl
private theorem d454_l9_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 9 d454_l9 = true := checkDesubChildren_cons_of d455_ok d454_tl_ok
private def d456 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 8) d456 = true := rfl
private def d454_l8 : List DesubTree := d456 :: d454_l9
private theorem d454_l8_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 8 d454_l8 = true := checkDesubChildren_cons_of d456_ok d454_l9_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 7) d457 = true := rfl
private def d454_l7 : List DesubTree := d457 :: d454_l8
private theorem d454_l7_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 7 d454_l7 = true := checkDesubChildren_cons_of d457_ok d454_l8_ok
private def d458 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 6) d458 = true := rfl
private def d454_l6 : List DesubTree := d458 :: d454_l7
private theorem d454_l6_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 6 d454_l6 = true := checkDesubChildren_cons_of d458_ok d454_l7_ok
private def d459 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 5) d459 = true := rfl
private def d454_l5 : List DesubTree := d459 :: d454_l6
private theorem d454_l5_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 5 d454_l5 = true := checkDesubChildren_cons_of d459_ok d454_l6_ok
private def d460 : DesubTree := (DL 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 4) d460 = true := rfl
private def d454_l4 : List DesubTree := d460 :: d454_l5
private theorem d454_l4_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 4 d454_l4 = true := checkDesubChildren_cons_of d460_ok d454_l5_ok
private def d461 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 3) d461 = true := rfl
private def d454_l3 : List DesubTree := d461 :: d454_l4
private theorem d454_l3_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 3 d454_l3 = true := checkDesubChildren_cons_of d461_ok d454_l4_ok
private def d462 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 2) d462 = true := rfl
private def d454_l2 : List DesubTree := d462 :: d454_l3
private theorem d454_l2_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 2 d454_l2 = true := checkDesubChildren_cons_of d462_ok d454_l3_ok
private def d463 : DesubTree := (DL 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 1) d463 = true := rfl
private def d454_l1 : List DesubTree := d463 :: d454_l2
private theorem d454_l1_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 1 d454_l1 = true := checkDesubChildren_cons_of d463_ok d454_l2_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h453_st (A0.setS 0 0) d464 = true := rfl
private def d454_l0 : List DesubTree := d464 :: d454_l1
private theorem d454_l0_ok : checkDesubChildren certSigmaS1Tbl h453_st A0 0 T 0 d454_l0 = true := checkDesubChildren_cons_of d464_ok d454_l1_ok
private def d454 : DesubTree := BS 0 d454_l0
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h453_st A0 d454 = true := checkDesubTree_branchS_of rfl d454_l0_ok
private def h453 : HereWit := HD d454
private theorem h453_ok : checkHereWit certSigmaS1Tbl st_1974 3 [F,T,T,F,F,T,T,F,F,T,F] h453 = true := checkHereWit_deadDesub_of (st' := h453_st) rfl d454_ok
private def t465 : ShortTree := (SL (DF 2))
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,T,F,F] t465 = true := rfl
private def t466 : ShortTree := PF
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,T,F,T] t466 = true := rfl
private def t452 : ShortTree := SN (some h453) t465 t466
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,T,F] t452 = true := checkShortTree_node_of h453_ok t465_ok t466_ok
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,T,T] t467 = true := rfl
private def t439 : ShortTree := SN (some h440) t452 t467
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F,T] t439 = true := checkShortTree_node_of h440_ok t452_ok t467_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F,T] t468 = true := rfl
private def t423 : ShortTree := SN (some h424) t436 t468
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,F] t423 = true := checkShortTree_node_of h424_ok t436_ok t468_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T,T] t469 = true := rfl
private def t410 : ShortTree := SN (some h411) t423 t469
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T,T] t410 = true := checkShortTree_node_of h411_ok t423_ok t469_ok
private def t362 : ShortTree := SN (some h363) t375 t410
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F,T] t362 = true := checkShortTree_node_of h363_ok t375_ok t410_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t470 : ShortTree := PF
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F,T] t470 = true := rfl
private def t346 : ShortTree := SN (some h347) t359 t470
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,F] t346 = true := checkShortTree_node_of h347_ok t359_ok t470_ok
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T,T] t471 = true := rfl
private def t333 : ShortTree := SN (some h334) t346 t471
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T,T] t333 = true := checkShortTree_node_of h334_ok t346_ok t471_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t1 : ShortTree := SN (some h2) t3 t330
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t330_ok
private def h473_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F]] [F] [])] 7)
private def d474_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d474_tl_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 10 d474_tl = true := rfl
private def d475 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 9) d475 = true := rfl
private def d474_l9 : List DesubTree := d475 :: d474_tl
private theorem d474_l9_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 9 d474_l9 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 8) d476 = true := rfl
private def d474_l8 : List DesubTree := d476 :: d474_l9
private theorem d474_l8_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 8 d474_l8 = true := checkDesubChildren_cons_of d476_ok d474_l9_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 7) d477 = true := rfl
private def d474_l7 : List DesubTree := d477 :: d474_l8
private theorem d474_l7_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 7 d474_l7 = true := checkDesubChildren_cons_of d477_ok d474_l8_ok
private def d478 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 6) d478 = true := rfl
private def d474_l6 : List DesubTree := d478 :: d474_l7
private theorem d474_l6_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 6 d474_l6 = true := checkDesubChildren_cons_of d478_ok d474_l7_ok
private def d479 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 5) d479 = true := rfl
private def d474_l5 : List DesubTree := d479 :: d474_l6
private theorem d474_l5_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 5 d474_l5 = true := checkDesubChildren_cons_of d479_ok d474_l6_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 4) d480 = true := rfl
private def d474_l4 : List DesubTree := d480 :: d474_l5
private theorem d474_l4_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 4 d474_l4 = true := checkDesubChildren_cons_of d480_ok d474_l5_ok
private def d481 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 3) d481 = true := rfl
private def d474_l3 : List DesubTree := d481 :: d474_l4
private theorem d474_l3_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 3 d474_l3 = true := checkDesubChildren_cons_of d481_ok d474_l4_ok
private def d482 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 2) d482 = true := rfl
private def d474_l2 : List DesubTree := d482 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 2 d474_l2 = true := checkDesubChildren_cons_of d482_ok d474_l3_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 1) d483 = true := rfl
private def d474_l1 : List DesubTree := d483 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 1 d474_l1 = true := checkDesubChildren_cons_of d483_ok d474_l2_ok
private def d484 : DesubTree := (DL 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setS 0 0) d484 = true := rfl
private def d474_l0 : List DesubTree := d484 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 T 0 d474_l0 = true := checkDesubChildren_cons_of d484_ok d474_l1_ok
private def d474 : DesubTree := BS 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h473_st A0 d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private def h473 : HereWit := HD d474
private theorem h473_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T] h473 = true := checkHereWit_deadDesub_of (st' := h473_st) rfl d474_ok
private def h486_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F]] [F] [])] 7)
private def d487_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 10 d487_tl = true := rfl
private def d488 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 9) d488 = true := rfl
private def d487_l9 : List DesubTree := d488 :: d487_tl
private theorem d487_l9_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 9 d487_l9 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 8) d489 = true := rfl
private def d487_l8 : List DesubTree := d489 :: d487_l9
private theorem d487_l8_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 8 d487_l8 = true := checkDesubChildren_cons_of d489_ok d487_l9_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 7) d490 = true := rfl
private def d487_l7 : List DesubTree := d490 :: d487_l8
private theorem d487_l7_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 7 d487_l7 = true := checkDesubChildren_cons_of d490_ok d487_l8_ok
private def d491 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 6) d491 = true := rfl
private def d487_l6 : List DesubTree := d491 :: d487_l7
private theorem d487_l6_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 6 d487_l6 = true := checkDesubChildren_cons_of d491_ok d487_l7_ok
private def d492 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 5) d492 = true := rfl
private def d487_l5 : List DesubTree := d492 :: d487_l6
private theorem d487_l5_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 5 d487_l5 = true := checkDesubChildren_cons_of d492_ok d487_l6_ok
private def d493 : DesubTree := (DL 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 4) d493 = true := rfl
private def d487_l4 : List DesubTree := d493 :: d487_l5
private theorem d487_l4_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 4 d487_l4 = true := checkDesubChildren_cons_of d493_ok d487_l5_ok
private def d494 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 3) d494 = true := rfl
private def d487_l3 : List DesubTree := d494 :: d487_l4
private theorem d487_l3_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 3 d487_l3 = true := checkDesubChildren_cons_of d494_ok d487_l4_ok
private def d495 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 2) d495 = true := rfl
private def d487_l2 : List DesubTree := d495 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 2 d487_l2 = true := checkDesubChildren_cons_of d495_ok d487_l3_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 1) d496 = true := rfl
private def d487_l1 : List DesubTree := d496 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 1 d487_l1 = true := checkDesubChildren_cons_of d496_ok d487_l2_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h486_st (A0.setS 0 0) d497 = true := rfl
private def d487_l0 : List DesubTree := d497 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl h486_st A0 0 T 0 d487_l0 = true := checkDesubChildren_cons_of d497_ok d487_l1_ok
private def d487 : DesubTree := BS 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h486_st A0 d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def h486 : HereWit := HD d487
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F] h486 = true := checkHereWit_deadDesub_of (st' := h486_st) rfl d487_ok
private def h499 : HereWit := (DF 2)
private theorem h499_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F] h499 = true := rfl
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,F] t500 = true := rfl
private def h502_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F]] [F] [])] 7)
private def d503_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d503_tl_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 10 d503_tl = true := rfl
private def d504 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 9) d504 = true := rfl
private def d503_l9 : List DesubTree := d504 :: d503_tl
private theorem d503_l9_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 9 d503_l9 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 8) d505 = true := rfl
private def d503_l8 : List DesubTree := d505 :: d503_l9
private theorem d503_l8_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 8 d503_l8 = true := checkDesubChildren_cons_of d505_ok d503_l9_ok
private def d506 : DesubTree := (DL 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 7) d506 = true := rfl
private def d503_l7 : List DesubTree := d506 :: d503_l8
private theorem d503_l7_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 7 d503_l7 = true := checkDesubChildren_cons_of d506_ok d503_l8_ok
private def d507 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 6) d507 = true := rfl
private def d503_l6 : List DesubTree := d507 :: d503_l7
private theorem d503_l6_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 6 d503_l6 = true := checkDesubChildren_cons_of d507_ok d503_l7_ok
private def d508 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 5) d508 = true := rfl
private def d503_l5 : List DesubTree := d508 :: d503_l6
private theorem d503_l5_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 5 d503_l5 = true := checkDesubChildren_cons_of d508_ok d503_l6_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 4) d509 = true := rfl
private def d503_l4 : List DesubTree := d509 :: d503_l5
private theorem d503_l4_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 4 d503_l4 = true := checkDesubChildren_cons_of d509_ok d503_l5_ok
private def d510 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 3) d510 = true := rfl
private def d503_l3 : List DesubTree := d510 :: d503_l4
private theorem d503_l3_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 3 d503_l3 = true := checkDesubChildren_cons_of d510_ok d503_l4_ok
private def d511 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 2) d511 = true := rfl
private def d503_l2 : List DesubTree := d511 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 2 d503_l2 = true := checkDesubChildren_cons_of d511_ok d503_l3_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 1) d512 = true := rfl
private def d503_l1 : List DesubTree := d512 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 1 d503_l1 = true := checkDesubChildren_cons_of d512_ok d503_l2_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl h502_st (A0.setS 0 0) d513 = true := rfl
private def d503_l0 : List DesubTree := d513 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS1Tbl h502_st A0 0 T 0 d503_l0 = true := checkDesubChildren_cons_of d513_ok d503_l1_ok
private def d503 : DesubTree := BS 0 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h502_st A0 d503 = true := checkDesubTree_branchS_of rfl d503_l0_ok
private def h502 : HereWit := HD d503
private theorem h502_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T] h502 = true := checkHereWit_deadDesub_of (st' := h502_st) rfl d503_ok
private def h515_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 7)
private def d516_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d516_tl_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 10 d516_tl = true := rfl
private def d517 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 9) d517 = true := rfl
private def d516_l9 : List DesubTree := d517 :: d516_tl
private theorem d516_l9_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 9 d516_l9 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 8) d518 = true := rfl
private def d516_l8 : List DesubTree := d518 :: d516_l9
private theorem d516_l8_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 8 d516_l8 = true := checkDesubChildren_cons_of d518_ok d516_l9_ok
private def d519 : DesubTree := (DL 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 7) d519 = true := rfl
private def d516_l7 : List DesubTree := d519 :: d516_l8
private theorem d516_l7_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 7 d516_l7 = true := checkDesubChildren_cons_of d519_ok d516_l8_ok
private def d520 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 6) d520 = true := rfl
private def d516_l6 : List DesubTree := d520 :: d516_l7
private theorem d516_l6_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 6 d516_l6 = true := checkDesubChildren_cons_of d520_ok d516_l7_ok
private def d521 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 5) d521 = true := rfl
private def d516_l5 : List DesubTree := d521 :: d516_l6
private theorem d516_l5_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 5 d516_l5 = true := checkDesubChildren_cons_of d521_ok d516_l6_ok
private def d522 : DesubTree := (DL 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 4) d522 = true := rfl
private def d516_l4 : List DesubTree := d522 :: d516_l5
private theorem d516_l4_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 4 d516_l4 = true := checkDesubChildren_cons_of d522_ok d516_l5_ok
private def d523 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 3) d523 = true := rfl
private def d516_l3 : List DesubTree := d523 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 3 d516_l3 = true := checkDesubChildren_cons_of d523_ok d516_l4_ok
private def d524 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 2) d524 = true := rfl
private def d516_l2 : List DesubTree := d524 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 2 d516_l2 = true := checkDesubChildren_cons_of d524_ok d516_l3_ok
private def d525 : DesubTree := (DL 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 1) d525 = true := rfl
private def d516_l1 : List DesubTree := d525 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 1 d516_l1 = true := checkDesubChildren_cons_of d525_ok d516_l2_ok
private def d526 : DesubTree := (DL 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h515_st (A0.setS 0 0) d526 = true := rfl
private def d516_l0 : List DesubTree := d526 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS1Tbl h515_st A0 0 T 0 d516_l0 = true := checkDesubChildren_cons_of d526_ok d516_l1_ok
private def d516 : DesubTree := BS 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h515_st A0 d516 = true := checkDesubTree_branchS_of rfl d516_l0_ok
private def h515 : HereWit := HD d516
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F] h515 = true := checkHereWit_deadDesub_of (st' := h515_st) rfl d516_ok
private def h528 : HereWit := (DF 2)
private theorem h528_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F] h528 = true := rfl
private def t529 : ShortTree := PF
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,F] t529 = true := rfl
private def h531_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d532_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d532_tl_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 10 d532_tl = true := rfl
private def d533 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d533_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 9) d533 = true := rfl
private def d532_l9 : List DesubTree := d533 :: d532_tl
private theorem d532_l9_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 9 d532_l9 = true := checkDesubChildren_cons_of d533_ok d532_tl_ok
private def d534 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d534_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 8) d534 = true := rfl
private def d532_l8 : List DesubTree := d534 :: d532_l9
private theorem d532_l8_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 8 d532_l8 = true := checkDesubChildren_cons_of d534_ok d532_l9_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 7) d535 = true := rfl
private def d532_l7 : List DesubTree := d535 :: d532_l8
private theorem d532_l7_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 7 d532_l7 = true := checkDesubChildren_cons_of d535_ok d532_l8_ok
private def d536 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 6) d536 = true := rfl
private def d532_l6 : List DesubTree := d536 :: d532_l7
private theorem d532_l6_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 6 d532_l6 = true := checkDesubChildren_cons_of d536_ok d532_l7_ok
private def d537 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 5) d537 = true := rfl
private def d532_l5 : List DesubTree := d537 :: d532_l6
private theorem d532_l5_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 5 d532_l5 = true := checkDesubChildren_cons_of d537_ok d532_l6_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 4) d538 = true := rfl
private def d532_l4 : List DesubTree := d538 :: d532_l5
private theorem d532_l4_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 4 d532_l4 = true := checkDesubChildren_cons_of d538_ok d532_l5_ok
private def d539 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 3) d539 = true := rfl
private def d532_l3 : List DesubTree := d539 :: d532_l4
private theorem d532_l3_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 3 d532_l3 = true := checkDesubChildren_cons_of d539_ok d532_l4_ok
private def d540 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 2) d540 = true := rfl
private def d532_l2 : List DesubTree := d540 :: d532_l3
private theorem d532_l2_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 2 d532_l2 = true := checkDesubChildren_cons_of d540_ok d532_l3_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 1) d541 = true := rfl
private def d532_l1 : List DesubTree := d541 :: d532_l2
private theorem d532_l1_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 1 d532_l1 = true := checkDesubChildren_cons_of d541_ok d532_l2_ok
private def d542 : DesubTree := (DL 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h531_st (A0.setS 0 0) d542 = true := rfl
private def d532_l0 : List DesubTree := d542 :: d532_l1
private theorem d532_l0_ok : checkDesubChildren certSigmaS1Tbl h531_st A0 0 T 0 d532_l0 = true := checkDesubChildren_cons_of d542_ok d532_l1_ok
private def d532 : DesubTree := BS 0 d532_l0
private theorem d532_ok : checkDesubTree certSigmaS1Tbl h531_st A0 d532 = true := checkDesubTree_branchS_of rfl d532_l0_ok
private def h531 : HereWit := HD d532
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T] h531 = true := checkHereWit_deadDesub_of (st' := h531_st) rfl d532_ok
private def h544 : HereWit := (DF 2)
private theorem h544_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,F] h544 = true := rfl
private def t545 : ShortTree := PF
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,F] t545 = true := rfl
private def h547 : HereWit := (DF 2)
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,F,T] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,F] t548 = true := rfl
private def h550_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d551_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d551_tl_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 10 d551_tl = true := rfl
private def d552 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d552_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 9) d552 = true := rfl
private def d551_l9 : List DesubTree := d552 :: d551_tl
private theorem d551_l9_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 9 d551_l9 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d553_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 8) d553 = true := rfl
private def d551_l8 : List DesubTree := d553 :: d551_l9
private theorem d551_l8_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 8 d551_l8 = true := checkDesubChildren_cons_of d553_ok d551_l9_ok
private def d554 : DesubTree := (DL 0)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 7) d554 = true := rfl
private def d551_l7 : List DesubTree := d554 :: d551_l8
private theorem d551_l7_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 7 d551_l7 = true := checkDesubChildren_cons_of d554_ok d551_l8_ok
private def d555 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 6) d555 = true := rfl
private def d551_l6 : List DesubTree := d555 :: d551_l7
private theorem d551_l6_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 6 d551_l6 = true := checkDesubChildren_cons_of d555_ok d551_l7_ok
private def d556 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 5) d556 = true := rfl
private def d551_l5 : List DesubTree := d556 :: d551_l6
private theorem d551_l5_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 5 d551_l5 = true := checkDesubChildren_cons_of d556_ok d551_l6_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 4) d557 = true := rfl
private def d551_l4 : List DesubTree := d557 :: d551_l5
private theorem d551_l4_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 4 d551_l4 = true := checkDesubChildren_cons_of d557_ok d551_l5_ok
private def d558 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 3) d558 = true := rfl
private def d551_l3 : List DesubTree := d558 :: d551_l4
private theorem d551_l3_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 3 d551_l3 = true := checkDesubChildren_cons_of d558_ok d551_l4_ok
private def d559 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 2) d559 = true := rfl
private def d551_l2 : List DesubTree := d559 :: d551_l3
private theorem d551_l2_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 2 d551_l2 = true := checkDesubChildren_cons_of d559_ok d551_l3_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 1) d560 = true := rfl
private def d551_l1 : List DesubTree := d560 :: d551_l2
private theorem d551_l1_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 1 d551_l1 = true := checkDesubChildren_cons_of d560_ok d551_l2_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h550_st (A0.setS 0 0) d561 = true := rfl
private def d551_l0 : List DesubTree := d561 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS1Tbl h550_st A0 0 T 0 d551_l0 = true := checkDesubChildren_cons_of d561_ok d551_l1_ok
private def d551 : DesubTree := BS 0 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS1Tbl h550_st A0 d551 = true := checkDesubTree_branchS_of rfl d551_l0_ok
private def h550 : HereWit := HD d551
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,F,T,T] h550 = true := checkHereWit_deadDesub_of (st' := h550_st) rfl d551_ok
private def h563_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d564_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d564_tl_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 10 d564_tl = true := rfl
private def d565 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 9) d565 = true := rfl
private def d564_l9 : List DesubTree := d565 :: d564_tl
private theorem d564_l9_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 9 d564_l9 = true := checkDesubChildren_cons_of d565_ok d564_tl_ok
private def d566 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 8) d566 = true := rfl
private def d564_l8 : List DesubTree := d566 :: d564_l9
private theorem d564_l8_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 8 d564_l8 = true := checkDesubChildren_cons_of d566_ok d564_l9_ok
private def d567 : DesubTree := (DL 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 7) d567 = true := rfl
private def d564_l7 : List DesubTree := d567 :: d564_l8
private theorem d564_l7_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 7 d564_l7 = true := checkDesubChildren_cons_of d567_ok d564_l8_ok
private def d568 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 6) d568 = true := rfl
private def d564_l6 : List DesubTree := d568 :: d564_l7
private theorem d564_l6_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 6 d564_l6 = true := checkDesubChildren_cons_of d568_ok d564_l7_ok
private def d569 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 5) d569 = true := rfl
private def d564_l5 : List DesubTree := d569 :: d564_l6
private theorem d564_l5_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 5 d564_l5 = true := checkDesubChildren_cons_of d569_ok d564_l6_ok
private def d570 : DesubTree := (DL 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 4) d570 = true := rfl
private def d564_l4 : List DesubTree := d570 :: d564_l5
private theorem d564_l4_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 4 d564_l4 = true := checkDesubChildren_cons_of d570_ok d564_l5_ok
private def d571 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 3) d571 = true := rfl
private def d564_l3 : List DesubTree := d571 :: d564_l4
private theorem d564_l3_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 3 d564_l3 = true := checkDesubChildren_cons_of d571_ok d564_l4_ok
private def d572 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 2) d572 = true := rfl
private def d564_l2 : List DesubTree := d572 :: d564_l3
private theorem d564_l2_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 2 d564_l2 = true := checkDesubChildren_cons_of d572_ok d564_l3_ok
private def d573 : DesubTree := (DL 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 1) d573 = true := rfl
private def d564_l1 : List DesubTree := d573 :: d564_l2
private theorem d564_l1_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 1 d564_l1 = true := checkDesubChildren_cons_of d573_ok d564_l2_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h563_st (A0.setS 0 0) d574 = true := rfl
private def d564_l0 : List DesubTree := d574 :: d564_l1
private theorem d564_l0_ok : checkDesubChildren certSigmaS1Tbl h563_st A0 0 T 0 d564_l0 = true := checkDesubChildren_cons_of d574_ok d564_l1_ok
private def d564 : DesubTree := BS 0 d564_l0
private theorem d564_ok : checkDesubTree certSigmaS1Tbl h563_st A0 d564 = true := checkDesubTree_branchS_of rfl d564_l0_ok
private def h563 : HereWit := HD d564
private theorem h563_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,F,T,T,F] h563 = true := checkHereWit_deadDesub_of (st' := h563_st) rfl d564_ok
private def t575 : ShortTree := (SL (DF 2))
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,T,F,F] t575 = true := rfl
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,T,F,T] t576 = true := rfl
private def t562 : ShortTree := SN (some h563) t575 t576
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,T,F] t562 = true := checkShortTree_node_of h563_ok t575_ok t576_ok
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,T,T] t577 = true := rfl
private def t549 : ShortTree := SN (some h550) t562 t577
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T,T] t549 = true := checkShortTree_node_of h550_ok t562_ok t577_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F,T] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,F] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def h579_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d580_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d580_tl_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 10 d580_tl = true := rfl
private def d581 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 9) d581 = true := rfl
private def d580_l9 : List DesubTree := d581 :: d580_tl
private theorem d580_l9_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 9 d580_l9 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d582 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 8) d582 = true := rfl
private def d580_l8 : List DesubTree := d582 :: d580_l9
private theorem d580_l8_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 8 d580_l8 = true := checkDesubChildren_cons_of d582_ok d580_l9_ok
private def d583 : DesubTree := (DL 0)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 7) d583 = true := rfl
private def d580_l7 : List DesubTree := d583 :: d580_l8
private theorem d580_l7_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 7 d580_l7 = true := checkDesubChildren_cons_of d583_ok d580_l8_ok
private def d584 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 6) d584 = true := rfl
private def d580_l6 : List DesubTree := d584 :: d580_l7
private theorem d580_l6_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 6 d580_l6 = true := checkDesubChildren_cons_of d584_ok d580_l7_ok
private def d585 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 5) d585 = true := rfl
private def d580_l5 : List DesubTree := d585 :: d580_l6
private theorem d580_l5_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 5 d580_l5 = true := checkDesubChildren_cons_of d585_ok d580_l6_ok
private def d586 : DesubTree := (DL 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 4) d586 = true := rfl
private def d580_l4 : List DesubTree := d586 :: d580_l5
private theorem d580_l4_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 4 d580_l4 = true := checkDesubChildren_cons_of d586_ok d580_l5_ok
private def d587 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 3) d587 = true := rfl
private def d580_l3 : List DesubTree := d587 :: d580_l4
private theorem d580_l3_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 3 d580_l3 = true := checkDesubChildren_cons_of d587_ok d580_l4_ok
private def d588 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 2) d588 = true := rfl
private def d580_l2 : List DesubTree := d588 :: d580_l3
private theorem d580_l2_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 2 d580_l2 = true := checkDesubChildren_cons_of d588_ok d580_l3_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 1) d589 = true := rfl
private def d580_l1 : List DesubTree := d589 :: d580_l2
private theorem d580_l1_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 1 d580_l1 = true := checkDesubChildren_cons_of d589_ok d580_l2_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h579_st (A0.setS 0 0) d590 = true := rfl
private def d580_l0 : List DesubTree := d590 :: d580_l1
private theorem d580_l0_ok : checkDesubChildren certSigmaS1Tbl h579_st A0 0 T 0 d580_l0 = true := checkDesubChildren_cons_of d590_ok d580_l1_ok
private def d580 : DesubTree := BS 0 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h579_st A0 d580 = true := checkDesubTree_branchS_of rfl d580_l0_ok
private def h579 : HereWit := HD d580
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,T] h579 = true := checkHereWit_deadDesub_of (st' := h579_st) rfl d580_ok
private def h592_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d593_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d593_tl_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 10 d593_tl = true := rfl
private def d594 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 9) d594 = true := rfl
private def d593_l9 : List DesubTree := d594 :: d593_tl
private theorem d593_l9_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 9 d593_l9 = true := checkDesubChildren_cons_of d594_ok d593_tl_ok
private def d595 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 8) d595 = true := rfl
private def d593_l8 : List DesubTree := d595 :: d593_l9
private theorem d593_l8_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 8 d593_l8 = true := checkDesubChildren_cons_of d595_ok d593_l9_ok
private def d596 : DesubTree := (DL 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 7) d596 = true := rfl
private def d593_l7 : List DesubTree := d596 :: d593_l8
private theorem d593_l7_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 7 d593_l7 = true := checkDesubChildren_cons_of d596_ok d593_l8_ok
private def d597 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 6) d597 = true := rfl
private def d593_l6 : List DesubTree := d597 :: d593_l7
private theorem d593_l6_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 6 d593_l6 = true := checkDesubChildren_cons_of d597_ok d593_l7_ok
private def d598 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 5) d598 = true := rfl
private def d593_l5 : List DesubTree := d598 :: d593_l6
private theorem d593_l5_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 5 d593_l5 = true := checkDesubChildren_cons_of d598_ok d593_l6_ok
private def d599 : DesubTree := (DL 0)
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 4) d599 = true := rfl
private def d593_l4 : List DesubTree := d599 :: d593_l5
private theorem d593_l4_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 4 d593_l4 = true := checkDesubChildren_cons_of d599_ok d593_l5_ok
private def d600 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 3) d600 = true := rfl
private def d593_l3 : List DesubTree := d600 :: d593_l4
private theorem d593_l3_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 3 d593_l3 = true := checkDesubChildren_cons_of d600_ok d593_l4_ok
private def d601 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 2) d601 = true := rfl
private def d593_l2 : List DesubTree := d601 :: d593_l3
private theorem d593_l2_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 2 d593_l2 = true := checkDesubChildren_cons_of d601_ok d593_l3_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 1) d602 = true := rfl
private def d593_l1 : List DesubTree := d602 :: d593_l2
private theorem d593_l1_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 1 d593_l1 = true := checkDesubChildren_cons_of d602_ok d593_l2_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl h592_st (A0.setS 0 0) d603 = true := rfl
private def d593_l0 : List DesubTree := d603 :: d593_l1
private theorem d593_l0_ok : checkDesubChildren certSigmaS1Tbl h592_st A0 0 T 0 d593_l0 = true := checkDesubChildren_cons_of d603_ok d593_l1_ok
private def d593 : DesubTree := BS 0 d593_l0
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h592_st A0 d593 = true := checkDesubTree_branchS_of rfl d593_l0_ok
private def h592 : HereWit := HD d593
private theorem h592_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,T,F] h592 = true := checkHereWit_deadDesub_of (st' := h592_st) rfl d593_ok
private def h605 : HereWit := (DF 2)
private theorem h605_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,T,F,F] h605 = true := rfl
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,F,F] t606 = true := rfl
private def h608_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d609_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d609_tl_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 10 d609_tl = true := rfl
private def d610 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 9) d610 = true := rfl
private def d609_l9 : List DesubTree := d610 :: d609_tl
private theorem d609_l9_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 9 d609_l9 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d611 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 8) d611 = true := rfl
private def d609_l8 : List DesubTree := d611 :: d609_l9
private theorem d609_l8_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 8 d609_l8 = true := checkDesubChildren_cons_of d611_ok d609_l9_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 7) d612 = true := rfl
private def d609_l7 : List DesubTree := d612 :: d609_l8
private theorem d609_l7_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 7 d609_l7 = true := checkDesubChildren_cons_of d612_ok d609_l8_ok
private def d613 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 6) d613 = true := rfl
private def d609_l6 : List DesubTree := d613 :: d609_l7
private theorem d609_l6_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 6 d609_l6 = true := checkDesubChildren_cons_of d613_ok d609_l7_ok
private def d614 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 5) d614 = true := rfl
private def d609_l5 : List DesubTree := d614 :: d609_l6
private theorem d609_l5_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 5 d609_l5 = true := checkDesubChildren_cons_of d614_ok d609_l6_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 4) d615 = true := rfl
private def d609_l4 : List DesubTree := d615 :: d609_l5
private theorem d609_l4_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 4 d609_l4 = true := checkDesubChildren_cons_of d615_ok d609_l5_ok
private def d616 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 3) d616 = true := rfl
private def d609_l3 : List DesubTree := d616 :: d609_l4
private theorem d609_l3_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 3 d609_l3 = true := checkDesubChildren_cons_of d616_ok d609_l4_ok
private def d617 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 2) d617 = true := rfl
private def d609_l2 : List DesubTree := d617 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 2 d609_l2 = true := checkDesubChildren_cons_of d617_ok d609_l3_ok
private def d618 : DesubTree := (DL 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 1) d618 = true := rfl
private def d609_l1 : List DesubTree := d618 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 1 d609_l1 = true := checkDesubChildren_cons_of d618_ok d609_l2_ok
private def d619 : DesubTree := (DL 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setS 0 0) d619 = true := rfl
private def d609_l0 : List DesubTree := d619 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 T 0 d609_l0 = true := checkDesubChildren_cons_of d619_ok d609_l1_ok
private def d609 : DesubTree := BS 0 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS1Tbl h608_st A0 d609 = true := checkDesubTree_branchS_of rfl d609_l0_ok
private def h608 : HereWit := HD d609
private theorem h608_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,T,F,F,T] h608 = true := checkHereWit_deadDesub_of (st' := h608_st) rfl d609_ok
private def h621_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d622_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d622_tl_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 10 d622_tl = true := rfl
private def d623 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 9) d623 = true := rfl
private def d622_l9 : List DesubTree := d623 :: d622_tl
private theorem d622_l9_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 9 d622_l9 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 8) d624 = true := rfl
private def d622_l8 : List DesubTree := d624 :: d622_l9
private theorem d622_l8_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 8 d622_l8 = true := checkDesubChildren_cons_of d624_ok d622_l9_ok
private def d625 : DesubTree := (DL 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 7) d625 = true := rfl
private def d622_l7 : List DesubTree := d625 :: d622_l8
private theorem d622_l7_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 7 d622_l7 = true := checkDesubChildren_cons_of d625_ok d622_l8_ok
private def d626 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 6) d626 = true := rfl
private def d622_l6 : List DesubTree := d626 :: d622_l7
private theorem d622_l6_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 6 d622_l6 = true := checkDesubChildren_cons_of d626_ok d622_l7_ok
private def d627 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d627_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 5) d627 = true := rfl
private def d622_l5 : List DesubTree := d627 :: d622_l6
private theorem d622_l5_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 5 d622_l5 = true := checkDesubChildren_cons_of d627_ok d622_l6_ok
private def d628 : DesubTree := (DL 0)
private theorem d628_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 4) d628 = true := rfl
private def d622_l4 : List DesubTree := d628 :: d622_l5
private theorem d622_l4_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 4 d622_l4 = true := checkDesubChildren_cons_of d628_ok d622_l5_ok
private def d629 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 3) d629 = true := rfl
private def d622_l3 : List DesubTree := d629 :: d622_l4
private theorem d622_l3_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 3 d622_l3 = true := checkDesubChildren_cons_of d629_ok d622_l4_ok
private def d630 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 2) d630 = true := rfl
private def d622_l2 : List DesubTree := d630 :: d622_l3
private theorem d622_l2_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 2 d622_l2 = true := checkDesubChildren_cons_of d630_ok d622_l3_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 1) d631 = true := rfl
private def d622_l1 : List DesubTree := d631 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 1 d622_l1 = true := checkDesubChildren_cons_of d631_ok d622_l2_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h621_st (A0.setS 0 0) d632 = true := rfl
private def d622_l0 : List DesubTree := d632 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS1Tbl h621_st A0 0 T 0 d622_l0 = true := checkDesubChildren_cons_of d632_ok d622_l1_ok
private def d622 : DesubTree := BS 0 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h621_st A0 d622 = true := checkDesubTree_branchS_of rfl d622_l0_ok
private def h621 : HereWit := HD d622
private theorem h621_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,F,T,T,F,F,T,F] h621 = true := checkHereWit_deadDesub_of (st' := h621_st) rfl d622_ok
private def t620 : ShortTree := SL h621
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t620 = true := checkShortTree_leaf_of rfl h621_ok
private def t633 : ShortTree := PF
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t633 = true := rfl
private def t607 : ShortTree := SN (some h608) t620 t633
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,F,T] t607 = true := checkShortTree_node_of h608_ok t620_ok t633_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F,T] t634 = true := rfl
private def t591 : ShortTree := SN (some h592) t604 t634
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,F] t591 = true := checkShortTree_node_of h592_ok t604_ok t634_ok
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T,T] t635 = true := rfl
private def t578 : ShortTree := SN (some h579) t591 t635
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T,T] t578 = true := checkShortTree_node_of h579_ok t591_ok t635_ok
private def t530 : ShortTree := SN (some h531) t543 t578
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F,T] t530 = true := checkShortTree_node_of h531_ok t543_ok t578_ok
private def t527 : ShortTree := SN (some h528) t529 t530
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,F] t527 = true := checkShortTree_node_of h528_ok t529_ok t530_ok
private def h637 : HereWit := (DF 2)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T] h637 = true := rfl
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,F] t638 = true := rfl
private def h640_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d641_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d641_tl_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 10 d641_tl = true := rfl
private def d642 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 9) d642 = true := rfl
private def d641_l9 : List DesubTree := d642 :: d641_tl
private theorem d641_l9_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 9 d641_l9 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d643 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 8) d643 = true := rfl
private def d641_l8 : List DesubTree := d643 :: d641_l9
private theorem d641_l8_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 8 d641_l8 = true := checkDesubChildren_cons_of d643_ok d641_l9_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 7) d644 = true := rfl
private def d641_l7 : List DesubTree := d644 :: d641_l8
private theorem d641_l7_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 7 d641_l7 = true := checkDesubChildren_cons_of d644_ok d641_l8_ok
private def d645 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 6) d645 = true := rfl
private def d641_l6 : List DesubTree := d645 :: d641_l7
private theorem d641_l6_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 6 d641_l6 = true := checkDesubChildren_cons_of d645_ok d641_l7_ok
private def d646 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d646_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 5) d646 = true := rfl
private def d641_l5 : List DesubTree := d646 :: d641_l6
private theorem d641_l5_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 5 d641_l5 = true := checkDesubChildren_cons_of d646_ok d641_l6_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 4) d647 = true := rfl
private def d641_l4 : List DesubTree := d647 :: d641_l5
private theorem d641_l4_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 4 d641_l4 = true := checkDesubChildren_cons_of d647_ok d641_l5_ok
private def d648 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 3) d648 = true := rfl
private def d641_l3 : List DesubTree := d648 :: d641_l4
private theorem d641_l3_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 3 d641_l3 = true := checkDesubChildren_cons_of d648_ok d641_l4_ok
private def d649 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 2) d649 = true := rfl
private def d641_l2 : List DesubTree := d649 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 2 d641_l2 = true := checkDesubChildren_cons_of d649_ok d641_l3_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 1) d650 = true := rfl
private def d641_l1 : List DesubTree := d650 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 1 d641_l1 = true := checkDesubChildren_cons_of d650_ok d641_l2_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h640_st (A0.setS 0 0) d651 = true := rfl
private def d641_l0 : List DesubTree := d651 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS1Tbl h640_st A0 0 T 0 d641_l0 = true := checkDesubChildren_cons_of d651_ok d641_l1_ok
private def d641 : DesubTree := BS 0 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h640_st A0 d641 = true := checkDesubTree_branchS_of rfl d641_l0_ok
private def h640 : HereWit := HD d641
private theorem h640_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T] h640 = true := checkHereWit_deadDesub_of (st' := h640_st) rfl d641_ok
private def h653_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d654_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 10 d654_tl = true := rfl
private def d655 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 9) d655 = true := rfl
private def d654_l9 : List DesubTree := d655 :: d654_tl
private theorem d654_l9_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 9 d654_l9 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 8) d656 = true := rfl
private def d654_l8 : List DesubTree := d656 :: d654_l9
private theorem d654_l8_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 8 d654_l8 = true := checkDesubChildren_cons_of d656_ok d654_l9_ok
private def d657 : DesubTree := (DL 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 7) d657 = true := rfl
private def d654_l7 : List DesubTree := d657 :: d654_l8
private theorem d654_l7_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 7 d654_l7 = true := checkDesubChildren_cons_of d657_ok d654_l8_ok
private def d658 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 6) d658 = true := rfl
private def d654_l6 : List DesubTree := d658 :: d654_l7
private theorem d654_l6_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 6 d654_l6 = true := checkDesubChildren_cons_of d658_ok d654_l7_ok
private def d659 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d659_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 5) d659 = true := rfl
private def d654_l5 : List DesubTree := d659 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 5 d654_l5 = true := checkDesubChildren_cons_of d659_ok d654_l6_ok
private def d660 : DesubTree := (DL 0)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 4) d660 = true := rfl
private def d654_l4 : List DesubTree := d660 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 4 d654_l4 = true := checkDesubChildren_cons_of d660_ok d654_l5_ok
private def d661 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 3) d661 = true := rfl
private def d654_l3 : List DesubTree := d661 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 3 d654_l3 = true := checkDesubChildren_cons_of d661_ok d654_l4_ok
private def d662 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 2) d662 = true := rfl
private def d654_l2 : List DesubTree := d662 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 2 d654_l2 = true := checkDesubChildren_cons_of d662_ok d654_l3_ok
private def d663 : DesubTree := (DL 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 1) d663 = true := rfl
private def d654_l1 : List DesubTree := d663 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 1 d654_l1 = true := checkDesubChildren_cons_of d663_ok d654_l2_ok
private def d664 : DesubTree := (DL 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 0) d664 = true := rfl
private def d654_l0 : List DesubTree := d664 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 0 d654_l0 = true := checkDesubChildren_cons_of d664_ok d654_l1_ok
private def d654 : DesubTree := BS 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h653_st A0 d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def h653 : HereWit := HD d654
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T,F] h653 = true := checkHereWit_deadDesub_of (st' := h653_st) rfl d654_ok
private def h666 : HereWit := (DF 2)
private theorem h666_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T,F,F] h666 = true := rfl
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,F] t667 = true := rfl
private def h669 : HereWit := (DF 2)
private theorem h669_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T,F,F,T] h669 = true := rfl
private def t670 : ShortTree := (PL 2 1)
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,T,F] t670 = true := rfl
private def h672_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d673_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d673_tl_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 10 d673_tl = true := rfl
private def d674 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d674_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 9) d674 = true := rfl
private def d673_l9 : List DesubTree := d674 :: d673_tl
private theorem d673_l9_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 9 d673_l9 = true := checkDesubChildren_cons_of d674_ok d673_tl_ok
private def d675 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d675_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 8) d675 = true := rfl
private def d673_l8 : List DesubTree := d675 :: d673_l9
private theorem d673_l8_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 8 d673_l8 = true := checkDesubChildren_cons_of d675_ok d673_l9_ok
private def d676 : DesubTree := (DL 0)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 7) d676 = true := rfl
private def d673_l7 : List DesubTree := d676 :: d673_l8
private theorem d673_l7_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 7 d673_l7 = true := checkDesubChildren_cons_of d676_ok d673_l8_ok
private def d677 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d677_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 6) d677 = true := rfl
private def d673_l6 : List DesubTree := d677 :: d673_l7
private theorem d673_l6_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 6 d673_l6 = true := checkDesubChildren_cons_of d677_ok d673_l7_ok
private def d678 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 5) d678 = true := rfl
private def d673_l5 : List DesubTree := d678 :: d673_l6
private theorem d673_l5_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 5 d673_l5 = true := checkDesubChildren_cons_of d678_ok d673_l6_ok
private def d679 : DesubTree := (DL 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 4) d679 = true := rfl
private def d673_l4 : List DesubTree := d679 :: d673_l5
private theorem d673_l4_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 4 d673_l4 = true := checkDesubChildren_cons_of d679_ok d673_l5_ok
private def d680 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 3) d680 = true := rfl
private def d673_l3 : List DesubTree := d680 :: d673_l4
private theorem d673_l3_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 3 d673_l3 = true := checkDesubChildren_cons_of d680_ok d673_l4_ok
private def d681 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 2) d681 = true := rfl
private def d673_l2 : List DesubTree := d681 :: d673_l3
private theorem d673_l2_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 2 d673_l2 = true := checkDesubChildren_cons_of d681_ok d673_l3_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 1) d682 = true := rfl
private def d673_l1 : List DesubTree := d682 :: d673_l2
private theorem d673_l1_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 1 d673_l1 = true := checkDesubChildren_cons_of d682_ok d673_l2_ok
private def d683 : DesubTree := (DL 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h672_st (A0.setS 0 0) d683 = true := rfl
private def d673_l0 : List DesubTree := d683 :: d673_l1
private theorem d673_l0_ok : checkDesubChildren certSigmaS1Tbl h672_st A0 0 T 0 d673_l0 = true := checkDesubChildren_cons_of d683_ok d673_l1_ok
private def d673 : DesubTree := BS 0 d673_l0
private theorem d673_ok : checkDesubTree certSigmaS1Tbl h672_st A0 d673 = true := checkDesubTree_branchS_of rfl d673_l0_ok
private def h672 : HereWit := HD d673
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T,F,F,T,T] h672 = true := checkHereWit_deadDesub_of (st' := h672_st) rfl d673_ok
private def h685_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d686_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d686_tl_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 10 d686_tl = true := rfl
private def d687 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 9) d687 = true := rfl
private def d686_l9 : List DesubTree := d687 :: d686_tl
private theorem d686_l9_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 9 d686_l9 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d688 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 8) d688 = true := rfl
private def d686_l8 : List DesubTree := d688 :: d686_l9
private theorem d686_l8_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 8 d686_l8 = true := checkDesubChildren_cons_of d688_ok d686_l9_ok
private def d689 : DesubTree := (DL 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 7) d689 = true := rfl
private def d686_l7 : List DesubTree := d689 :: d686_l8
private theorem d686_l7_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 7 d686_l7 = true := checkDesubChildren_cons_of d689_ok d686_l8_ok
private def d690 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d690_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 6) d690 = true := rfl
private def d686_l6 : List DesubTree := d690 :: d686_l7
private theorem d686_l6_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 6 d686_l6 = true := checkDesubChildren_cons_of d690_ok d686_l7_ok
private def d691 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d691_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 5) d691 = true := rfl
private def d686_l5 : List DesubTree := d691 :: d686_l6
private theorem d686_l5_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 5 d686_l5 = true := checkDesubChildren_cons_of d691_ok d686_l6_ok
private def d692 : DesubTree := (DL 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 4) d692 = true := rfl
private def d686_l4 : List DesubTree := d692 :: d686_l5
private theorem d686_l4_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 4 d686_l4 = true := checkDesubChildren_cons_of d692_ok d686_l5_ok
private def d693 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d693_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 3) d693 = true := rfl
private def d686_l3 : List DesubTree := d693 :: d686_l4
private theorem d686_l3_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 3 d686_l3 = true := checkDesubChildren_cons_of d693_ok d686_l4_ok
private def d694 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d694_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 2) d694 = true := rfl
private def d686_l2 : List DesubTree := d694 :: d686_l3
private theorem d686_l2_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 2 d686_l2 = true := checkDesubChildren_cons_of d694_ok d686_l3_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 1) d695 = true := rfl
private def d686_l1 : List DesubTree := d695 :: d686_l2
private theorem d686_l1_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 1 d686_l1 = true := checkDesubChildren_cons_of d695_ok d686_l2_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl h685_st (A0.setS 0 0) d696 = true := rfl
private def d686_l0 : List DesubTree := d696 :: d686_l1
private theorem d686_l0_ok : checkDesubChildren certSigmaS1Tbl h685_st A0 0 T 0 d686_l0 = true := checkDesubChildren_cons_of d696_ok d686_l1_ok
private def d686 : DesubTree := BS 0 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h685_st A0 d686 = true := checkDesubTree_branchS_of rfl d686_l0_ok
private def h685 : HereWit := HD d686
private theorem h685_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,F,T,T,F,F,T,T,F] h685 = true := checkHereWit_deadDesub_of (st' := h685_st) rfl d686_ok
private def t684 : ShortTree := SL h685
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t684 = true := checkShortTree_leaf_of rfl h685_ok
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t697 = true := rfl
private def t671 : ShortTree := SN (some h672) t684 t697
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,T,T] t671 = true := checkShortTree_node_of h672_ok t684_ok t697_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,F] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t698 : ShortTree := PF
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F,T] t698 = true := rfl
private def t652 : ShortTree := SN (some h653) t665 t698
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,F] t652 = true := checkShortTree_node_of h653_ok t665_ok t698_ok
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T,T] t699 = true := rfl
private def t639 : ShortTree := SN (some h640) t652 t699
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T,T] t639 = true := checkShortTree_node_of h640_ok t652_ok t699_ok
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t514 : ShortTree := SN (some h515) t527 t636
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,F] t514 = true := checkShortTree_node_of h515_ok t527_ok t636_ok
private def h701_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F]] [F] [])] 7)
private def d702_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d702_tl_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 10 d702_tl = true := rfl
private def d703 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d703_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 9) d703 = true := rfl
private def d702_l9 : List DesubTree := d703 :: d702_tl
private theorem d702_l9_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 9 d702_l9 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d704 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d704_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 8) d704 = true := rfl
private def d702_l8 : List DesubTree := d704 :: d702_l9
private theorem d702_l8_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 8 d702_l8 = true := checkDesubChildren_cons_of d704_ok d702_l9_ok
private def d705 : DesubTree := (DL 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 7) d705 = true := rfl
private def d702_l7 : List DesubTree := d705 :: d702_l8
private theorem d702_l7_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 7 d702_l7 = true := checkDesubChildren_cons_of d705_ok d702_l8_ok
private def d706 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 6) d706 = true := rfl
private def d702_l6 : List DesubTree := d706 :: d702_l7
private theorem d702_l6_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 6 d702_l6 = true := checkDesubChildren_cons_of d706_ok d702_l7_ok
private def d707 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 5) d707 = true := rfl
private def d702_l5 : List DesubTree := d707 :: d702_l6
private theorem d702_l5_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 5 d702_l5 = true := checkDesubChildren_cons_of d707_ok d702_l6_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 4) d708 = true := rfl
private def d702_l4 : List DesubTree := d708 :: d702_l5
private theorem d702_l4_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 4 d702_l4 = true := checkDesubChildren_cons_of d708_ok d702_l5_ok
private def d709 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 3) d709 = true := rfl
private def d702_l3 : List DesubTree := d709 :: d702_l4
private theorem d702_l3_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 3 d702_l3 = true := checkDesubChildren_cons_of d709_ok d702_l4_ok
private def d710 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d710_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 2) d710 = true := rfl
private def d702_l2 : List DesubTree := d710 :: d702_l3
private theorem d702_l2_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 2 d702_l2 = true := checkDesubChildren_cons_of d710_ok d702_l3_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 1) d711 = true := rfl
private def d702_l1 : List DesubTree := d711 :: d702_l2
private theorem d702_l1_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 1 d702_l1 = true := checkDesubChildren_cons_of d711_ok d702_l2_ok
private def d712 : DesubTree := (DL 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h701_st (A0.setS 0 0) d712 = true := rfl
private def d702_l0 : List DesubTree := d712 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS1Tbl h701_st A0 0 T 0 d702_l0 = true := checkDesubChildren_cons_of d712_ok d702_l1_ok
private def d702 : DesubTree := BS 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS1Tbl h701_st A0 d702 = true := checkDesubTree_branchS_of rfl d702_l0_ok
private def h701 : HereWit := HD d702
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T] h701 = true := checkHereWit_deadDesub_of (st' := h701_st) rfl d702_ok
private def h714_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d715_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d715_tl_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 10 d715_tl = true := rfl
private def d716 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d716_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 9) d716 = true := rfl
private def d715_l9 : List DesubTree := d716 :: d715_tl
private theorem d715_l9_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 9 d715_l9 = true := checkDesubChildren_cons_of d716_ok d715_tl_ok
private def d717 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d717_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 8) d717 = true := rfl
private def d715_l8 : List DesubTree := d717 :: d715_l9
private theorem d715_l8_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 8 d715_l8 = true := checkDesubChildren_cons_of d717_ok d715_l9_ok
private def d718 : DesubTree := (DL 0)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 7) d718 = true := rfl
private def d715_l7 : List DesubTree := d718 :: d715_l8
private theorem d715_l7_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 7 d715_l7 = true := checkDesubChildren_cons_of d718_ok d715_l8_ok
private def d719 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d719_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 6) d719 = true := rfl
private def d715_l6 : List DesubTree := d719 :: d715_l7
private theorem d715_l6_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 6 d715_l6 = true := checkDesubChildren_cons_of d719_ok d715_l7_ok
private def d720 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d720_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 5) d720 = true := rfl
private def d715_l5 : List DesubTree := d720 :: d715_l6
private theorem d715_l5_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 5 d715_l5 = true := checkDesubChildren_cons_of d720_ok d715_l6_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 4) d721 = true := rfl
private def d715_l4 : List DesubTree := d721 :: d715_l5
private theorem d715_l4_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 4 d715_l4 = true := checkDesubChildren_cons_of d721_ok d715_l5_ok
private def d722 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 3) d722 = true := rfl
private def d715_l3 : List DesubTree := d722 :: d715_l4
private theorem d715_l3_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 3 d715_l3 = true := checkDesubChildren_cons_of d722_ok d715_l4_ok
private def d723 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 2) d723 = true := rfl
private def d715_l2 : List DesubTree := d723 :: d715_l3
private theorem d715_l2_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 2 d715_l2 = true := checkDesubChildren_cons_of d723_ok d715_l3_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 1) d724 = true := rfl
private def d715_l1 : List DesubTree := d724 :: d715_l2
private theorem d715_l1_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 1 d715_l1 = true := checkDesubChildren_cons_of d724_ok d715_l2_ok
private def d725 : DesubTree := (DL 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl h714_st (A0.setS 0 0) d725 = true := rfl
private def d715_l0 : List DesubTree := d725 :: d715_l1
private theorem d715_l0_ok : checkDesubChildren certSigmaS1Tbl h714_st A0 0 T 0 d715_l0 = true := checkDesubChildren_cons_of d725_ok d715_l1_ok
private def d715 : DesubTree := BS 0 d715_l0
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h714_st A0 d715 = true := checkDesubTree_branchS_of rfl d715_l0_ok
private def h714 : HereWit := HD d715
private theorem h714_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F] h714 = true := checkHereWit_deadDesub_of (st' := h714_st) rfl d715_ok
private def h727 : HereWit := (DF 2)
private theorem h727_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F] h727 = true := rfl
private def t728 : ShortTree := PF
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,F] t728 = true := rfl
private def h730_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d731_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d731_tl_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 10 d731_tl = true := rfl
private def d732 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d732_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 9) d732 = true := rfl
private def d731_l9 : List DesubTree := d732 :: d731_tl
private theorem d731_l9_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 9 d731_l9 = true := checkDesubChildren_cons_of d732_ok d731_tl_ok
private def d733 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d733_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 8) d733 = true := rfl
private def d731_l8 : List DesubTree := d733 :: d731_l9
private theorem d731_l8_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 8 d731_l8 = true := checkDesubChildren_cons_of d733_ok d731_l9_ok
private def d734 : DesubTree := (DL 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 7) d734 = true := rfl
private def d731_l7 : List DesubTree := d734 :: d731_l8
private theorem d731_l7_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 7 d731_l7 = true := checkDesubChildren_cons_of d734_ok d731_l8_ok
private def d735 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d735_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 6) d735 = true := rfl
private def d731_l6 : List DesubTree := d735 :: d731_l7
private theorem d731_l6_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 6 d731_l6 = true := checkDesubChildren_cons_of d735_ok d731_l7_ok
private def d736 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d736_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 5) d736 = true := rfl
private def d731_l5 : List DesubTree := d736 :: d731_l6
private theorem d731_l5_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 5 d731_l5 = true := checkDesubChildren_cons_of d736_ok d731_l6_ok
private def d737 : DesubTree := (DL 0)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 4) d737 = true := rfl
private def d731_l4 : List DesubTree := d737 :: d731_l5
private theorem d731_l4_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 4 d731_l4 = true := checkDesubChildren_cons_of d737_ok d731_l5_ok
private def d738 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d738_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 3) d738 = true := rfl
private def d731_l3 : List DesubTree := d738 :: d731_l4
private theorem d731_l3_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 3 d731_l3 = true := checkDesubChildren_cons_of d738_ok d731_l4_ok
private def d739 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d739_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 2) d739 = true := rfl
private def d731_l2 : List DesubTree := d739 :: d731_l3
private theorem d731_l2_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 2 d731_l2 = true := checkDesubChildren_cons_of d739_ok d731_l3_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 1) d740 = true := rfl
private def d731_l1 : List DesubTree := d740 :: d731_l2
private theorem d731_l1_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 1 d731_l1 = true := checkDesubChildren_cons_of d740_ok d731_l2_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS1Tbl h730_st (A0.setS 0 0) d741 = true := rfl
private def d731_l0 : List DesubTree := d741 :: d731_l1
private theorem d731_l0_ok : checkDesubChildren certSigmaS1Tbl h730_st A0 0 T 0 d731_l0 = true := checkDesubChildren_cons_of d741_ok d731_l1_ok
private def d731 : DesubTree := BS 0 d731_l0
private theorem d731_ok : checkDesubTree certSigmaS1Tbl h730_st A0 d731 = true := checkDesubTree_branchS_of rfl d731_l0_ok
private def h730 : HereWit := HD d731
private theorem h730_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F,T] h730 = true := checkHereWit_deadDesub_of (st' := h730_st) rfl d731_ok
private def h743_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d744_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d744_tl_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 10 d744_tl = true := rfl
private def d745 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d745_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 9) d745 = true := rfl
private def d744_l9 : List DesubTree := d745 :: d744_tl
private theorem d744_l9_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 9 d744_l9 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d746 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 8) d746 = true := rfl
private def d744_l8 : List DesubTree := d746 :: d744_l9
private theorem d744_l8_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 8 d744_l8 = true := checkDesubChildren_cons_of d746_ok d744_l9_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 7) d747 = true := rfl
private def d744_l7 : List DesubTree := d747 :: d744_l8
private theorem d744_l7_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 7 d744_l7 = true := checkDesubChildren_cons_of d747_ok d744_l8_ok
private def d748 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 6) d748 = true := rfl
private def d744_l6 : List DesubTree := d748 :: d744_l7
private theorem d744_l6_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 6 d744_l6 = true := checkDesubChildren_cons_of d748_ok d744_l7_ok
private def d749 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 5) d749 = true := rfl
private def d744_l5 : List DesubTree := d749 :: d744_l6
private theorem d744_l5_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 5 d744_l5 = true := checkDesubChildren_cons_of d749_ok d744_l6_ok
private def d750 : DesubTree := (DL 0)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 4) d750 = true := rfl
private def d744_l4 : List DesubTree := d750 :: d744_l5
private theorem d744_l4_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 4 d744_l4 = true := checkDesubChildren_cons_of d750_ok d744_l5_ok
private def d751 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 3) d751 = true := rfl
private def d744_l3 : List DesubTree := d751 :: d744_l4
private theorem d744_l3_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 3 d744_l3 = true := checkDesubChildren_cons_of d751_ok d744_l4_ok
private def d752 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 2) d752 = true := rfl
private def d744_l2 : List DesubTree := d752 :: d744_l3
private theorem d744_l2_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 2 d744_l2 = true := checkDesubChildren_cons_of d752_ok d744_l3_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 1) d753 = true := rfl
private def d744_l1 : List DesubTree := d753 :: d744_l2
private theorem d744_l1_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 1 d744_l1 = true := checkDesubChildren_cons_of d753_ok d744_l2_ok
private def d754 : DesubTree := (DL 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h743_st (A0.setS 0 0) d754 = true := rfl
private def d744_l0 : List DesubTree := d754 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS1Tbl h743_st A0 0 T 0 d744_l0 = true := checkDesubChildren_cons_of d754_ok d744_l1_ok
private def d744 : DesubTree := BS 0 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS1Tbl h743_st A0 d744 = true := checkDesubTree_branchS_of rfl d744_l0_ok
private def h743 : HereWit := HD d744
private theorem h743_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F,T,F] h743 = true := checkHereWit_deadDesub_of (st' := h743_st) rfl d744_ok
private def h756 : HereWit := (DF 2)
private theorem h756_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F,T,F,F] h756 = true := rfl
private def t757 : ShortTree := PF
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,F,F] t757 = true := rfl
private def h759_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d760_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d760_tl_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 10 d760_tl = true := rfl
private def d761 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 9) d761 = true := rfl
private def d760_l9 : List DesubTree := d761 :: d760_tl
private theorem d760_l9_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 9 d760_l9 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d762_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 8) d762 = true := rfl
private def d760_l8 : List DesubTree := d762 :: d760_l9
private theorem d760_l8_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 8 d760_l8 = true := checkDesubChildren_cons_of d762_ok d760_l9_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 7) d763 = true := rfl
private def d760_l7 : List DesubTree := d763 :: d760_l8
private theorem d760_l7_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 7 d760_l7 = true := checkDesubChildren_cons_of d763_ok d760_l8_ok
private def d764 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d764_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 6) d764 = true := rfl
private def d760_l6 : List DesubTree := d764 :: d760_l7
private theorem d760_l6_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 6 d760_l6 = true := checkDesubChildren_cons_of d764_ok d760_l7_ok
private def d765 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d765_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 5) d765 = true := rfl
private def d760_l5 : List DesubTree := d765 :: d760_l6
private theorem d760_l5_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 5 d760_l5 = true := checkDesubChildren_cons_of d765_ok d760_l6_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 4) d766 = true := rfl
private def d760_l4 : List DesubTree := d766 :: d760_l5
private theorem d760_l4_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 4 d760_l4 = true := checkDesubChildren_cons_of d766_ok d760_l5_ok
private def d767 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d767_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 3) d767 = true := rfl
private def d760_l3 : List DesubTree := d767 :: d760_l4
private theorem d760_l3_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 3 d760_l3 = true := checkDesubChildren_cons_of d767_ok d760_l4_ok
private def d768 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d768_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 2) d768 = true := rfl
private def d760_l2 : List DesubTree := d768 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 2 d760_l2 = true := checkDesubChildren_cons_of d768_ok d760_l3_ok
private def d769 : DesubTree := (DL 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 1) d769 = true := rfl
private def d760_l1 : List DesubTree := d769 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 1 d760_l1 = true := checkDesubChildren_cons_of d769_ok d760_l2_ok
private def d770 : DesubTree := (DL 0)
private theorem d770_ok : checkDesubTree certSigmaS1Tbl h759_st (A0.setS 0 0) d770 = true := rfl
private def d760_l0 : List DesubTree := d770 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS1Tbl h759_st A0 0 T 0 d760_l0 = true := checkDesubChildren_cons_of d770_ok d760_l1_ok
private def d760 : DesubTree := BS 0 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h759_st A0 d760 = true := checkDesubTree_branchS_of rfl d760_l0_ok
private def h759 : HereWit := HD d760
private theorem h759_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F,T,F,F,T] h759 = true := checkHereWit_deadDesub_of (st' := h759_st) rfl d760_ok
private def t771 : ShortTree := (SL (DF 2))
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t771 = true := rfl
private def h773_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d774_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d774_tl_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 10 d774_tl = true := rfl
private def d775 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 9) d775 = true := rfl
private def d774_l9 : List DesubTree := d775 :: d774_tl
private theorem d774_l9_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 9 d774_l9 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d776 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 8) d776 = true := rfl
private def d774_l8 : List DesubTree := d776 :: d774_l9
private theorem d774_l8_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 8 d774_l8 = true := checkDesubChildren_cons_of d776_ok d774_l9_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 7) d777 = true := rfl
private def d774_l7 : List DesubTree := d777 :: d774_l8
private theorem d774_l7_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 7 d774_l7 = true := checkDesubChildren_cons_of d777_ok d774_l8_ok
private def d778 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 6) d778 = true := rfl
private def d774_l6 : List DesubTree := d778 :: d774_l7
private theorem d774_l6_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 6 d774_l6 = true := checkDesubChildren_cons_of d778_ok d774_l7_ok
private def d779 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 5) d779 = true := rfl
private def d774_l5 : List DesubTree := d779 :: d774_l6
private theorem d774_l5_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 5 d774_l5 = true := checkDesubChildren_cons_of d779_ok d774_l6_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 4) d780 = true := rfl
private def d774_l4 : List DesubTree := d780 :: d774_l5
private theorem d774_l4_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 4 d774_l4 = true := checkDesubChildren_cons_of d780_ok d774_l5_ok
private def d781 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 3) d781 = true := rfl
private def d774_l3 : List DesubTree := d781 :: d774_l4
private theorem d774_l3_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 3 d774_l3 = true := checkDesubChildren_cons_of d781_ok d774_l4_ok
private def d782 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d782_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 2) d782 = true := rfl
private def d774_l2 : List DesubTree := d782 :: d774_l3
private theorem d774_l2_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 2 d774_l2 = true := checkDesubChildren_cons_of d782_ok d774_l3_ok
private def d783 : DesubTree := (DL 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 1) d783 = true := rfl
private def d774_l1 : List DesubTree := d783 :: d774_l2
private theorem d774_l1_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 1 d774_l1 = true := checkDesubChildren_cons_of d783_ok d774_l2_ok
private def d784 : DesubTree := (DL 0)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl h773_st (A0.setS 0 0) d784 = true := rfl
private def d774_l0 : List DesubTree := d784 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS1Tbl h773_st A0 0 T 0 d774_l0 = true := checkDesubChildren_cons_of d784_ok d774_l1_ok
private def d774 : DesubTree := BS 0 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h773_st A0 d774 = true := checkDesubTree_branchS_of rfl d774_l0_ok
private def h773 : HereWit := HD d774
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_1974 3 [T,F,F,T,T,F,F,T,F,F,T,T] h773 = true := checkHereWit_deadDesub_of (st' := h773_st) rfl d774_ok
private def t772 : ShortTree := SL h773
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t772 = true := checkShortTree_leaf_of rfl h773_ok
private def t758 : ShortTree := SN (some h759) t771 t772
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,F,T] t758 = true := checkShortTree_node_of h759_ok t771_ok t772_ok
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,F] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t785 : ShortTree := PF
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F,T] t785 = true := rfl
private def t742 : ShortTree := SN (some h743) t755 t785
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,F] t742 = true := checkShortTree_node_of h743_ok t755_ok t785_ok
private def t786 : ShortTree := PF
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T,T] t786 = true := rfl
private def t729 : ShortTree := SN (some h730) t742 t786
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F,T] t729 = true := checkShortTree_node_of h730_ok t742_ok t786_ok
private def t726 : ShortTree := SN (some h727) t728 t729
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t729_ok
private def t787 : ShortTree := PF
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F,T] t787 = true := rfl
private def t713 : ShortTree := SN (some h714) t726 t787
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,F] t713 = true := checkShortTree_node_of h714_ok t726_ok t787_ok
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T,T] t788 = true := rfl
private def t700 : ShortTree := SN (some h701) t713 t788
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T,T] t700 = true := checkShortTree_node_of h701_ok t713_ok t788_ok
private def t501 : ShortTree := SN (some h502) t514 t700
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F,T] t501 = true := checkShortTree_node_of h502_ok t514_ok t700_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t789 : ShortTree := (PL 2 1)
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F,T] t789 = true := rfl
private def t485 : ShortTree := SN (some h486) t498 t789
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,F] t485 = true := checkShortTree_node_of h486_ok t498_ok t789_ok
private def t790 : ShortTree := (PL 2 1)
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T,T] t790 = true := rfl
private def t472 : ShortTree := SN (some h473) t485 t790
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [T] t472 = true := checkShortTree_node_of h473_ok t485_ok t790_ok
private def t0 : ShortTree := SN none t1 t472
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1974 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t472_ok
private theorem st_1974_ok : ∃ st mv, certSigmaS1Tbl.get 1974 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1974) (mv := MF 3 T (LS (SW 2270 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P21_ok :
    ∀ i, 1974 ≤ i → i < 1975 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 1974 = i) ▸ st_1974_ok

end SigmaS1P21

end XYXAvoid
